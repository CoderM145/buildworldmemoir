/* 创造大陆 · 体素三维复原原型 前端逻辑（纯静态，无后端） */
(function () {
  'use strict';

  var $ = function (id) { return document.getElementById(id); };
  var state = {
    blocks: null,
    buildings: [],
    maps: [],
    mapsByDate: new Map(),
    mapByDateDesc: null,
    renderer: null,
    rendererError: null,
    selectedBuilding: null,
    selectedMap: null,
    selectedDate: null,
    buildingBlob: null,
    buildingBlobPromise: null,
    mapShards: new Map(),
    searchHits: [],
    dayRecords: [],
    minMonth: '', maxMonth: '', minDate: '', maxDate: '',
    calYM: ''
  };

  function esc(s) {
    return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) {
      return ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c];
    });
  }
  function fmt(n) {
    return Number(n || 0).toLocaleString('en-US');
  }
  function fmtBytes(n) {
    if (n >= 1048576) return (n / 1048576).toFixed(2) + ' MB';
    if (n >= 1024) return (n / 1024).toFixed(1) + ' KB';
    return n + ' B';
  }
  function nextFrame() {
    return new Promise(function (resolve) { requestAnimationFrame(function () { setTimeout(resolve, 0); }); });
  }

  // ---------- 视图提示 ----------
  function setViewerHeader(title, meta) {
    $('vTitle').textContent = title;
    $('vMeta').textContent = meta || '';
  }
  function showOverlay(msg, isErr) {
    var ov = $('vOverlay');
    ov.classList.remove('hide');
    ov.classList.toggle('err', !!isErr);
    ov.innerHTML = '<div class="box">' + esc(msg) + '</div>';
  }
  function hideOverlay() {
    $('vOverlay').classList.add('hide');
  }
  function setFoot(html) {
    $('vFoot').innerHTML = html || '';
  }

  // ---------- gzip 解压 ----------
  async function decompressGzip(buffer) {
    if (typeof DecompressionStream === 'undefined') {
      throw new Error('当前浏览器不支持 DecompressionStream，无法解压静态数据包');
    }
    var ds = new DecompressionStream('gzip');
    var stream = new Blob([buffer]).stream().pipeThrough(ds);
    return await new Response(stream).arrayBuffer();
  }

  // ---------- 二进制解码 ----------

  function readVarint(u8, st) {
    var result = 0, shift = 0, b;
    do {
      if (st.p >= u8.length) throw new Error('数据包意外结束');
      b = u8[st.p++];
      result |= (b & 127) << shift;
      shift += 7;
      if (shift > 35) throw new Error('数据包格式错误');
    } while (b & 128);
    return result >>> 0;
  }

  function decodeBuilding(buf, offset, length) {
    var u8 = new Uint8Array(buf, offset, length);
    var st = { p: 0 };
    var X = u8[0] | (u8[1] << 8), Y = u8[2] | (u8[3] << 8), Z = u8[4] | (u8[5] << 8);
    st.p = 6;
    if (!X || !Y || !Z || X * Y * Z > 4000000) throw new Error('建筑尺寸数据异常');
    var grid = new Uint16Array(X * Y * Z);
    for (var x = 0; x < X; x++) {
      for (var y = 0; y < Y; y++) {
        var n = readVarint(u8, st);
        var base = (y * X + x) * Z, z = 0;
        for (var k = 0; k < n; k++) {
          var vid = readVarint(u8, st);
          var cnt = readVarint(u8, st);
          if (z + cnt > Z) throw new Error('建筑 RLE 超出边界');
          if (vid !== 0) {
            for (var t = 0; t < cnt; t++) grid[base + z + t] = vid;
          }
          z += cnt;
        }
        if (z !== Z) throw new Error('建筑列长度不符');
      }
    }
    if (st.p !== length) throw new Error('建筑数据长度校验失败');
    return { dims: [X, Y, Z], grid: grid };
  }

  var MAP_X = 257, MAP_Z = 257;
  // 单条地图记录：u16 X,Y,Z 头 + (vid, cnt) varint RLE，顺序 y,x,z；X/Z 恒为 257，Y 随快照高度变化
  function decodeMap(buf, offset, length) {
    var u8 = new Uint8Array(buf, offset, length);
    var X = u8[0] | (u8[1] << 8), Y = u8[2] | (u8[3] << 8), Z = u8[4] | (u8[5] << 8);
    if (X !== MAP_X || Z !== MAP_Z || !Y || Y > 512) throw new Error('地图尺寸数据异常：' + X + '×' + Y + '×' + Z);
    var total = X * Y * Z;
    var grid = new Uint16Array(total);
    var k = 0, p = 6;
    while (p < length) {
      var vid = 0, shift = 0, b;
      do {
        if (p >= length) throw new Error('地图数据意外结束');
        b = u8[p++];
        vid |= (b & 127) << shift;
        shift += 7;
        if (shift > 35) throw new Error('地图数据格式错误');
      } while (b & 128);
      var cnt = 0; shift = 0;
      do {
        if (p >= length) throw new Error('地图数据意外结束');
        b = u8[p++];
        cnt |= (b & 127) << shift;
        shift += 7;
        if (shift > 35) throw new Error('地图数据格式错误');
      } while (b & 128);
      if (k + cnt > total) throw new Error('地图体素数量超出范围');
      if (vid !== 0) grid.fill(vid, k, k + cnt);
      k += cnt;
    }
    if (k !== total) throw new Error('地图体素数量不符：' + k + ' / ' + total);
    return { dims: [X, Y, Z], grid: grid };
  }

  // ---------- 数据加载 ----------
  async function loadBlocks() {
    try {
      var res = await fetch('data/blocks.json');
      if (!res.ok) throw new Error('HTTP ' + res.status);
      state.blocks = await res.json();
    } catch (e) {
      state.blocks = null;
      showOverlay('方块与贴图元数据加载失败：' + e.message + '。请确认 data/blocks.json 存在，并通过静态服务器访问本页面。', true);
    }
  }

  function ensureBuildingBlob() {
    if (state.buildingBlob) return Promise.resolve(state.buildingBlob);
    if (!state.buildingBlobPromise) {
      state.buildingBlobPromise = (async function () {
        var res = await fetch('data/buildings.bin.gz');
        if (!res.ok) throw new Error('buildings.bin.gz HTTP ' + res.status);
        var gz = await res.arrayBuffer();
        var ab = await decompressGzip(gz);
        state.buildingBlob = ab;
        return ab;
      })().catch(function (e) {
        state.buildingBlobPromise = null;
        throw new Error('读取建筑数据包失败：' + e.message);
      });
    }
    return state.buildingBlobPromise;
  }

  function ensureMapShard(month) {
    if (state.mapShards.has(month)) return state.mapShards.get(month);
    var p = (async function () {
      var res = await fetch('data/maps/' + month + '.bin.gz');
      if (!res.ok) throw new Error('地图分片 ' + month + ' HTTP ' + res.status);
      var gz = await res.arrayBuffer();
      return await decompressGzip(gz);
    })().catch(function (e) {
      state.mapShards.delete(month);
      throw new Error('读取 ' + month + ' 地图分片失败：' + e.message);
    });
    state.mapShards.set(month, p);
    return p;
  }

  async function loadBuildingIndex() {
    var st = $('bStatus');
    try {
      var res = await fetch('data/buildings.index.json');
      if (!res.ok) throw new Error('HTTP ' + res.status);
      var data = await res.json();
      var F = data.fields;
      state.buildings = data.items.map(function (it) {
        var r = {
          rid: it[0], player: it[1] || '', userId: it[2] || '', slot: it[3], name: it[4] || '',
          dx: it[5], dy: it[6], dz: it[7], voxels: it[8], runs: it[9], updated: it[10] || '',
          offset: it[11], length: it[12]
        };
        r._s = (r.player + ' ' + r.userId + ' ' + r.name).toLowerCase();
        return r;
      });
      $('bCount').textContent = fmt(state.buildings.length);
      st.classList.remove('err');
      st.innerHTML = '已加载 <b>' + fmt(state.buildings.length) + '</b> 条玩家建筑记录，可输入关键词搜索，或点击「随机一条」。';
      renderEmptyResultsHint();
    } catch (e) {
      st.classList.add('err');
      st.textContent = '建筑索引加载失败：' + e.message + '。请确认 data/buildings.index.json 存在，并通过静态服务器访问（file:// 无法读取本地数据）。';
      $('bCount').textContent = '—';
    }
  }

  function renderEmptyResultsHint() {
    $('bResults').innerHTML = '';
  }

  // ---------- 搜索结果 ----------
  function recCard(r, selected) {
    var hasName = !!r.name;
    var date = r.updated ? r.updated.slice(0, 10) : '未知';
    return '<div class="rec' + (selected ? ' sel' : '') + '" data-rid="' + r.rid + '" role="button" tabindex="0">' +
      '<div class="rname' + (hasName ? '' : ' anon') + '">' + (hasName ? esc(r.name) : '未命名建筑') + '</div>' +
      '<div class="rsub">玩家：' + esc(r.player || '未知') + ' · ID ' + esc(r.userId) + ' · 槽位 ' + (r.slot + 1) + '</div>' +
      '<div class="rmeta">' +
      '<span class="tag">' + r.dx + '×' + r.dy + '×' + r.dz + '</span>' +
      '<span class="tag y">' + fmt(r.voxels) + ' 方块</span>' +
      '<span class="tag g">' + esc(date) + '</span>' +
      '</div></div>';
  }

  function doSearch() {
    var q = $('bSearch').value.trim();
    var st = $('bStatus');
    var box = $('bResults');
    if (!q) {
      st.classList.remove('err');
      st.innerHTML = '请输入关键词后再搜索。';
      box.innerHTML = '';
      return;
    }
    if (!state.buildings.length) {
      st.classList.add('err');
      st.textContent = '建筑索引尚未加载或加载失败，暂时无法搜索。';
      box.innerHTML = '';
      return;
    }
    var k = q.toLowerCase();
    var hits = state.buildings.filter(function (r) { return r._s.indexOf(k) >= 0; });
    state.searchHits = hits;
    st.classList.remove('err');
    if (!hits.length) {
      st.innerHTML = '没有找到与「<b>' + esc(q) + '</b>」匹配的玩家或建筑记录。';
      box.innerHTML = '<div class="empty-note">没有匹配结果</div>';
      return;
    }
    var limit = 48;
    var shown = hits.slice(0, limit);
    var selRid = state.selectedBuilding ? state.selectedBuilding.rid : -1;
    box.innerHTML = shown.map(function (r) { return recCard(r, r.rid === selRid); }).join('') +
      (hits.length > limit ? '<div class="more-note" style="grid-column:1/-1">共 ' + fmt(hits.length) + ' 条匹配，仅显示前 ' + limit + ' 条，请补充更精确的关键词。</div>' : '');
    st.innerHTML = '找到 <b>' + fmt(hits.length) + '</b> 条匹配「' + esc(q) + '」的记录' +
      (hits.length > shown.length ? '（显示前 ' + limit + ' 条）' : '') + ' · 点击卡片载入三维视图。';
  }

  function pickRandom() {
    var st = $('bStatus');
    if (!state.buildings.length) {
      st.classList.add('err');
      st.textContent = '暂无可随机加载的建筑记录（索引为空或加载失败）。';
      return;
    }
    var r = state.buildings[Math.floor(Math.random() * state.buildings.length)];
    $('bResults').innerHTML = recCard(r, true);
    st.classList.remove('err');
    st.innerHTML = '随机抽到：玩家「<b>' + esc(r.player || '未知') + '</b>」的《<b>' + esc(r.name || '未命名建筑') + '</b>》（在全部 ' + fmt(state.buildings.length) + ' 条记录中随机）。';
    selectBuilding(r);
  }

  async function selectBuilding(r, opts) {
    opts = opts || {};
    state.selectedBuilding = r;
    state.selectedMap = null;
    var cards = $('bResults').querySelectorAll('.rec');
    cards.forEach(function (c) { c.classList.toggle('sel', Number(c.getAttribute('data-rid')) === r.rid); });

    setViewerHeader('建筑 · ' + (r.name || '未命名建筑'),
      '玩家 ' + (r.player || '未知') + '（' + r.userId + '）· 槽位 ' + (r.slot + 1) + ' · ' +
      r.dx + '×' + r.dy + '×' + r.dz + ' · ' + fmt(r.voxels) + ' 方块 · 更新于 ' + (r.updated || '—'));
    setFoot('');
    showOverlay('正在加载建筑数据…');
    try {
      if (!state.blocks) throw new Error('方块与贴图元数据尚未就绪，请稍后重试');
      if (!state.renderer) throw new Error(state.rendererError || '三维视图不可用');
      await state.renderer.ready;
      var buf = await ensureBuildingBlob();
      await nextFrame();
      var dec = decodeBuilding(buf, r.offset, r.length);
      var stats = state.renderer.loadModel(dec.dims, dec.grid, state.blocks);
      if (!stats.faces && !stats.fluidFaces) {
        showOverlay('该建筑记录解码成功，但其中没有可显示的方块（空建筑）。');
      } else {
        hideOverlay();
      }
      setFoot('模型：<b>' + dec.dims[0] + '×' + dec.dims[1] + '×' + dec.dims[2] + '</b> · ' +
        '不透明面 <b>' + fmt(stats.faces) + '</b> · 流体面 <b>' + fmt(stats.fluidFaces) + '</b> · 顶点 <b>' + fmt(stats.vertices) + '</b> · 网格构建 <b>' + stats.ms + ' ms</b>');
      if (isNarrow()) closePanels();
    } catch (e) {
      showOverlay('加载失败：' + e.message, true);
      setFoot('');
    }
  }

  // ---------- 地图日历 ----------
  function pad2(n) { return n < 10 ? '0' + n : '' + n; }

  async function loadMapIndex() {
    var gridEl = $('calGrid');
    try {
      var res = await fetch('data/maps.index.json');
      if (!res.ok) throw new Error('HTTP ' + res.status);
      var data = await res.json();
      state.maps = data.items.map(function (it) {
        var r = {
          oid: it[0], key: it[1], date: it[2], time: it[3], bytes: it[4],
          segs: it[5], nonair: it[6], dy: it[7], shard: it[8], offset: it[9], length: it[10],
          dupOf: it[11] || null
        };
        r.renderable = r.dy != null && r.shard != null && r.length != null;
        return r;
      });
      var byDate = new Map();
      state.maps.forEach(function (r) {
        var a = byDate.get(r.date);
        if (!a) { a = []; byDate.set(r.date, a); }
        a.push(r);
      });
      state.mapsByDate = byDate;
      var dates = Array.from(byDate.keys()).sort();
      state.minDate = dates[0]; state.maxDate = dates[dates.length - 1];
      state.minMonth = state.minDate.slice(0, 7); state.maxMonth = state.maxDate.slice(0, 7);
      $('mCount').textContent = fmt(state.maps.length);
      $('mCan').textContent = fmt(state.maps.filter(function (r) { return r.renderable; }).length);
      $('mRange').textContent = '存档日期范围：' + state.minDate + ' 至 ' + state.maxDate;
      openMonth(state.maxMonth);
      selectDate(state.maxDate);
      // 首屏直接用最新一条可渲染的地图快照铺满全屏，避免空白画布
      if (!state.selectedBuilding && !state.selectedMap) {
        var latest = null;
        state.maps.forEach(function (r) {
          if (r.renderable && (!latest || r.key > latest.key)) latest = r;
        });
        if (latest) selectMap(latest);
      }
    } catch (e) {
      $('mCount').textContent = '—';
      $('mCan').textContent = '—';
      $('mRange').textContent = '加载失败';
      gridEl.innerHTML = '<div class="empty-note" style="grid-column:1/-1">地图索引加载失败：' + esc(e.message) +
        '<br>请确认 data/maps.index.json 存在，并通过静态服务器访问本页面。</div>';
      $('dayTitle').innerHTML = '无法加载地图记录';
      $('dayList').innerHTML = '<div class="empty-note">地图数据加载失败，请检查网络或数据文件后刷新重试。</div>';
    }
  }

  function addMonth(ym, delta) {
    var p = ym.split('-');
    var y = Number(p[0]), m = Number(p[1]) + delta;
    while (m < 1) { m += 12; y -= 1; }
    while (m > 12) { m -= 12; y += 1; }
    return y + '-' + pad2(m);
  }

  function openMonth(ym) {
    state.calYM = ym;
    renderCalendar();
  }

  function renderCalendar() {
    var ym = state.calYM;
    if (!ym) return;
    var p = ym.split('-');
    var y = Number(p[0]), m = Number(p[1]);
    $('calTitle').textContent = y + ' 年 ' + m + ' 月';
    $('calPrev').disabled = ym <= state.minMonth;
    $('calNext').disabled = ym >= state.maxMonth;
    var first = new Date(y, m - 1, 1);
    var offset = (first.getDay() + 6) % 7; // 周一开头
    var days = new Date(y, m, 0).getDate();
    var today = new Date();
    var todayStr = today.getFullYear() + '-' + pad2(today.getMonth() + 1) + '-' + pad2(today.getDate());
    var html = '';
    for (var i = 0; i < offset; i++) html += '<div class="cal-cell blank"></div>';
    for (var d = 1; d <= days; d++) {
      var ds = ym + '-' + pad2(d);
      var recs = state.mapsByDate.get(ds);
      var has = recs && recs.length;
      var canCount = 0;
      if (has) for (var q = 0; q < recs.length; q++) if (recs[q].renderable) canCount++;
      var cls = 'cal-cell' + (has ? ' has' : '') + (state.selectedDate === ds ? ' sel' : '') + (ds === todayStr ? ' today' : '');
      html += '<div class="' + cls + '"' + (has ? ' data-date="' + ds + '"' : '') +
        ' title="' + ds + (has ? ' · 共 ' + recs.length + ' 条快照 · 可查看 ' + canCount + ' 条' : ' · 无记录') + '">' +
        '<span class="d">' + d + '</span>' +
        (has ? '<span class="cnt"><b>' + recs.length + '</b><i>' + canCount + '</i></span>' : '') + '</div>';
    }
    $('calGrid').innerHTML = html;
  }

  function selectDate(ds) {
    state.selectedDate = ds;
    renderCalendar();
    var recs = (state.mapsByDate.get(ds) || []).slice().sort(function (a, b) {
      return a.key < b.key ? 1 : (a.key > b.key ? -1 : 0); // 最新在前
    });
    state.dayRecords = recs;
    var title = $('dayTitle');
    var list = $('dayList');
    if (!recs.length) {
      title.innerHTML = ds + ' <span class="sub2">当日没有地图存档记录</span>';
      list.innerHTML = '<div class="empty-note">这一天没有找到任何 mapData 记录。</div>';
      return;
    }
    var renderableCount = recs.filter(function (r) { return r.renderable; }).length;
    var latestKey = recs[0].key;
    title.innerHTML = ds + ' <span class="sub2">共 ' + recs.length + ' 条快照 · 可查看 ' + renderableCount +
      ' 条（重复存档已合并，仅保留一份可载入）</span>';
    list.innerHTML = recs.map(function (r, i) {
      var can = r.renderable;
      var info = '存档 ID <b>' + esc(r.oid) + '</b> · 原始记录 ' + fmtBytes(r.bytes);
      if (can) info += ' · 分段 <b>' + fmt(r.segs) + '</b> · 非空气方块 <b>' + fmt(r.nonair) + '</b> · 体素范围 ' + MAP_X + '×' + r.dy + '×' + MAP_Z;
      var tag, btn = '';
      if (can) {
        tag = '<span class="mtag">' + (r.key === latestKey ? '当日最新 · 可查看' : '独立快照 · 可查看') + '</span>' +
          '<button type="button" class="load" data-i="' + i + '">载入三维快照</button>';
      } else if (r.dupOf) {
        var sameT = r.dupOf.length >= 19 ? r.dupOf.slice(11, 19) : r.dupOf;
        info += ' · 与 ' + esc(sameT) + ' 快照内容完全一致';
        tag = '<span class="mtag off">重复 · 同 ' + esc(sameT) + '</span>';
      } else {
        tag = '<span class="mtag off">仅索引元数据</span>';
      }
      return '<div class="maprec' + (can ? ' can' : '') + '">' +
        '<div class="mt">' + esc(r.time || r.key) + '</div>' +
        '<div class="minfo">' + info + '</div>' +
        tag + btn +
        '</div>';
    }).join('');
  }

  async function selectMap(rec) {
    state.selectedMap = rec;
    state.selectedBuilding = null;
    $('bResults').querySelectorAll('.rec.sel').forEach(function (c) { c.classList.remove('sel'); });
    setViewerHeader('地图快照 · ' + rec.key,
      '体素范围 ' + MAP_X + '×' + rec.dy + '×' + MAP_Z + ' · 非空气方块 ' + fmt(rec.nonair) + ' · 分段 ' + fmt(rec.segs) + ' · 存档 ID ' + rec.oid);
    setFoot('');
    showOverlay('正在加载地图快照（' + rec.key + '）…');
    try {
      if (!state.blocks) throw new Error('方块与贴图元数据尚未就绪，请稍后重试');
      if (!state.renderer) throw new Error(state.rendererError || '三维视图不可用');
      await state.renderer.ready;
      var buf = await ensureMapShard(rec.shard);
      await nextFrame();
      var dec = decodeMap(buf, rec.offset, rec.length);
      var stats = state.renderer.loadModel(dec.dims, dec.grid, state.blocks);
      if (!stats.faces && !stats.fluidFaces) {
        showOverlay('该地图快照解码成功，但其中没有可显示的方块（全为空气）。');
      } else {
        hideOverlay();
      }
      setFoot('地图快照：<b>' + dec.dims[0] + '×' + dec.dims[1] + '×' + dec.dims[2] + '</b> · 不透明面 <b>' + fmt(stats.faces) +
        '</b> · 流体面 <b>' + fmt(stats.fluidFaces) + '</b> · 顶点 <b>' + fmt(stats.vertices) + '</b> · 网格构建 <b>' + stats.ms + ' ms</b>');
      if (isNarrow()) closePanels();
    } catch (e) {
      showOverlay('加载失败：' + e.message, true);
      setFoot('');
    }
  }

  // ---------- 初始化 ----------
  function initRenderer() {
    try {
      var r = new VoxelRenderer($('vCanvas'), {
        atlasUrl: 'atlas.png',
        onAtlasError: function () {
          showOverlay('贴图 atlas.png 加载失败，请确认 atlas.png 与页面同目录后刷新重试。', true);
        }
      });
      state.renderer = r;
      r.ready.catch(function (e) {
        showOverlay(e.message || '贴图加载失败', true);
      });
    } catch (e) {
      state.rendererError = e.message || String(e);
      showOverlay('无法初始化三维视图：' + state.rendererError + '（请使用支持 WebGL 的现代浏览器）', true);
    }
  }

  // ---------- 悬浮面板 ----------
  function isNarrow() { return window.innerWidth < 900; }
  function panelEls(name) {
    return name === 'build'
      ? { panel: $('panelBuild'), tog: $('togBuild') }
      : { panel: $('panelCal'), tog: $('togCal') };
  }
  function setPanel(name, open) {
    var el = panelEls(name);
    if (!el.panel) return;
    // 窄屏同时只展开一个面板，保证渲染画面不被完全遮挡
    if (open && isNarrow()) {
      var other = panelEls(name === 'build' ? 'cal' : 'build');
      if (other.panel) {
        other.panel.classList.remove('open');
        if (other.tog) { other.tog.classList.remove('on'); other.tog.setAttribute('aria-expanded', 'false'); }
      }
    }
    el.panel.classList.toggle('open', open);
    if (el.tog) {
      el.tog.classList.toggle('on', open);
      el.tog.setAttribute('aria-expanded', open ? 'true' : 'false');
    }
  }
  function togglePanel(name) {
    var el = panelEls(name);
    setPanel(name, el.panel ? !el.panel.classList.contains('open') : false);
  }
  function closePanels() {
    setPanel('build', false);
    setPanel('cal', false);
  }

  function bindEvents() {
    $('bSearchBtn').addEventListener('click', doSearch);
    $('bSearch').addEventListener('keydown', function (e) { if (e.key === 'Enter') doSearch(); });
    $('bRandomBtn').addEventListener('click', pickRandom);
    $('bResults').addEventListener('click', function (e) {
      var card = e.target.closest('.rec');
      if (!card) return;
      var rid = Number(card.getAttribute('data-rid'));
      var rec = state.buildings.find(function (x) { return x.rid === rid; });
      if (rec) selectBuilding(rec);
    });
    $('bResults').addEventListener('keydown', function (e) {
      if (e.key !== 'Enter' && e.key !== ' ') return;
      var card = e.target.closest('.rec');
      if (!card) return;
      e.preventDefault();
      var rid = Number(card.getAttribute('data-rid'));
      var rec = state.buildings.find(function (x) { return x.rid === rid; });
      if (rec) selectBuilding(rec);
    });

    $('vReset').addEventListener('click', function () {
      if (state.renderer && (state.selectedBuilding || state.selectedMap)) state.renderer.resetView();
    });
    $('vAuto').addEventListener('click', function () {
      if (!state.renderer) return;
      state.renderer.autoRotate = !state.renderer.autoRotate;
      $('vAuto').classList.toggle('on', state.renderer.autoRotate);
      $('vAuto').setAttribute('aria-pressed', state.renderer.autoRotate ? 'true' : 'false');
    });

    // 面板开合
    $('togBuild').addEventListener('click', function () { togglePanel('build'); });
    $('togCal').addEventListener('click', function () { togglePanel('cal'); });
    $('closeBuild').addEventListener('click', function () { setPanel('build', false); });
    $('closeCal').addEventListener('click', function () { setPanel('cal', false); });
    document.addEventListener('keydown', function (e) {
      if (e.key === 'Escape') closePanels();
    });

    $('calPrev').addEventListener('click', function () { if (state.calYM && state.calYM > state.minMonth) openMonth(addMonth(state.calYM, -1)); });
    $('calNext').addEventListener('click', function () { if (state.calYM && state.calYM < state.maxMonth) openMonth(addMonth(state.calYM, 1)); });
    $('calGrid').addEventListener('click', function (e) {
      var cell = e.target.closest('.cal-cell.has');
      if (!cell) return;
      selectDate(cell.getAttribute('data-date'));
    });
    $('dayList').addEventListener('click', function (e) {
      var btn = e.target.closest('button.load');
      if (!btn) return;
      var i = Number(btn.getAttribute('data-i'));
      var rec = state.dayRecords[i];
      if (rec) selectMap(rec);
    });
  }

  // 暴露纯解码函数，便于离线一致性校验
  window.VoxelProtoData = { decodeBuilding: decodeBuilding, decodeMap: decodeMap, decompressGzip: decompressGzip };

  document.addEventListener('DOMContentLoaded', function () {
    bindEvents();
    initRenderer();
    // 宽屏默认展开建筑搜索面板；窄屏保持全屏画面，由顶栏按钮唤出面板
    if (window.innerWidth >= 1100) setPanel('build', true);
    // 并行加载三份静态索引；各自独立报错，互不阻塞
    loadBlocks();
    loadBuildingIndex();
    loadMapIndex();
  });
})();
