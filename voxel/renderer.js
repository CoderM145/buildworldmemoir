/* 体素三维渲染器：零依赖 WebGL，轨道相机，静态托管可用
 * 贴图优先使用 WebGL2 纹理数组（每块 16×16 独立一层 + mipmap），消除图集渗色、方块接缝与远景摩尔纹；
 * 不支持纹理数组时回退到单张图集 + NEAREST。
 */
(function (global) {
  'use strict';

  // ---------- 简易矩阵 ----------
  function mat4Perspective(fovy, aspect, near, far) {
    var f = 1 / Math.tan(fovy / 2);
    var nf = 1 / (near - far);
    return new Float32Array([
      f / aspect, 0, 0, 0,
      0, f, 0, 0,
      0, 0, (far + near) * nf, -1,
      0, 0, 2 * far * near * nf, 0
    ]);
  }
  function mat4LookAt(eye, center, up) {
    var zx = eye[0] - center[0], zy = eye[1] - center[1], zz = eye[2] - center[2];
    var zl = Math.hypot(zx, zy, zz) || 1; zx /= zl; zy /= zl; zz /= zl;
    var xx = up[1] * zz - up[2] * zy, xy = up[2] * zx - up[0] * zz, xz = up[0] * zy - up[1] * zx;
    var xl = Math.hypot(xx, xy, xz) || 1; xx /= xl; xy /= xl; xz /= xl;
    var yx = zy * xz - zz * xy, yy = zz * xx - zx * xz, yz = zx * xy - zy * xx;
    return new Float32Array([
      xx, yx, zx, 0,
      xy, yy, zy, 0,
      xz, yz, zz, 0,
      -(xx * eye[0] + xy * eye[1] + xz * eye[2]),
      -(yx * eye[0] + yy * eye[1] + yz * eye[2]),
      -(zx * eye[0] + zy * eye[1] + zz * eye[2]), 1
    ]);
  }
  function mat4Mul(a, b) {
    var out = new Float32Array(16);
    for (var c = 0; c < 4; c++) {
      for (var r = 0; r < 4; r++) {
        out[c * 4 + r] = a[r] * b[c * 4] + a[4 + r] * b[c * 4 + 1] + a[8 + r] * b[c * 4 + 2] + a[12 + r] * b[c * 4 + 3];
      }
    }
    return out;
  }

  // ---------- 六个面的局部几何 ----------
  // 方向索引与导出贴图表一致：0=-Z(北/前) 1=+Z(南/后) 2=-Y(下) 3=+Y(上) 4=-X(西) 5=+X(东)
  var DIRS = [
    { n: [0, 0, -1], u: [-1, 0, 0], v: [0, 1, 0] },
    { n: [0, 0, 1], u: [1, 0, 0], v: [0, 1, 0] },
    { n: [0, -1, 0], u: [1, 0, 0], v: [0, 0, 1] },
    { n: [0, 1, 0], u: [1, 0, 0], v: [0, 0, -1] },
    { n: [-1, 0, 0], u: [0, 0, 1], v: [0, 1, 0] },
    { n: [1, 0, 0], u: [0, 0, -1], v: [0, 1, 0] }
  ];

  function rotYVec(v, rot) {
    var x = v[0], y = v[1], z = v[2];
    if (rot === 0) return [x, y, z];
    if (rot === 1) return [-z, y, x];
    if (rot === 2) return [-x, y, -z];
    return [z, y, -x];
  }
  function faceLight(n) {
    if (n[1] > 0.5) return 1.0;
    if (n[1] < -0.5) return 0.52;
    if (n[2] > 0.5) return 0.86;
    if (n[2] < -0.5) return 0.72;
    if (n[0] > 0.5) return 0.78;
    return 0.64;
  }

  // 预计算 [rot 0..3][dir 0..5] -> 4 个角点局部偏移 + 光照
  var FACE_PREP = [];
  for (var r = 0; r < 4; r++) {
    var row = [];
    for (var d = 0; d < 6; d++) {
      var def = DIRS[d];
      var n = rotYVec(def.n, r), u = rotYVec(def.u, r), v = rotYVec(def.v, r);
      var cx = n[0] * 0.5, cy = n[1] * 0.5, cz = n[2] * 0.5;
      (function (cx, cy, cz, u, v, n) {
        function corner(su, sv) {
          return [cx + su * 0.5 * u[0] + sv * 0.5 * v[0],
                  cy + su * 0.5 * u[1] + sv * 0.5 * v[1],
                  cz + su * 0.5 * u[2] + sv * 0.5 * v[2]];
        }
        row.push({
          corners: [corner(-1, -1), corner(1, -1), corner(1, 1), corner(-1, 1)],
          light: faceLight(n)
        });
      })(cx, cy, cz, u, v, n);
    }
    FACE_PREP.push(row);
  }

  var TILE_UV = [0, 0, 1, 0, 1, 1, 0, 1];
  var ATLAS_GRID = 32;
  // 贴图块自带 1px 深色描边（图标风格），直接铺满会让相邻方块之间出现「缝隙」和网格纹；
  // 统一裁掉四边 1px，只采样内部 14×14，方块即可无缝拼接。
  var TILE_SIZE = 16;
  var TILE_CROP = 14;

  var FLOATS_PER_VERT = 11; // pos3 + uv2 + layer1 + light1 + rgba4
  function MeshBuilder() {
    this.v = new Float32Array(1 << 16);
    this.ni = 0;
    this.idx = new Uint32Array(1 << 15);
    this.nidx = 0;
    this.vcount = 0;
  }
  MeshBuilder.prototype.ensure = function (nFloats, nIdx) {
    if (this.ni + nFloats > this.v.length) {
      var nv = new Float32Array(Math.max(this.v.length * 2, this.ni + nFloats));
      nv.set(this.v.subarray(0, this.ni));
      this.v = nv;
    }
    if (this.nidx + nIdx > this.idx.length) {
      var ni = new Uint32Array(Math.max(this.idx.length * 2, this.nidx + nIdx));
      ni.set(this.idx.subarray(0, this.nidx));
      this.idx = ni;
    }
  };
  // 推入一个四边形（4 顶点，BL BR TR TL 逆时针）
  MeshBuilder.prototype.quad = function (prep, bx, by, bz, cx, cy, cz, uv, layer, color) {
    this.ensure(4 * FLOATS_PER_VERT, 6);
    var v = this.v, o = this.ni, cs = prep.corners, l = prep.light;
    for (var i = 0; i < 4; i++) {
      var c = cs[i];
      v[o++] = bx + c[0] - cx;
      v[o++] = by + c[1] - cy;
      v[o++] = bz + c[2] - cz;
      if (uv) { v[o++] = uv[i * 2]; v[o++] = uv[i * 2 + 1]; }
      else { v[o++] = -1; v[o++] = -1; }
      v[o++] = layer;
      v[o++] = l;
      v[o++] = color[0]; v[o++] = color[1]; v[o++] = color[2]; v[o++] = color[3];
    }
    this.ni = o;
    var base = this.vcount, ix = this.idx, io = this.nidx;
    ix[io++] = base; ix[io++] = base + 1; ix[io++] = base + 2;
    ix[io++] = base; ix[io++] = base + 2; ix[io++] = base + 3;
    this.nidx = io;
    this.vcount += 4;
  };

  var WHITE = [1, 1, 1, 1];

  // 网格生成：只生成暴露面；流体单独一层
  function buildMeshes(dims, grid, blocks) {
    var X = dims[0], Y = dims[1], Z = dims[2];
    var XZ = X * Z;
    var opaque = new MeshBuilder(), fluid = new MeshBuilder();
    var faces = blocks.faces, fluids = blocks.fluids;
    var gridN = blocks.grid || ATLAS_GRID;
    var iyMax = (Y - 1) * XZ;
    var cx = X / 2, cy = Y / 2, cz = Z / 2;
    var faceCount = 0, fluidCount = 0;

    for (var y = 0; y < Y; y++) {
      for (var x = 0; x < X; x++) {
        var base = (y * X + x) * Z;
        for (var z = 0; z < Z; z++) {
          var vid = grid[base + z];
          if (!vid) continue;
          var bid = vid & 0x3FFF;
          var rot = vid >> 14;
          var fcol = fluids[bid];
          var isFluid = !!fcol;
          var tileArr = faces[bid];
          var prepR = FACE_PREP[rot];
          for (var d = 0; d < 6; d++) {
            var nv;
            if (d === 0) nv = z === 0 ? 0 : grid[base + z - 1];
            else if (d === 1) nv = z === Z - 1 ? 0 : grid[base + z + 1];
            else if (d === 2) nv = y === 0 ? 0 : grid[base - XZ + z];
            else if (d === 3) nv = y === Y - 1 ? 0 : grid[base + XZ + z];
            else if (d === 4) nv = x === 0 ? 0 : grid[base - Z + z];
            else nv = x === X - 1 ? 0 : grid[base + Z + z];

            if (isFluid) {
              if (nv) {
                var nb = nv & 0x3FFF;
                if (nb === bid) continue;
                if (!fluids[nb]) continue; // 邻接不透明固体则隐藏
              }
            } else if (nv) {
              var nb2 = nv & 0x3FFF;
              if (nb2 !== 0 && !fluids[nb2]) continue; // 邻接不透明方块则剔除
            }

            var prep = prepR[d];
            if (isFluid) {
              fluid.quad(prep, x, y, z, cx, cy, cz, null, 0, fcol);
              fluidCount++;
            } else {
              var tile = tileArr ? tileArr[d] : null;
              if (tile) {
                var layer = tile[1] * gridN + tile[0];
                opaque.quad(prep, x, y, z, cx, cy, cz, TILE_UV, layer, WHITE);
              } else {
                opaque.quad(prep, x, y, z, cx, cy, cz, null, 0, WHITE);
              }
              faceCount++;
            }
          }
        }
      }
    }
    return {
      opaque: opaque, fluid: fluid, faces: faceCount, fluidFaces: fluidCount,
      vertices: opaque.vcount + fluid.vcount
    };
  }

  // ---------- 着色器 ----------
  // WebGL2：sampler2DArray，uv 为层内 0..1；layer 用 flat 传递
  var VERT_V2 = [
    '#version 300 es',
    'in vec3 aPos;',
    'in vec2 aUV;',
    'in float aLayer;',
    'in float aLight;',
    'in vec4 aColor;',
    'uniform mat4 uMVP;',
    'out vec2 vUV;',
    'flat out float vLayer;',
    'out float vLight;',
    'out vec4 vColor;',
    'void main(){',
    '  vUV = aUV; vLayer = aLayer; vLight = aLight; vColor = aColor;',
    '  gl_Position = uMVP * vec4(aPos, 1.0);',
    '}'
  ].join('\n');
  var FRAG_V2 = [
    '#version 300 es',
    'precision highp float;',
    'precision highp sampler2DArray;',
    'in vec2 vUV;',
    'flat in float vLayer;',
    'in float vLight;',
    'in vec4 vColor;',
    'uniform sampler2DArray uTex;',
    'uniform float uCutoff;',
    'uniform float uLodBias;',
    'out vec4 outColor;',
    'void main(){',
    '  vec4 base;',
    '  if (vUV.x < 0.0) { base = vColor; }',
    '  else { base = texture(uTex, vec3(vUV, vLayer), uLodBias) * vColor; }',
    '  if (base.a < uCutoff) discard;',
    '  base.rgb *= vLight;',
    '  outColor = vec4(base.rgb, base.a);',
    '}'
  ].join('\n');

  // WebGL1 回退：单张图集，uv 由层号换算，采样前内缩半像素防止接缝渗色
  var VERT_V1 = [
    'attribute vec3 aPos;',
    'attribute vec2 aUV;',
    'attribute float aLayer;',
    'attribute float aLight;',
    'attribute vec4 aColor;',
    'uniform mat4 uMVP;',
    'varying vec2 vUV;',
    'varying float vLayer;',
    'varying float vLight;',
    'varying vec4 vColor;',
    'void main(){',
    '  vUV = aUV; vLayer = aLayer; vLight = aLight; vColor = aColor;',
    '  gl_Position = uMVP * vec4(aPos, 1.0);',
    '}'
  ].join('\n');
  var FRAG_V1 = [
    '#ifdef GL_FRAGMENT_PRECISION_HIGH',
    'precision highp float;',
    '#else',
    'precision mediump float;',
    '#endif',
    'varying vec2 vUV;',
    'varying float vLayer;',
    'varying float vLight;',
    'varying vec4 vColor;',
    'uniform sampler2D uTex;',
    'uniform float uCutoff;',
    'void main(){',
    '  vec4 base;',
    '  if (vUV.x < 0.0) { base = vColor; }',
    '  else {',
    '    float li = floor(vLayer + 0.5);',
    '    float tx = mod(li, 32.0);',
    '    float ty = floor(li / 32.0);',
    '    // 采样块内 14×14 区域（跳过四边 1px 描边），取像素中心避免跨块',
    '    vec2 auv = vec2((tx * 16.0 + 1.5 + vUV.x * 13.0) / 512.0,',
    '                    1.0 - (ty * 16.0 + 1.5 + (1.0 - vUV.y) * 13.0) / 512.0);',
    '    base = texture2D(uTex, auv) * vColor;',
    '  }',
    '  if (base.a < uCutoff) discard;',
    '  base.rgb *= vLight;',
    '  gl_FragColor = vec4(base.rgb, base.a);',
    '}'
  ].join('\n');

  function compile(gl, type, src) {
    var sh = gl.createShader(type);
    gl.shaderSource(sh, src);
    gl.compileShader(sh);
    if (!gl.getShaderParameter(sh, gl.COMPILE_STATUS)) {
      throw new Error('着色器编译失败：' + gl.getShaderInfoLog(sh));
    }
    return sh;
  }

  function VoxelRenderer(canvas, opts) {
    opts = opts || {};
    this.canvas = canvas;
    var ctxOpts = { antialias: true, alpha: true, premultipliedAlpha: true };
    var gl = canvas.getContext('webgl2', ctxOpts) ||
      canvas.getContext('webgl', ctxOpts) ||
      canvas.getContext('experimental-webgl', ctxOpts);
    if (!gl) throw new Error('当前浏览器不支持 WebGL');
    this.gl = gl;
    this.isWebGL2 = typeof WebGL2RenderingContext !== 'undefined' && gl instanceof WebGL2RenderingContext;
    // 纹理数组需要 1024 层（32×32 图集每格 16×16 独立一层）；不足时回退单图集
    this.useArray = false;
    if (this.isWebGL2) {
      var maxLayers = gl.getParameter(gl.MAX_ARRAY_TEXTURE_LAYERS) || 0;
      this.useArray = maxLayers >= ATLAS_GRID * ATLAS_GRID;
    }
    // 模型顶点数可能超过 65535，WebGL1 需要 32 位索引扩展
    if (!this.isWebGL2 && !gl.getExtension('OES_element_index_uint')) {
      throw new Error('当前浏览器的 WebGL 不支持 32 位索引扩展（OES_element_index_uint）');
    }
    this.atlasUrl = opts.atlasUrl || 'atlas.png';
    this.onAtlasError = opts.onAtlasError || null;
    this.lodBias = opts.lodBias != null ? Number(opts.lodBias) : 0.0;
    this.atlasReady = false;
    this.atlasFailed = false;
    var self = this;
    this.ready = new Promise(function (resolve, reject) { self._atlasResolve = resolve; self._atlasReject = reject; });
    this.ready.catch(function () {});
    this.model = null;
    this.stats = { faces: 0, fluidFaces: 0, vertices: 0 };
    this.autoRotate = true;
    this.yaw = 0.75;
    this.pitch = 0.44;
    this.dist = 120;
    this.radius = 50;
    this.target = [0, 0, 0];
    this.fov = 45 * Math.PI / 180;
    this._pointers = new Map();
    this._mode = null;
    this._last = null;
    this._pinch = 0;
    this._initGL();
    this._initAtlas();
    this._bindEvents();
    function loop() { self._render(); requestAnimationFrame(loop); }
    requestAnimationFrame(loop);
  }

  VoxelRenderer.prototype._initGL = function () {
    var gl = this.gl;
    var prog = gl.createProgram();
    gl.attachShader(prog, compile(gl, gl.VERTEX_SHADER, this.useArray ? VERT_V2 : VERT_V1));
    gl.attachShader(prog, compile(gl, gl.FRAGMENT_SHADER, this.useArray ? FRAG_V2 : FRAG_V1));
    gl.linkProgram(prog);
    if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) {
      throw new Error('着色器链接失败：' + gl.getProgramInfoLog(prog));
    }
    this.prog = prog;
    this.aPos = gl.getAttribLocation(prog, 'aPos');
    this.aUV = gl.getAttribLocation(prog, 'aUV');
    this.aLayer = gl.getAttribLocation(prog, 'aLayer');
    this.aLight = gl.getAttribLocation(prog, 'aLight');
    this.aColor = gl.getAttribLocation(prog, 'aColor');
    this.uMVP = gl.getUniformLocation(prog, 'uMVP');
    this.uTex = gl.getUniformLocation(prog, 'uTex');
    this.uCutoff = gl.getUniformLocation(prog, 'uCutoff');
    this.uLodBias = gl.getUniformLocation(prog, 'uLodBias');
    this.tex = gl.createTexture();
    this.texTarget = this.useArray ? gl.TEXTURE_2D_ARRAY : gl.TEXTURE_2D;
    gl.bindTexture(this.texTarget, this.tex);
    if (this.useArray) {
      gl.texParameteri(gl.TEXTURE_2D_ARRAY, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR);
      gl.texParameteri(gl.TEXTURE_2D_ARRAY, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
      gl.texParameteri(gl.TEXTURE_2D_ARRAY, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
      gl.texParameteri(gl.TEXTURE_2D_ARRAY, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
      // 各向异性过滤进一步压低俯视整图时的斜向纹理闪烁
      var aniso = gl.getExtension('EXT_texture_filter_anisotropic');
      if (aniso) {
        var maxAniso = gl.getParameter(aniso.MAX_TEXTURE_MAX_ANISOTROPY_EXT) || 1;
        gl.texParameterf(gl.TEXTURE_2D_ARRAY, aniso.TEXTURE_MAX_ANISOTROPY_EXT, Math.min(8, maxAniso));
      }
    } else {
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
      gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, 1, 1, 0, gl.RGBA, gl.UNSIGNED_BYTE, new Uint8Array([255, 255, 255, 255]));
    }
    this.buf = {
      ovbo: gl.createBuffer(), oibo: gl.createBuffer(),
      fvbo: gl.createBuffer(), fibo: gl.createBuffer()
    };
    this.counts = { oi: 0, fi: 0 };
  };

  VoxelRenderer.prototype._uploadArrayTexture = function (img) {
    var gl = this.gl;
    var size = img.naturalWidth || img.width;
    var tile = TILE_SIZE;
    var crop = TILE_CROP;
    var grid = ATLAS_GRID;
    var layers = grid * grid;
    var cv = document.createElement('canvas');
    cv.width = size; cv.height = size;
    var ctx = cv.getContext('2d', { willReadFrequently: true });
    ctx.drawImage(img, 0, 0);
    var src = ctx.getImageData(0, 0, size, size).data;
    var rowBytes = crop * 4;
    var layerBytes = crop * crop * 4;
    var data = new Uint8Array(layers * layerBytes);
    for (var ty = 0; ty < grid; ty++) {
      for (var tx = 0; tx < grid; tx++) {
        var layer = ty * grid + tx;
        var dstBase = layer * layerBytes;
        for (var y = 0; y < crop; y++) {
          // 上下翻转：数据第 0 行对应 GL 的 v=0（贴图块底边）；跳过四边 1px 描边
          var srcRow = ty * tile + 1 + (crop - 1 - y);
          var srcOff = (srcRow * size + tx * tile + 1) * 4;
          data.set(src.subarray(srcOff, srcOff + rowBytes), dstBase + y * rowBytes);
        }
      }
    }
    gl.pixelStorei(gl.UNPACK_FLIP_Y_WEBGL, false);
    gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1);
    gl.bindTexture(gl.TEXTURE_2D_ARRAY, this.tex);
    gl.texImage3D(gl.TEXTURE_2D_ARRAY, 0, gl.RGBA8, crop, crop, layers, 0, gl.RGBA, gl.UNSIGNED_BYTE, data);
    gl.generateMipmap(gl.TEXTURE_2D_ARRAY);
    gl.texParameteri(gl.TEXTURE_2D_ARRAY, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR);
    gl.texParameteri(gl.TEXTURE_2D_ARRAY, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
  };

  VoxelRenderer.prototype._initAtlas = function () {
    var self = this;
    var img = new Image();
    img.onload = function () {
      var gl = self.gl;
      if (self.useArray) {
        self._uploadArrayTexture(img);
      } else {
        gl.bindTexture(gl.TEXTURE_2D, self.tex);
        gl.pixelStorei(gl.UNPACK_FLIP_Y_WEBGL, true);
        gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, img);
      }
      self.atlasReady = true;
      self._atlasResolve();
    };
    img.onerror = function () {
      self.atlasFailed = true;
      var err = new Error('贴图 atlas.png 加载失败');
      if (self.onAtlasError) self.onAtlasError(err);
      self._atlasReject(err);
    };
    img.src = this.atlasUrl;
  };

  VoxelRenderer.prototype.loadModel = function (dims, grid, blocks) {
    var t0 = performance.now();
    var built = buildMeshes(dims, grid, blocks);
    var gl = this.gl;
    var b = this.buf;
    gl.bindBuffer(gl.ARRAY_BUFFER, b.ovbo);
    gl.bufferData(gl.ARRAY_BUFFER, built.opaque.v.subarray(0, built.opaque.ni), gl.STATIC_DRAW);
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, b.oibo);
    gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, built.opaque.idx.subarray(0, built.opaque.nidx), gl.STATIC_DRAW);
    gl.bindBuffer(gl.ARRAY_BUFFER, b.fvbo);
    gl.bufferData(gl.ARRAY_BUFFER, built.fluid.v.subarray(0, built.fluid.ni), gl.STATIC_DRAW);
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, b.fibo);
    gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, built.fluid.idx.subarray(0, built.fluid.nidx), gl.STATIC_DRAW);
    this.counts.oi = built.opaque.nidx;
    this.counts.fi = built.fluid.nidx;
    this.stats = { faces: built.faces, fluidFaces: built.fluidFaces, vertices: built.vertices, ms: Math.round(performance.now() - t0) };
    this.radius = 0.5 * Math.sqrt(dims[0] * dims[0] + dims[1] * dims[1] + dims[2] * dims[2]);
    this.dims = [dims[0], dims[1], dims[2]];
    this.resetView();
    return this.stats;
  };

  VoxelRenderer.prototype.resetView = function () {
    this.target = [0, 0, 0];
    this.yaw = 0.75;
    this.pitch = 0.44;
    var d = this.dims || [1, 1, 1];
    // 按当前俯仰下模型投影的包围盒收紧取景：扁平地图也能铺满视口，立方体建筑不裁切
    var rh = 0.5 * Math.hypot(d[0], d[2]); // 水平包围圆柱半径（任意旋转角都成立）
    var hh = rh * Math.sin(this.pitch) + d[1] * 0.5 * Math.cos(this.pitch);
    var tv = Math.tan(this.fov / 2);
    var cw = this.canvas.clientWidth || 1280, ch = this.canvas.clientHeight || 720;
    var aspect = Math.max(0.5, cw / ch);
    var dist = Math.max(hh / tv, rh / (tv * aspect)) * 1.14;
    this.dist = Math.max(dist, this.radius * 0.3);
  };

  VoxelRenderer.prototype._bindEvents = function () {
    var self = this, canvas = this.canvas;
    canvas.addEventListener('contextmenu', function (e) { e.preventDefault(); });
    canvas.addEventListener('pointerdown', function (e) {
      canvas.setPointerCapture(e.pointerId);
      self._pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
      if (self._pointers.size === 1) {
        self._mode = (e.button === 2 || e.shiftKey || e.ctrlKey) ? 'pan' : 'rotate';
        self._last = [e.clientX, e.clientY];
      } else if (self._pointers.size === 2) {
        self._mode = 'pinch';
        self._pinch = self._pinchDist();
      }
      canvas.classList.add('dragging');
    });
    canvas.addEventListener('pointermove', function (e) {
      if (!self._pointers.has(e.pointerId)) return;
      self._pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
      if (self._mode === 'pinch' && self._pointers.size >= 2) {
        var nd = self._pinchDist();
        if (nd > 0 && self._pinch > 0) {
          self.dist = self._clampDist(self.dist * self._pinch / nd);
        }
        self._pinch = nd;
        return;
      }
      if (!self._last) return;
      var dx = e.clientX - self._last[0], dy = e.clientY - self._last[1];
      self._last = [e.clientX, e.clientY];
      if (self._mode === 'rotate') {
        self.yaw -= dx * 0.006;
        self.pitch += dy * 0.006;
        self.pitch = Math.max(-1.45, Math.min(1.45, self.pitch));
      } else if (self._mode === 'pan') {
        self._pan(dx, dy);
      }
    });
    function up(e) {
      self._pointers.delete(e.pointerId);
      if (self._pointers.size === 0) {
        self._mode = null; self._last = null;
        canvas.classList.remove('dragging');
      } else if (self._pointers.size === 1) {
        self._mode = 'rotate';
        var p = self._pointers.values().next().value;
        self._last = [p.x, p.y];
      }
    }
    canvas.addEventListener('pointerup', up);
    canvas.addEventListener('pointercancel', up);
    canvas.addEventListener('wheel', function (e) {
      e.preventDefault();
      self.dist = self._clampDist(self.dist * Math.exp(e.deltaY * 0.0012));
    }, { passive: false });
  };

  VoxelRenderer.prototype._pinchDist = function () {
    var it = this._pointers.values();
    var a = it.next().value, b = it.next().value;
    if (!a || !b) return 0;
    return Math.hypot(a.x - b.x, a.y - b.y);
  };

  VoxelRenderer.prototype._clampDist = function (d) {
    var min = Math.max(this.radius * 0.12, 2);
    var max = this.radius * 18;
    return Math.max(min, Math.min(max, d));
  };

  VoxelRenderer.prototype._pan = function (dx, dy) {
    var eye = this._eye();
    var fx = this.target[0] - eye[0], fy = this.target[1] - eye[1], fz = this.target[2] - eye[2];
    var fl = Math.hypot(fx, fy, fz) || 1; fx /= fl; fy /= fl; fz /= fl;
    // right = forward x up
    var rx = -fz, ry = 0, rz = fx;
    var rl = Math.hypot(rx, ry, rz) || 1; rx /= rl; rz /= rl;
    // up = right x forward
    var ux = ry * fz - rz * fy, uy = rz * fx - rx * fz, uz = rx * fy - ry * fx;
    var k = this.dist * 0.0015;
    this.target[0] += (-rx * dx + ux * dy) * k;
    this.target[1] += (-ry * dx + uy * dy) * k;
    this.target[2] += (-rz * dx + uz * dy) * k;
  };

  VoxelRenderer.prototype._eye = function () {
    var cp = Math.cos(this.pitch), sp = Math.sin(this.pitch);
    return [
      this.target[0] + this.dist * cp * Math.sin(this.yaw),
      this.target[1] + this.dist * sp,
      this.target[2] + this.dist * cp * Math.cos(this.yaw)
    ];
  };

  VoxelRenderer.prototype._resize = function () {
    var c = this.canvas;
    var dpr = Math.min(global.devicePixelRatio || 1, 2);
    var w = Math.max(1, Math.round(c.clientWidth * dpr));
    var h = Math.max(1, Math.round(c.clientHeight * dpr));
    if (c.width !== w || c.height !== h) { c.width = w; c.height = h; }
  };

  VoxelRenderer.prototype._render = function () {
    var gl = this.gl;
    this._resize();
    var w = this.canvas.width, h = this.canvas.height;
    if (!w || !h) return;
    gl.viewport(0, 0, w, h);
    gl.clearColor(0, 0, 0, 0);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    var m = this.model;
    if (!this.counts.oi && !this.counts.fi) return;
    if (this.autoRotate && !this._pointers.size) this.yaw += 0.0022;

    gl.enable(gl.DEPTH_TEST);
    gl.depthFunc(gl.LEQUAL);
    gl.disable(gl.CULL_FACE);
    gl.useProgram(this.prog);

    var proj = mat4Perspective(this.fov, w / h, Math.max(0.1, this.radius * 0.01), this.radius * 40 + 100);
    var view = mat4LookAt(this._eye(), this.target, [0, 1, 0]);
    var mvp = mat4Mul(proj, view);
    gl.uniformMatrix4fv(this.uMVP, false, mvp);
    gl.activeTexture(gl.TEXTURE0);
    gl.bindTexture(this.texTarget, this.tex);
    gl.uniform1i(this.uTex, 0);
    // 提前进入下一级 mip，压低远景整图的周期纹理摩尔纹（放大时仍用 NEAREST 保持像素锐利）
    if (this.uLodBias) gl.uniform1f(this.uLodBias, this.lodBias);

    var stride = FLOATS_PER_VERT * 4;
    function bindAttribs(vbo) {
      gl.bindBuffer(gl.ARRAY_BUFFER, vbo);
      gl.enableVertexAttribArray(this.aPos);
      gl.vertexAttribPointer(this.aPos, 3, gl.FLOAT, false, stride, 0);
      gl.enableVertexAttribArray(this.aUV);
      gl.vertexAttribPointer(this.aUV, 2, gl.FLOAT, false, stride, 12);
      gl.enableVertexAttribArray(this.aLayer);
      gl.vertexAttribPointer(this.aLayer, 1, gl.FLOAT, false, stride, 20);
      gl.enableVertexAttribArray(this.aLight);
      gl.vertexAttribPointer(this.aLight, 1, gl.FLOAT, false, stride, 24);
      gl.enableVertexAttribArray(this.aColor);
      gl.vertexAttribPointer(this.aColor, 4, gl.FLOAT, false, stride, 28);
    }
    var self = this;
    function draw(vbo, ibo, count, cutoff) {
      if (!count) return;
      bindAttribs.call(self, vbo);
      gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, ibo);
      gl.uniform1f(self.uCutoff, cutoff);
      gl.drawElements(gl.TRIANGLES, count, gl.UNSIGNED_INT, 0);
    }

    // 不透明层（图集中个别方块贴图带半透明像素，统一用 alpha 混合 + 0.01 截断）
    gl.enable(gl.BLEND);
    gl.blendFuncSeparate(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA, gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    gl.depthMask(true);
    draw(this.buf.ovbo, this.buf.oibo, this.counts.oi, 0.01);
    // 流体半透明层
    if (this.counts.fi) {
      gl.depthMask(false);
      draw(this.buf.fvbo, this.buf.fibo, this.counts.fi, 0.01);
      gl.depthMask(true);
    }
    gl.disable(gl.BLEND);
  };

  VoxelRenderer.buildMeshes = buildMeshes;
  global.VoxelRenderer = VoxelRenderer;
})(window);
