/* Подарок-вселенная. Всё считается в браузере: небо на дату и город, галактика под голос, ролик.
   Данные подарка лежат в адресе после #, на сервер они не уходят. Голос в ссылку не попадает. */
(function () {
'use strict';

var A = window.Astronomy, T = window.THREE;
var $ = function (id) { return document.getElementById(id); };
var MONTHS = ['января', 'февраля', 'марта', 'апреля', 'мая', 'июня', 'июля', 'августа', 'сентября', 'октября', 'ноября', 'декабря'];
var DEG = Math.PI / 180, R = 100;
var SITE = 'newlisa2024.github.io/space-passport/gift';
var MAX_VOICE = 60, MAX_MSG = 600, SKY_TIME = 8.5;
var EVENTS = ['Небо того самого дня', 'Небо в минуту твоего рождения', 'Небо в день нашей встречи', 'Небо в день нашей свадьбы'];
var EVENTS_MANY = ['Небо того самого дня', 'Небо в минуту вашего рождения', 'Небо в день вашей встречи', 'Небо в день вашей свадьбы'];   // подарок для двоих
var PLANETS = [
  { id: 'Sun', name: 'Солнце', color: '#ffd27a', size: 13 },
  { id: 'Moon', name: 'Луна', color: '#dfe6ff', size: 8 },
  { id: 'Mercury', name: 'Меркурий', color: '#c9c2b8', size: 3.2 },
  { id: 'Venus', name: 'Венера', color: '#fff3d6', size: 5.5 },
  { id: 'Mars', name: 'Марс', color: '#ff8a5c', size: 4 },
  { id: 'Jupiter', name: 'Юпитер', color: '#ffe2b8', size: 5 },
  { id: 'Saturn', name: 'Сатурн', color: '#f1d9a0', size: 4 }
];

var gift = null;            // {to, from, msg, utc, dateText, iso, city, lat, lon}
var voice = null;           // AudioBuffer
var isMaker = true;
var mode = 'galaxy', fade = 1, clock = 0;
var cap = { title: '', sub: '', info: '', msg: '', a: 0, am: 0 };
var chunks = [], idleDur = [];   // пожелание по частям и сколько секунд держать каждую без голоса
var skyCap = null, galCap = null;
var show = null;            // {t, end, rec, voiceOn, dur}
var idleT0 = 0;
var renderer, skyScene, skyCam, galScene, galCam, sky = null, gal = null;
var look = { yaw: 180, pitch: 32, fov: 75 }, orbit = { az: 0.6, el: 0.5, dist: 10.5 };
var audio = { ctx: null, analyser: null, src: null, buf: null, level: 0, peak: 0.1, recDest: null };
var wave = new Float32Array(32), waveAcc = 0;
var comp = null, compCtx = null, recorder = null, recChunks = [], resultUrl = '';
var cities = null, zones = null, picked = null, regionNames = null;

/* ---------- небольшие помощники ---------- */
function clamp(x, a, b) { return x < a ? a : x > b ? b : x; }
function rng(seed) { seed = seed >>> 0; return function () { seed = (seed * 1664525 + 1013904223) >>> 0; return seed / 4294967296; }; }
function gauss(r) { return Math.sqrt(-2 * Math.log(1 - r() * 0.999999)) * Math.cos(6.283185 * r()); }
function norm(s) { return String(s).toLowerCase().replace(/ё/g, 'е').trim(); }
function clean(s, n) { return String(s == null ? '' : s).replace(/[\u0000-\u0009\u000b-\u001f]/g, '').trim().slice(0, n); }
function looksMany(name) { return /(\sи\s|,|&|\+)/i.test(String(name || '')); }   // два имени через «и» или запятую
function pad(n) { return (n < 10 ? '0' : '') + n; }

function tzOffset(ms, tz) {
  var f = new Intl.DateTimeFormat('en-US', { timeZone: tz, hourCycle: 'h23', year: 'numeric', month: 'numeric', day: 'numeric', hour: 'numeric', minute: 'numeric', second: 'numeric' });
  var p = {};
  f.formatToParts(new Date(ms)).forEach(function (x) { p[x.type] = +x.value; });
  return Date.UTC(p.year, p.month - 1, p.day, p.hour % 24, p.minute, p.second) - ms;
}
function zonedToUtc(y, mo, d, h, mi, tz) {
  var local = Date.UTC(y, mo - 1, d, h, mi);
  var utc = local - tzOffset(local, tz);
  return local - tzOffset(utc, tz);
}

function encodeGift(g) {
  var o = { v: 1, e: g.ev, p: g.many ? 1 : 0, t: g.to, f: g.from, m: g.msg, u: Math.round(g.utc / 60000), d: g.dateText, i: g.iso, c: g.city, a: g.lat, o: g.lon };
  var bytes = new TextEncoder().encode(JSON.stringify(o)), s = '';
  for (var i = 0; i < bytes.length; i++) s += String.fromCharCode(bytes[i]);
  return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}
function decodeGift(str) {
  try {
    var s = atob(str.replace(/-/g, '+').replace(/_/g, '/')), bytes = new Uint8Array(s.length);
    for (var i = 0; i < s.length; i++) bytes[i] = s.charCodeAt(i);
    var o = JSON.parse(new TextDecoder().decode(bytes));
    var utc = Number(o.u) * 60000, lat = Number(o.a), lon = Number(o.o);
    if (!isFinite(utc) || !isFinite(lat) || !isFinite(lon) || Math.abs(lat) > 90 || Math.abs(lon) > 180) return null;
    var year = new Date(utc).getUTCFullYear();
    if (!(year >= 1899 && year <= 2101)) return null;
    return { ev: o.e >= 0 && o.e < EVENTS.length ? Math.floor(o.e) : 0, many: o.p === 1 || (o.p === undefined && looksMany(o.t)), to: clean(o.t, 30), from: clean(o.f, 30), msg: clean(o.m, MAX_MSG), utc: utc, dateText: clean(o.d, 40),
      iso: /^\d{4}-\d{2}-\d{2}$/.test(o.i) ? o.i : '', city: clean(o.c, 60), lat: lat, lon: lon };
  } catch (e) { return null; }
}

/* ---------- текстуры и подписи ---------- */
function glowTexture(color) {
  var c = document.createElement('canvas'); c.width = c.height = 128;
  var x = c.getContext('2d'), g = x.createRadialGradient(64, 64, 0, 64, 64, 64);
  g.addColorStop(0, '#ffffff'); g.addColorStop(0.12, color); g.addColorStop(0.45, 'rgba(255,255,255,.12)'); g.addColorStop(1, 'rgba(255,255,255,0)');
  x.globalAlpha = 1; x.fillStyle = g; x.fillRect(0, 0, 128, 128);
  var t = new T.CanvasTexture(c); return t;
}
function moonTexture(frac, waxing, flip) {
  var c = document.createElement('canvas'); c.width = c.height = 128;
  var x = c.getContext('2d'), r = 46;
  x.translate(64, 64); if (waxing === flip) x.scale(-1, 1);
  x.fillStyle = '#1b2236'; x.beginPath(); x.arc(0, 0, r, 0, 7); x.fill();
  x.fillStyle = '#eef1ff'; x.beginPath(); x.arc(0, 0, r, -Math.PI / 2, Math.PI / 2); x.fill();
  x.fillStyle = frac < 0.5 ? '#1b2236' : '#eef1ff';
  x.beginPath(); x.ellipse(0, 0, Math.abs(1 - 2 * frac) * r, r, 0, 0, 7); x.fill();
  return new T.CanvasTexture(c);
}
function label(text, h, color, alpha, spaced) {
  var c = document.createElement('canvas'), x = c.getContext('2d'), font = '500 44px Onest, system-ui, sans-serif';
  var str = spaced ? text.toUpperCase().split('').join('\u200a') : text;
  x.font = font; c.width = Math.ceil(x.measureText(str).width) + 20; c.height = 64;
  x = c.getContext('2d'); x.font = font; x.textBaseline = 'middle'; x.textAlign = 'center';
  x.shadowColor = 'rgba(0,0,0,.9)'; x.shadowBlur = 8; x.fillStyle = color; x.fillText(str, c.width / 2, 34);
  var m = new T.SpriteMaterial({ map: new T.CanvasTexture(c), transparent: true, opacity: alpha, depthTest: false, depthWrite: false });
  var s = new T.Sprite(m); s.scale.set(h * c.width / c.height, h, 1); return s;
}

/* ---------- небо на дату и место ---------- */
function horizonMaker(date, lat, lon) {
  var lst = (A.SiderealTime(date) * 15 + lon) * DEG, sf = Math.sin(lat * DEG), cf = Math.cos(lat * DEG);
  return function (raDeg, decDeg) {                       // возвращает [восток, верх, север]
    var H = lst - raDeg * DEG, sd = Math.sin(decDeg * DEG), cd = Math.cos(decDeg * DEG);
    return [-cd * Math.sin(H), sd * sf + cd * Math.cos(H) * cf, sd * cf - cd * Math.cos(H) * sf];
  };
}
function moonPhrase(angle, up) {
  var w;
  if (angle < 10 || angle > 350) return 'Было новолуние, Луна пряталась';
  if (angle < 80) w = 'тонкий растущий месяц';
  else if (angle < 100) w = 'ровно половина растущей Луны';
  else if (angle < 168) w = 'почти полная растущая Луна';
  else if (angle < 192) w = 'полная Луна';
  else if (angle < 260) w = 'почти полная убывающая Луна';
  else if (angle < 280) w = 'ровно половина убывающей Луны';
  else w = 'тонкий убывающий месяц';
  return up ? 'Светила ' + w : 'Под горизонтом ждала своего часа ' + w;
}
function listWords(a) { return a.length < 2 ? a.join('') : a.slice(0, -1).join(', ') + ' и ' + a[a.length - 1]; }
// делит пожелание на части примерно по 110 знаков, по границам предложений
function splitMsg(text) {
  var out = [], cur = '';
  function push() { if (cur.trim()) out.push(cur.trim()); cur = ''; }
  (String(text).replace(/\s+/g, ' ').match(/[^.!?…]+[.!?…]*\s*/g) || []).forEach(function (sent) {
    if (cur && (cur + sent).length > 115) push();
    if (sent.length <= 115) { cur += sent; return; }
    push(); var lim = Math.ceil(sent.length / Math.ceil(sent.length / 110)) + 8;      // длинное предложение делим на равные части
    sent.trim().split(' ').forEach(function (w) { if (cur && (cur + ' ' + w).length > lim) push(); cur += (cur ? ' ' : '') + w; });
    push();
  });
  push(); return out;
}
var starVS = 'attribute float aSize;attribute vec3 aColor;attribute float aSeed;uniform float uPx;uniform float uTime;varying vec3 vC;' +
  'void main(){vC=aColor*(0.86+0.14*sin(uTime*2.6+aSeed*40.0));gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.0);gl_PointSize=max(1.4,aSize*uPx);}';
var starFS = 'precision mediump float;varying vec3 vC;void main(){float d=length(gl_PointCoord-0.5);float a=smoothstep(0.5,0.08,d);gl_FragColor=vec4(vC*a,a);}';

function buildSky(data) {
  if (sky) { skyScene.remove(sky.group); sky.group.traverse(function (o) { if (o.geometry) o.geometry.dispose(); if (o.material) { if (o.material.map) o.material.map.dispose(); o.material.dispose(); } }); }
  var date = new Date(gift.utc), hor = horizonMaker(date, gift.lat, gift.lon), group = new T.Group();
  function vec(h, r) { return new T.Vector3(h[0] * r, h[1] * r, -h[2] * r); }
  var pos = [], col = [], size = [], seed = [], i, h, S = data.stars, r = rng(7);

  for (i = 0; i < S.length; i += 4) {
    h = hor(S[i] / 100, S[i + 1] / 100); if (h[1] < -0.01) continue;
    var mag = S[i + 2] / 10, bv = clamp(S[i + 3] / 10, -0.3, 1.8), k = (bv + 0.3) / 2.1;
    var b = clamp(1.4 - mag * 0.17, 0.36, 1) * clamp(h[1] * 6 + 0.35, 0.35, 1);          // у горизонта звёзды тусклее
    pos.push(h[0] * R, h[1] * R, -h[2] * R);
    col.push(b * (0.72 + 0.28 * Math.min(1, k * 1.6)), b * (0.82 + 0.14 * (1 - Math.abs(k - 0.45) * 2)), b * (1 - 0.5 * k));
    size.push(Math.max(1.8, 9.2 - mag * 1.3)); seed.push(r());
  }
  // Млечный Путь: слабые точки вдоль плоскости Галактики
  var G = [[-0.0548755604, 0.4941094279, -0.8676661490], [-0.8734370902, -0.4448296300, -0.1980763734], [-0.4838350155, 0.7469822445, 0.4559837762]];
  for (i = 0; i < 9000; i++) {
    var l = r() < 0.45 ? gauss(r) * 0.9 : r() * 6.2832, wide = 0.07 + 0.11 * Math.exp(-Math.pow(Math.atan2(Math.sin(l), Math.cos(l)) / 0.8, 2));
    var bb = gauss(r) * wide, gx = Math.cos(bb) * Math.cos(l), gy = Math.cos(bb) * Math.sin(l), gz = Math.sin(bb);
    var ex = G[0][0] * gx + G[0][1] * gy + G[0][2] * gz, ey = G[1][0] * gx + G[1][1] * gy + G[1][2] * gz, ez = G[2][0] * gx + G[2][1] * gy + G[2][2] * gz;
    h = hor(Math.atan2(ey, ex) / DEG, Math.asin(ez) / DEG); if (h[1] < 0.02) continue;
    var q = (0.10 + 0.16 * r()) * clamp(h[1] * 5, 0.2, 1);
    pos.push(h[0] * R, h[1] * R, -h[2] * R); col.push(q * 0.85, q * 0.9, q * 1.1); size.push(2.2 + r() * 3.2); seed.push(r());
  }
  var geo = new T.BufferGeometry();
  geo.setAttribute('position', new T.Float32BufferAttribute(pos, 3));
  geo.setAttribute('aColor', new T.Float32BufferAttribute(col, 3));
  geo.setAttribute('aSize', new T.Float32BufferAttribute(size, 1));
  geo.setAttribute('aSeed', new T.Float32BufferAttribute(seed, 1));
  var mat = new T.ShaderMaterial({ vertexShader: starVS, fragmentShader: starFS, uniforms: { uPx: { value: 1 }, uTime: { value: 0 } }, transparent: true, depthTest: false, depthWrite: false, blending: T.AdditiveBlending });
  var stars = new T.Points(geo, mat); stars.frustumCulled = false; group.add(stars);

  var L = data.lines, lp = [];
  for (i = 0; i < L.length; i += 4) {
    var a = hor(L[i] / 100, L[i + 1] / 100), c = hor(L[i + 2] / 100, L[i + 3] / 100);
    if (a[1] < 0 || c[1] < 0) continue;
    lp.push(a[0] * R, a[1] * R, -a[2] * R, c[0] * R, c[1] * R, -c[2] * R);
  }
  var lg = new T.BufferGeometry(); lg.setAttribute('position', new T.Float32BufferAttribute(lp, 3));
  group.add(new T.LineSegments(lg, new T.LineBasicMaterial({ color: 0x8fa6ff, transparent: true, opacity: 0.2, depthTest: false })));

  data.cons.forEach(function (c) {
    if (c[3] > 2) return; var p = hor(c[1], c[2]); if (p[1] < 0.12) return;
    var s = label(c[0], 2.5, '#9fb2ff', 0.5, true); s.position.copy(vec(p, R * 0.99)); group.add(s);
  });
  data.named.forEach(function (n) {
    var p = hor(n[1], n[2]); if (p[1] < 0.06) return;
    var s = label(n[0], 2.3, '#dfe6ff', 0.7); s.center.set(0.5, 1.35); s.position.copy(vec(p, R * 0.99)); group.add(s);
  });

  var obs = new A.Observer(gift.lat, gift.lon, 0), up = [], sunAlt = -90, best = null, moonUp = false;
  PLANETS.forEach(function (p) {
    var eq = A.Equator(A.Body[p.id], date, obs, false, true), hz = hor(eq.ra * 15, eq.dec), alt = Math.asin(clamp(hz[1], -1, 1)) / DEG;
    if (p.id === 'Sun') sunAlt = alt;
    if (alt < 0.5) return;
    var az = (Math.atan2(hz[0], hz[2]) / DEG + 360) % 360;
    if (p.id === 'Moon') moonUp = true;
    if (p.id !== 'Sun') { up.push(p.name); if (!best || p.id === 'Moon' || (best.id !== 'Moon' && p.size > best.size)) best = { id: p.id, size: p.size, az: az, alt: alt }; }
    var glow = new T.Sprite(new T.SpriteMaterial({ map: glowTexture(p.color), transparent: true, depthTest: false, depthWrite: false, blending: T.AdditiveBlending }));
    var k = p.id === 'Moon' ? 2.2 : 1; glow.scale.set(p.size * k, p.size * k, 1); glow.position.copy(vec(hz, R * 0.98)); group.add(glow);
    if (p.id === 'Moon') {
      var frac = A.Illumination(A.Body.Moon, date).phase_fraction, ang = A.MoonPhase(date);
      var disc = new T.Sprite(new T.SpriteMaterial({ map: moonTexture(frac, ang < 180, gift.lat < 0), transparent: true, depthTest: false, depthWrite: false }));
      disc.scale.set(6.4, 6.4, 1); disc.position.copy(vec(hz, R * 0.97)); group.add(disc);
    }
    var s = label(p.name, 2.9, p.color, 0.95); s.center.set(0.5, p.id === 'Moon' || p.id === 'Sun' ? 2.1 : 1.5); s.position.copy(vec(hz, R * 0.96)); group.add(s);
  });

  // земля, свечение у горизонта и стороны света
  var ground = new T.Mesh(new T.SphereGeometry(R * 1.05, 48, 12, 0, 6.2832, Math.PI / 2, Math.PI / 2), new T.MeshBasicMaterial({ color: 0x02040a, side: T.BackSide, depthTest: false }));
  ground.renderOrder = 5; group.add(ground);
  var gc = document.createElement('canvas'); gc.width = 4; gc.height = 128;
  var gx2 = gc.getContext('2d'), gr = gx2.createLinearGradient(0, 128, 0, 0), warm = sunAlt > -14;
  gr.addColorStop(0, warm ? 'rgba(255,170,110,.55)' : 'rgba(70,100,190,.42)'); gr.addColorStop(0.35, warm ? 'rgba(120,110,190,.2)' : 'rgba(50,70,150,.16)'); gr.addColorStop(1, 'rgba(0,0,0,0)');
  gx2.fillStyle = gr; gx2.fillRect(0, 0, 4, 128);
  var band = new T.Mesh(new T.CylinderGeometry(R * 1.02, R * 1.02, R * 0.7, 48, 1, true), new T.MeshBasicMaterial({ map: new T.CanvasTexture(gc), transparent: true, side: T.BackSide, depthTest: false, depthWrite: false, blending: T.AdditiveBlending }));
  band.position.y = R * 0.35; band.renderOrder = 6; group.add(band);
  [['С', 0], ['В', 90], ['Ю', 180], ['З', 270]].forEach(function (c) {
    var s = label(c[0], 3, '#ffc857', 0.8), a = c[1] * DEG; s.renderOrder = 7;
    s.position.set(Math.sin(a) * R * 0.95, R * 0.035, -Math.cos(a) * R * 0.95); group.add(s);
  });

  skyScene.add(group);
  sky = { group: group, stars: mat };
  look.yaw = best ? best.az : 180; look.pitch = best ? clamp(best.alt + 16, 34, 62) : 38;

  var pl = up.filter(function (n) { return n !== 'Луна'; });
  var info = 'Именно так стояли звёзды над этим местом в ту минуту. ' + moonPhrase(A.MoonPhase(date), moonUp) +
    (pl.length ? (pl.length > 1 ? ', на небе были ' : ', на небе был ') + listWords(pl) : '') + '.';
  if (sunAlt > -6) info += ' Было светло, и звёзды прятались за светом дня.';
  info += ' Такой рисунок неба бывает один раз.';
  skyCap = { title: (gift.many ? EVENTS_MANY : EVENTS)[gift.ev] || EVENTS[0], sub: (gift.city ? gift.city + ', ' : '') + gift.dateText, info: info, msg: '' };
  galCap = { title: (gift.to ? gift.to + ', это ' : 'Это ') + (gift.many ? 'ваша' : 'твоя') + ' вселенная', sub: gift.from ? 'С любовью, ' + gift.from : '',
    info: voice ? 'Галактика оживает от голоса: каждое слово расходится по ней волной' : '', msg: '' };
  chunks = splitMsg(gift.msg); idleDur = chunks.map(function (c) { return Math.max(3, c.length / 15); });
}

/* ---------- галактика ---------- */
var galVS = 'attribute float aR;attribute float aTh;attribute float aY;attribute float aSize;attribute float aSeed;attribute vec3 aColor;' +
  'uniform float uTime;uniform float uPx;uniform float uWave[32];varying vec3 vC;' +
  'void main(){float f=clamp(aR/6.0,0.0,1.0)*30.0;int i=int(floor(f));float w=mix(uWave[i],uWave[i+1],fract(f));' +
  'float th=aTh+uTime*0.22/(0.6+aR);float r=aR*(1.0+w*0.09);' +
  'vec3 p=vec3(cos(th)*r,aY*(1.0+w*1.2)+w*0.5*sin(aSeed*40.0)*smoothstep(0.3,1.6,aR),sin(th)*r);' +
  'vec4 mv=modelViewMatrix*vec4(p,1.0);gl_Position=projectionMatrix*mv;gl_PointSize=max(1.2,aSize*uPx*(1.0+w*1.5)/(-mv.z));vC=aColor*(0.7+w*1.5);}';

function buildGalaxy(seedNum) {
  if (gal) { galScene.remove(gal.group); gal.group.traverse(function (o) { if (o.geometry) o.geometry.dispose(); if (o.material) { if (o.material.map) o.material.map.dispose(); o.material.dispose(); } }); }
  var r = rng(seedNum), N = 42000, arms = 2 + Math.floor(r() * 3), hueA = r(), hueB = (hueA + 0.3 + r() * 0.25) % 1, wind = 0.6 + r() * 0.35;
  var aR = [], aTh = [], aY = [], aS = [], aSeed = [], col = [], pos = [], c = new T.Color(), i;
  for (i = 0; i < N; i++) {
    var rad, th, y, bright;
    if (i < N * 0.2) {
      rad = Math.abs(gauss(r)) * 0.55; th = r() * 6.2832; y = gauss(r) * 0.3 * Math.exp(-rad);
      c.setHSL(0.09 + r() * 0.04, 0.85, 0.62 + r() * 0.2); bright = 0.5;
    } else {
      rad = 0.45 + Math.pow(r(), 0.75) * 5.5; th = Math.floor(r() * arms) * 6.2832 / arms + rad * wind + gauss(r) * 0.3 * (1 - rad / 9);
      y = gauss(r) * 0.07 * (1 + (6 - rad) * 0.06);
      c.setHSL(r() < 0.6 ? hueA : hueB, 0.75, 0.6 + r() * 0.22); bright = 0.3 + 0.5 * (1 - rad / 6.4);
      if (r() < 0.04) { c.setHSL(0.95, 0.8, 0.7); bright = 0.9; }
    }
    aR.push(rad); aTh.push(th); aY.push(y); aS.push((16 + r() * r() * 60) * (i < N * 0.2 ? 1.2 : 1)); aSeed.push(r());
    col.push(c.r * bright, c.g * bright, c.b * bright); pos.push(Math.cos(th) * rad, y, Math.sin(th) * rad);
  }
  var geo = new T.BufferGeometry();
  geo.setAttribute('position', new T.Float32BufferAttribute(pos, 3));
  geo.setAttribute('aR', new T.Float32BufferAttribute(aR, 1)); geo.setAttribute('aTh', new T.Float32BufferAttribute(aTh, 1));
  geo.setAttribute('aY', new T.Float32BufferAttribute(aY, 1)); geo.setAttribute('aSize', new T.Float32BufferAttribute(aS, 1));
  geo.setAttribute('aSeed', new T.Float32BufferAttribute(aSeed, 1)); geo.setAttribute('aColor', new T.Float32BufferAttribute(col, 3));
  var mat = new T.ShaderMaterial({ vertexShader: galVS, fragmentShader: starFS, uniforms: { uTime: { value: 0 }, uPx: { value: 1 }, uWave: { value: wave } }, transparent: true, depthTest: false, depthWrite: false, blending: T.AdditiveBlending });
  var pts = new T.Points(geo, mat); pts.frustumCulled = false;
  var group = new T.Group(); group.add(pts);
  var core = new T.Sprite(new T.SpriteMaterial({ map: glowTexture('#ffd9a0'), transparent: true, depthTest: false, depthWrite: false, blending: T.AdditiveBlending, opacity: 0.85 }));
  group.add(core);
  // далёкие звёзды вокруг
  var bp = [], bc = [], bs = [], bd = [];
  for (i = 0; i < 2600; i++) {
    var u = r() * 2 - 1, t = r() * 6.2832, s = Math.sqrt(1 - u * u), d = 60 + r() * 30, q = 0.25 + r() * 0.6;
    bp.push(s * Math.cos(t) * d, u * d, s * Math.sin(t) * d); bc.push(q * 0.9, q * 0.95, q * 1.1); bs.push(1.5 + r() * 2.6); bd.push(r());
  }
  var bg = new T.BufferGeometry();
  bg.setAttribute('position', new T.Float32BufferAttribute(bp, 3)); bg.setAttribute('aColor', new T.Float32BufferAttribute(bc, 3));
  bg.setAttribute('aSize', new T.Float32BufferAttribute(bs, 1)); bg.setAttribute('aSeed', new T.Float32BufferAttribute(bd, 1));
  var bm = new T.ShaderMaterial({ vertexShader: starVS, fragmentShader: starFS, uniforms: { uPx: { value: 1 }, uTime: { value: 0 } }, transparent: true, depthTest: false, depthWrite: false, blending: T.AdditiveBlending });
  var back = new T.Points(bg, bm); back.frustumCulled = false; group.add(back);
  group.rotation.z = 0.12;
  galScene.add(group);
  gal = { group: group, mat: mat, core: core, back: bm };
}

/* ---------- звук ---------- */
function ensureAudio() {
  if (!audio.ctx) {
    var AC = window.AudioContext || window.webkitAudioContext; if (!AC) return null;
    audio.ctx = new AC(); audio.analyser = audio.ctx.createAnalyser(); audio.analyser.fftSize = 1024;
    audio.buf = new Uint8Array(audio.analyser.fftSize); audio.analyser.connect(audio.ctx.destination);
  }
  if (audio.ctx.state === 'suspended') audio.ctx.resume();
  return audio.ctx;
}
function stopVoice() { if (audio.src) { try { audio.src.onended = null; audio.src.stop(); } catch (e) {} audio.src.disconnect(); audio.src = null; } }
function playVoice() {
  stopVoice(); if (!voice || !ensureAudio()) return;
  var s = audio.ctx.createBufferSource(); s.buffer = voice; s.connect(audio.analyser);
  s.onended = function () { if (audio.src === s) audio.src = null; };
  audio.src = s; audio.peak = 0.1; s.start();
}
function readLevel(dt) {
  var target;
  if (audio.src) {
    audio.analyser.getByteTimeDomainData(audio.buf);
    for (var i = 0, sum = 0; i < audio.buf.length; i++) { var v = (audio.buf[i] - 128) / 128; sum += v * v; }
    var rms = Math.sqrt(sum / audio.buf.length);
    audio.peak = Math.max(rms, audio.peak * Math.pow(0.6, dt), 0.05);
    target = clamp(rms / audio.peak, 0, 1);
  } else {                                                   // без голоса галактика бьётся как сердце
    var ph = (clock * 0.95) % 1;
    target = 0.55 * Math.exp(-Math.pow((ph - 0.08) / 0.05, 2)) + 0.4 * Math.exp(-Math.pow((ph - 0.3) / 0.06, 2));
  }
  audio.level += (target - audio.level) * Math.min(1, dt * (target > audio.level ? 28 : 7));
  waveAcc += dt;
  while (waveAcc > 1 / 30) { waveAcc -= 1 / 30; for (var j = wave.length - 1; j > 0; j--) wave[j] = wave[j - 1] * 0.985; wave[0] = audio.level; }
}

/* ---------- сцена ---------- */
function initScene() {
  var canvas = $('stage');
  renderer = new T.WebGLRenderer({ canvas: canvas, antialias: false, alpha: false, powerPreference: 'high-performance' });
  renderer.setClearColor(0x04060d, 1);
  skyScene = new T.Scene(); galScene = new T.Scene();
  skyCam = new T.PerspectiveCamera(75, 1, 0.1, 400); galCam = new T.PerspectiveCamera(50, 1, 0.1, 400);
  resize();
  window.addEventListener('resize', resize);
  var pts = {}, pinch = 0;
  function count() { return Object.keys(pts).length; }
  canvas.addEventListener('pointerdown', function (e) { pts[e.pointerId] = [e.clientX, e.clientY]; canvas.classList.add('drag'); try { canvas.setPointerCapture(e.pointerId); } catch (x) {} });
  canvas.addEventListener('pointermove', function (e) {
    var p = pts[e.pointerId]; if (!p) return;
    var dx = e.clientX - p[0], dy = e.clientY - p[1]; p[0] = e.clientX; p[1] = e.clientY;
    if (count() === 2) {
      var k = Object.keys(pts), d = Math.hypot(pts[k[0]][0] - pts[k[1]][0], pts[k[0]][1] - pts[k[1]][1]);
      if (pinch) zoom(pinch / d); pinch = d; return;
    }
    if (mode === 'sky') { var s = look.fov / window.innerHeight; look.yaw = (look.yaw - dx * s + 360) % 360; look.pitch = clamp(look.pitch + dy * s, -5, 88); }
    else { orbit.az -= dx * 0.006; orbit.el = clamp(orbit.el + dy * 0.005, 0.08, 1.5); }
  });
  function up(e) { delete pts[e.pointerId]; pinch = 0; if (!count()) canvas.classList.remove('drag'); }
  canvas.addEventListener('pointerup', up); canvas.addEventListener('pointercancel', up);
  function zoom(f) { if (mode === 'sky') look.fov = clamp(look.fov * f, 28, 95); else orbit.dist = clamp(orbit.dist * f, 4, 22); }
  canvas.addEventListener('wheel', function (e) { e.preventDefault(); zoom(e.deltaY > 0 ? 1.08 : 0.93); }, { passive: false });
}
function resize() {
  if (compCtx) return;
  var w = window.innerWidth, h = window.innerHeight;
  renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2)); renderer.setSize(w, h, false);
  setAspect(w / h);
}
function setAspect(a) {
  skyCam.aspect = galCam.aspect = a; look.baseFov = a < 1 ? 78 : 62; galCam.fov = a < 1 ? 62 : 46;
  skyCam.updateProjectionMatrix(); galCam.updateProjectionMatrix();
}

function setDom() {
  $('capTitle').textContent = cap.title; $('capSub').textContent = cap.sub; $('capInfo').textContent = cap.info; $('capMsg').textContent = cap.msg;
}
function useCap(c) { if (cap.title !== c.title || cap.info !== c.info) { cap.title = c.title; cap.sub = c.sub; cap.info = c.info; setDom(); } }
// показывает ту часть пожелания, чьё время пришло: t секунд от начала, dur это длительности частей
function msgAt(t, dur, loop) {
  var total = dur.reduce(function (a, b) { return a + b; }, 0), i, st = 0, text = '', a = 0;
  if (chunks.length && total > 0) {
    if (loop) t = ((t % total) + total) % total;
    for (i = 0; i < chunks.length; i++, st += dur[i - 1]) if (t >= st && (t < st + dur[i] || (!loop && i === chunks.length - 1))) {
      text = chunks[i]; a = clamp(Math.min((t - st) / 0.35, loop || i < chunks.length - 1 ? (st + dur[i] - t) / 0.35 : 1), 0, 1); break;
    }
  }
  if (text !== cap.msg && (text || a === 0)) { cap.msg = text; $('capMsg').textContent = text; }
  return text ? a : 0;
}

function frame(dt) {
  clock += dt;
  readLevel(dt);
  if (show) tickShow(dt);
  else if (gift && !$('hud').hidden) cap.am = mode === 'galaxy' ? msgAt(clock - idleT0, idleDur, true) : 0;
  var buf = renderer.getDrawingBufferSize(new T.Vector2()), px = buf.y / 900;
  if (mode === 'sky' && sky) {
    skyCam.fov = look.fov * (look.baseFov / 75); skyCam.updateProjectionMatrix();
    var a = look.yaw * DEG, p = look.pitch * DEG;
    skyCam.position.set(0, 0, 0); skyCam.lookAt(Math.sin(a) * Math.cos(p), Math.sin(p), -Math.cos(a) * Math.cos(p));
    sky.stars.uniforms.uPx.value = px * (75 / skyCam.fov) * 0.9 + 0.35; sky.stars.uniforms.uTime.value = clock;
    renderer.render(skyScene, skyCam);
  } else if (gal) {
    if (!show || !show.rec) orbit.az += dt * 0.05; else orbit.az += dt * 0.09;
    var ce = Math.cos(orbit.el), d = orbit.dist * (galCam.aspect < 1 ? 1.25 : 1);
    galCam.position.set(Math.sin(orbit.az) * ce * d, Math.sin(orbit.el) * d, Math.cos(orbit.az) * ce * d); galCam.lookAt(0, 0, 0);
    gal.mat.uniforms.uTime.value = clock; gal.mat.uniforms.uPx.value = px * (galCam.aspect < 1 ? 0.9 : 1.15);
    gal.back.uniforms.uPx.value = px; gal.back.uniforms.uTime.value = clock;
    var cs = 2.6 + audio.level * 2.2; gal.core.scale.set(cs, cs, 1);
    renderer.render(galScene, galCam);
  }
  $('fade').style.opacity = fade.toFixed(3);
  var o = cap.a.toFixed(3);
  $('capTitle').style.opacity = o; $('capSub').style.opacity = o; $('capInfo').style.opacity = o; $('capMsg').style.opacity = cap.am.toFixed(3);
  if (compCtx) drawComposite();
}

/* ---------- показ: небо, потом галактика с голосом ---------- */
function startShow(rec) {
  stopVoice();
  var dur = idleDur.slice(), sum = dur.reduce(function (a, b) { return a + b; }, 0);
  if (voice && sum > 0) dur = dur.map(function (d) { return d / sum * Math.max(voice.duration, chunks.length * 1.5); });   // части идут в такт голосу
  var g = Math.max(voice ? voice.duration + 2.2 : 0, 9.5, dur.reduce(function (a, b) { return a + b; }, 0) + 2.6);
  show = { t: 0, end: SKY_TIME + g, rec: !!rec, voiceOn: false, dur: dur };
  fade = 1; cap.a = cap.am = 0; orbit.el = 0.5; orbit.dist = 10.5; look.fov = 75;
  $('bar').hidden = true; $('hud').hidden = false;
}
function tickShow(dt) {
  var s = show, t = (s.t += dt);
  if (t < SKY_TIME) {
    mode = 'sky'; useCap(skyCap); look.yaw = (look.yaw + dt * 2.2) % 360;
    var out = clamp((t - (SKY_TIME - 0.7)) / 0.7, 0, 1);
    fade = t < 0.9 ? 1 - t / 0.9 : out; cap.a = clamp((t - 0.5) / 0.9, 0, 1) * (1 - out); cap.am = 0;
  } else {
    var tg = t - SKY_TIME, endOut = s.rec ? clamp((t - (s.end - 0.8)) / 0.8, 0, 1) : 0;
    mode = 'galaxy'; useCap(galCap);
    if (!s.voiceOn && tg > 0.5) { s.voiceOn = true; playVoice(); }
    fade = tg < 0.8 ? 1 - tg / 0.8 : endOut; cap.a = clamp((tg - 0.4) / 0.9, 0, 1) * (1 - endOut); cap.am = msgAt(tg - 0.6, s.dur, false) * (1 - endOut);
  }
  if (t >= s.end) endShow();
}
function endShow() {
  var wasRec = show && show.rec; show = null; fade = 0; cap.a = 1; cap.am = 0; idleT0 = clock;
  if (wasRec) { stopRecording(); return; }
  setMode('galaxy'); $('bar').hidden = false;
}
function setMode(m) {
  mode = m; useCap(m === 'sky' ? skyCap : galCap); cap.a = 1; idleT0 = clock;
  $('toSky').setAttribute('aria-pressed', m === 'sky'); $('toGalaxy').setAttribute('aria-pressed', m === 'galaxy');
}

/* ---------- ролик ---------- */
function pickMime() {
  if (!window.MediaRecorder || !HTMLCanvasElement.prototype.captureStream) return '';
  var list = ['video/mp4;codecs=avc1.42E01E,mp4a.40.2', 'video/mp4;codecs=avc1.42E01E', 'video/webm;codecs=vp9,opus', 'video/webm;codecs=vp8,opus', 'video/webm', 'video/mp4'];
  if (/[?&]fmt=webm/.test(location.search)) list = list.slice(2, 5);
  for (var i = 0; i < list.length; i++) if (MediaRecorder.isTypeSupported(list[i])) return list[i];
  return '';
}
function wrap(ctx, text, maxW) {
  var out = [];
  String(text).split('\n').forEach(function (par) {
    var line = '';
    par.split(/\s+/).forEach(function (w) { var t = line ? line + ' ' + w : w; if (line && ctx.measureText(t).width > maxW) { out.push(line); line = w; } else line = t; });
    out.push(line);
  });
  return out;
}
function drawComposite() {
  var c = compCtx, W = comp.width, H = comp.height, y;
  c.globalAlpha = 1; c.drawImage(renderer.domElement, 0, 0, W, H);
  c.textAlign = 'center'; c.textBaseline = 'alphabetic'; c.shadowColor = 'rgba(0,0,0,.9)'; c.shadowBlur = 16;
  c.globalAlpha = cap.a; c.fillStyle = '#e9ecf7';
  c.font = '500 40px Unbounded, Onest, sans-serif'; y = 150;
  wrap(c, cap.title, W - 110).forEach(function (l) { c.fillText(l, W / 2, y); y += 52; });
  c.font = '400 28px Onest, sans-serif'; if (cap.sub) { c.fillText(cap.sub, W / 2, y + 2); y += 44; }
  c.font = '400 24px Onest, sans-serif'; c.fillStyle = '#c3cae0'; y += 6;
  if (cap.info) wrap(c, cap.info, W - 110).forEach(function (l) { c.fillText(l, W / 2, y + 2); y += 34; });
  if (cap.msg) {
    c.globalAlpha = cap.am; c.fillStyle = '#e9ecf7'; c.font = '500 34px Onest, sans-serif';
    var lines = wrap(c, cap.msg, W - 150); y = H - 150 - lines.length * 46;
    c.save(); c.shadowBlur = 0; c.globalAlpha = cap.am * 0.55; c.fillStyle = '#04060d'; var bw = 0; lines.forEach(function (l) { bw = Math.max(bw, c.measureText(l).width); });
    c.beginPath(); if (c.roundRect) c.roundRect(W / 2 - bw / 2 - 28, y - 52, bw + 56, lines.length * 46 + 34, 24); else c.rect(W / 2 - bw / 2 - 28, y - 52, bw + 56, lines.length * 46 + 34); c.fill(); c.restore();
    lines.forEach(function (l) { c.fillText(l, W / 2, y); y += 46; });
  }
  c.globalAlpha = 0.6; c.shadowBlur = 8; c.fillStyle = '#e9ecf7'; c.font = '400 20px Onest, sans-serif'; c.fillText(SITE, W / 2, H - 48);
  c.shadowBlur = 0; c.globalAlpha = fade; c.fillStyle = '#000'; c.fillRect(0, 0, W, H); c.globalAlpha = 1;
}
function startRecording() {
  var mime = pickMime(); if (!mime) return;
  ensureAudio();
  var fonts = document.fonts ? Promise.all([document.fonts.load('500 40px Unbounded'), document.fonts.load('500 34px Onest'), document.fonts.load('400 28px Onest')]).catch(function () {}) : Promise.resolve();
  fonts.then(function () {
    comp = document.createElement('canvas'); comp.width = 720; comp.height = 1280; compCtx = comp.getContext('2d');
    stopVoice(); show = null; fade = 1; cap.a = cap.am = 0; $('bar').hidden = true;
    document.body.classList.add('rec'); comp.id = 'recView'; document.body.appendChild(comp); $('recNote').hidden = false;
    renderer.setPixelRatio(1); renderer.setSize(720, 1280, false); setAspect(720 / 1280);
    var stream = comp.captureStream(30);
    if (audio.ctx) {
      audio.recDest = audio.ctx.createMediaStreamDestination(); audio.analyser.connect(audio.recDest);
      // неслышный тон держит звуковую дорожку с первой секунды: без неё запись теряет начало, а голос съезжает
      audio.hum = audio.ctx.createOscillator(); var hg = audio.ctx.createGain(); hg.gain.value = 0.0004; audio.hum.frequency.value = 40;
      audio.hum.connect(hg); hg.connect(audio.recDest); audio.hum.start(); audio.recDest.stream.getAudioTracks().forEach(function (t) { stream.addTrack(t); }); }
    recChunks = [];
    recorder = new MediaRecorder(stream, { mimeType: mime, videoBitsPerSecond: 5000000, audioBitsPerSecond: 128000 });
    recorder.onstop = function () { finishRecording(mime); };
    var begun = false, begin = function () { if (!begun && recorder) { begun = true; startShow(true); $('hud').hidden = true; } };
    recorder.ondataavailable = function (e) { if (e.data && e.data.size) recChunks.push(e.data); };
    recorder.onstart = function () { setTimeout(begin, 150); };
    setTimeout(begin, 1500);
    drawComposite(); recorder.start(250);
    $('hud').hidden = true;
  });
}
function stopRecording() { if (recorder && recorder.state !== 'inactive') recorder.stop(); }
function finishRecording(mime) {
  if (audio.hum) { try { audio.hum.stop(); } catch (e) {} audio.hum = null; }
  if (audio.recDest) { try { audio.analyser.disconnect(audio.recDest); } catch (e) {} audio.recDest = null; }
  recorder = null; if (comp && comp.parentNode) comp.parentNode.removeChild(comp); $('recNote').hidden = true;
  comp = compCtx = null; document.body.classList.remove('rec'); resize();
  $('hud').hidden = false; setMode('galaxy'); $('bar').hidden = false;
  var type = mime.split(';')[0], ext = type === 'video/mp4' ? 'mp4' : 'webm', blob = new Blob(recChunks, { type: type }); recChunks = [];
  if (resultUrl) URL.revokeObjectURL(resultUrl); resultUrl = URL.createObjectURL(blob);
  var name = 'podarok-vselennaya.' + ext, file = null;
  try { file = new File([blob], name, { type: type }); } catch (e) {}
  $('resVideo').src = resultUrl; $('resSave').href = resultUrl; $('resSave').download = name;
  $('resHint').textContent = ext === 'mp4' ? 'Файл MP4, его принимают Telegram, WhatsApp и VK.' : 'Этот браузер записал файл WebM. Для MP4 откройте страницу в Chrome или Safari.';
  var can = file && navigator.canShare && navigator.canShare({ files: [file] });
  $('resShare').hidden = !can;
  $('resShare').onclick = function () { navigator.share({ files: [file], title: 'Подарок-вселенная' }).catch(function () {}); };
  $('result').hidden = false;
}

/* ---------- кнопки под сценой ---------- */
function button(text, fn, cls) { var b = document.createElement('button'); b.type = 'button'; b.textContent = text; if (cls) b.className = cls; b.addEventListener('click', fn); return b; }
function linkBtn(text, href, cls) { var a = document.createElement('a'); a.className = 'btn' + (cls ? ' ' + cls : ''); a.textContent = text; a.href = href; return a; }
function giftUrl() { return location.origin + location.pathname + '#g=' + encodeGift(gift); }
function buildActions() {
  var box = $('actions'); box.textContent = ''; $('barHint').textContent = '';
  if (isMaker) {
    box.appendChild(button('Скопировать ссылку', function () {
      var url = giftUrl(), hint = $('barHint');
      function done() { hint.textContent = 'Ссылка скопирована. По ней откроются небо, галактика и ваши слова. Голос попадает только в ролик.'; }
      function manual() { hint.textContent = url; }
      if (navigator.clipboard && navigator.clipboard.writeText) navigator.clipboard.writeText(url).then(done, manual); else manual();
    }, 'primary'));
    if (pickMime()) box.appendChild(button(voice ? 'Сделать ролик с голосом' : 'Сделать ролик', function () { $('barHint').textContent = ''; startRecording(); }));
    box.appendChild(button('Ещё раз', function () { ensureAudio(); startShow(false); }));
    box.appendChild(button('Изменить', function () { stopVoice(); show = null; $('hud').hidden = true; $('make').hidden = false; fade = 0.55; mode = 'galaxy'; }));
  } else {
    box.appendChild(button('Ещё раз', function () { startShow(false); }));
    if (gift.iso) box.appendChild(linkBtn('Планеты в этот день', '../#d-' + gift.iso));
    box.appendChild(linkBtn('Сделать свою', './', 'primary'));
  }
}

/* ---------- форма ---------- */
function formError(msg) { var e = $('formErr'); e.textContent = msg; e.hidden = !msg; }
function loadCities() {
  $('cityState').textContent = 'Загружаем список городов…';
  fetch('data/cities.json?v=1').then(function (r) { if (!r.ok) throw 0; return r.json(); }).then(function (d) {
    cities = d.cities; zones = d.zones; $('cityState').textContent = '';
    try { regionNames = new Intl.DisplayNames(['ru'], { type: 'region' }); } catch (e) {}
    cities.forEach(function (c) { c.push(norm(c[0]), norm(c[1])); });
    suggest();
  }).catch(function () { $('cityState').textContent = 'Список городов не загрузился. Обновите страницу.'; });
}
function country(cc) { try { return regionNames ? regionNames.of(cc) : cc; } catch (e) { return cc; } }
function suggest() {
  var box = $('cityList'), q = norm($('fCity').value); box.textContent = '';
  if (!cities || q.length < 2 || (picked && norm(picked[0]) === q)) { box.hidden = true; return; }
  var found = [], i;
  for (i = 0; i < cities.length && found.length < 6; i++) if (cities[i][6] === q || cities[i][7] === q) found.push(cities[i]);      // точное название первым
  for (i = 0; i < cities.length && found.length < 6; i++) if (found.indexOf(cities[i]) < 0 && (cities[i][6].indexOf(q) === 0 || cities[i][7].indexOf(q) === 0)) found.push(cities[i]);
  for (i = 0; i < cities.length && found.length < 6; i++) if (found.indexOf(cities[i]) < 0 && (cities[i][6].indexOf(q) > 0 || cities[i][7].indexOf(q) > 0)) found.push(cities[i]);
  found.forEach(function (c) {
    var b = document.createElement('button'), s = document.createElement('small'); b.type = 'button';
    b.appendChild(document.createTextNode(c[0])); s.textContent = country(c[2]); b.appendChild(s);
    b.addEventListener('click', function () { picked = c; $('fCity').value = c[0]; box.hidden = true; $('cityState').textContent = c[0] + ', ' + country(c[2]); formError(''); });
    box.appendChild(b);
  });
  box.hidden = !found.length;
  if (!found.length) $('cityState').textContent = 'Такого города в списке нет. Выберите ближайший крупный город.';
  else if (!picked) $('cityState').textContent = '';
}
function submit(e) {
  e.preventDefault();
  var d = /^(\d{4})-(\d{2})-(\d{2})$/.exec($('fDate').value), t = /^(\d{2}):(\d{2})/.exec($('fTime').value);
  if (!d || +d[1] < 1900 || +d[1] > 2100) return formError('Выберите дату с 1900 по 2100 год.');
  if (!t) return formError('Укажите время. Если не помните, оставьте 21:00.');
  if (!picked || norm(picked[0]) !== norm($('fCity').value)) return formError('Выберите город из списка подсказок.');
  var utc; try { utc = zonedToUtc(+d[1], +d[2], +d[3], +t[1], +t[2], zones[picked[5]]); } catch (x) { utc = Date.UTC(+d[1], +d[2] - 1, +d[3], +t[1], +t[2]) - picked[4] / 15 * 3600000; }
  formError('');
  gift = { to: clean($('fTo').value, 30), from: clean($('fFrom').value, 30), msg: clean($('fMsg').value, MAX_MSG), ev: +$('fEvent').value || 0, many: $('fMany').checked, utc: utc,
    dateText: (+d[3]) + ' ' + MONTHS[+d[2] - 1] + ' ' + d[1] + ', ' + t[1] + ':' + t[2], iso: d[0], city: picked[0], lat: picked[3], lon: picked[4] };
  ensureAudio();
  openGift();
}
function openGift() {
  loadSky().then(function (data) {
    buildSky(data); buildGalaxy(Math.round(gift.utc / 60000) ^ Math.round((gift.lat + 90) * 1000 + gift.lon * 7));
    buildActions(); $('make').hidden = true; $('gate').hidden = true; startShow(false);
  }).catch(function () { formError('Не удалось загрузить каталог звёзд. Проверьте интернет и попробуйте ещё раз.'); $('gateFrom').textContent = 'Не удалось загрузить каталог звёзд. Обновите страницу.'; });
}
var skyData = null;
function loadSky() { return skyData ? Promise.resolve(skyData) : fetch('data/sky.json?v=1').then(function (r) { if (!r.ok) throw 0; return r.json(); }).then(function (d) { skyData = d; return d; }); }

/* ---------- запись голоса ---------- */
var manyTouched = false;
var mic = { rec: null, stream: null, chunks: [], timer: 0, t0: 0 };
var VOICE_HINT = 'Прочитайте вслух своё пожелание: в подарке прозвучит именно эта запись, ваш живой голос. Слова появятся перед глазами, когда начнётся запись. До 60 секунд. Голос остаётся на вашем устройстве и попадает только в ролик.';
function voiceState(msg) { $('voiceState').textContent = msg; }
function setVoice(buf) {
  if (buf && buf.duration > MAX_VOICE + 0.5) {
    var ctx = audio.ctx, n = Math.floor(MAX_VOICE * buf.sampleRate), cut = ctx.createBuffer(buf.numberOfChannels, n, buf.sampleRate);
    for (var ch = 0; ch < buf.numberOfChannels; ch++) cut.copyToChannel(buf.getChannelData(ch).subarray(0, n), ch);
    buf = cut;
  }
  voice = buf; $('voiceDel').hidden = !buf;
  voiceState(buf ? 'Голос записан: ' + Math.round(buf.duration) + ' с. Он остаётся на вашем устройстве и попадает только в ролик.' : VOICE_HINT);
}
function decode(blob) {
  if (!ensureAudio()) return voiceState('Этот браузер не умеет работать со звуком.');
  blob.arrayBuffer().then(function (ab) { return new Promise(function (ok, bad) { var p = audio.ctx.decodeAudioData(ab, ok, bad); if (p && p.then) p.then(ok, bad); }); })
    .then(setVoice, function () { voiceState('Не получилось прочитать запись. Попробуйте записать голос прямо здесь или выберите файл MP3 или M4A.'); });
}
function stopMic() {
  clearInterval(mic.timer); $('recBtn').classList.remove('on'); $('recBtn').textContent = 'Записать голос'; $('readBox').hidden = true;
  if (mic.rec && mic.rec.state !== 'inactive') mic.rec.stop();
  if (mic.stream) mic.stream.getTracks().forEach(function (t) { t.stop(); });
  mic.stream = null;
}
function toggleMic() {
  if (mic.rec && mic.rec.state === 'recording') return stopMic();
  if (!navigator.mediaDevices || !window.MediaRecorder) return voiceState('Этот браузер не умеет записывать звук. Выберите готовую запись.');
  ensureAudio();
  navigator.mediaDevices.getUserMedia({ audio: true }).then(function (stream) {
    mic.stream = stream; mic.chunks = []; mic.rec = new MediaRecorder(stream);
    mic.rec.ondataavailable = function (e) { if (e.data && e.data.size) mic.chunks.push(e.data); };
    mic.rec.onstop = function () { decode(new Blob(mic.chunks, { type: mic.rec.mimeType || 'audio/webm' })); };
    mic.rec.start(); mic.t0 = Date.now(); $('recBtn').classList.add('on');
    var words = clean($('fMsg').value, MAX_MSG); $('readText').textContent = words || 'Скажите своими словами то, что хотите пожелать.'; $('readBox').hidden = false;
    function tick() { var s = Math.floor((Date.now() - mic.t0) / 1000); $('recBtn').textContent = 'Стоп · 0:' + pad(s); voiceState('Идёт запись, осталось ' + (MAX_VOICE - s) + ' с. Закончили читать, нажмите «Стоп».'); if (s >= MAX_VOICE) stopMic(); }
    tick(); mic.timer = setInterval(tick, 250);
  }).catch(function () { voiceState('Нет доступа к микрофону. Разрешите его в браузере или выберите готовую запись.'); });
}

/* ---------- запуск ---------- */
function start() {
  var m = /^#g=([A-Za-z0-9_-]+)$/.exec(location.hash), g = m ? decodeGift(m[1]) : null;
  initScene();
  buildGalaxy(20261224);
  var last = performance.now();
  if (!window.__manualClock) (function loop(now) { var dt = Math.min(compCtx ? 0.5 : 0.1, (now - last) / 1000); last = now; frame(dt); requestAnimationFrame(loop); })(last);
  window.__gift = { frame: frame, state: function () { return { mode: mode, fade: fade, show: show, cap: cap, level: audio.level }; }, setVoice: function (b) { ensureAudio(); setVoice(b); }, audio: audio };

  window.addEventListener('hashchange', function () { location.reload(); });
  $('toSky').addEventListener('click', function () { setMode('sky'); });
  $('toGalaxy').addEventListener('click', function () { setMode('galaxy'); });
  $('resClose').addEventListener('click', function () { $('result').hidden = true; $('resVideo').pause(); });
  var ready = document.fonts && document.fonts.load ? Promise.race([Promise.all([document.fonts.load('500 44px Onest', 'Яя'), document.fonts.load('500 40px Unbounded', 'Яя')]), new Promise(function (ok) { setTimeout(ok, 2500); })]).catch(function () {}) : Promise.resolve();

  if (g) {
    isMaker = false; gift = g; fade = 0.55;
    $('gateTitle').textContent = (g.to ? g.to + ', для ' : 'Для ') + (g.many ? 'вас' : 'тебя') + ' подарок';
    $('gateFrom').textContent = g.from ? 'С любовью, ' + g.from : 'Небо одного особенного дня';
    $('gate').hidden = false;
    $('openGift').addEventListener('click', function () { ensureAudio(); ready.then(openGift); });
    return;
  }
  if (m) history.replaceState(null, '', location.pathname);
  fade = 0.55;
  var now = new Date(); $('fDate').value = now.getFullYear() + '-' + pad(now.getMonth() + 1) + '-' + pad(now.getDate());
  $('make').hidden = false;
  loadCities();
  $('fCity').addEventListener('input', function () { if (picked && norm(picked[0]) !== norm($('fCity').value)) { picked = null; $('cityState').textContent = ''; } suggest(); });
  $('form').addEventListener('submit', function (e) { e.preventDefault(); var ev = e; ready.then(function () { submit(ev); }); });
  // два имени через «и» или запятую: сами отмечаем, что подарок для двоих
  function preview() {
    var to = clean($('fTo').value, 30), from = clean($('fFrom').value, 30);
    if (!manyTouched) $('fMany').checked = looksMany(to);
    $('namePreview').textContent = 'Так будет написано в подарке: «' + (to || 'Аня') + ', это ' + ($('fMany').checked ? 'ваша' : 'твоя') + ' вселенная. С любовью, ' + (from || 'Миша') + '»';
  }
  $('fTo').addEventListener('input', preview); $('fFrom').addEventListener('input', preview);
  $('fMany').addEventListener('change', function () { manyTouched = true; preview(); });
  preview();
  $('recBtn').addEventListener('click', toggleMic);
  function count() { $('msgCount').textContent = $('fMsg').value.length + ' из ' + MAX_MSG; }
  $('fMsg').addEventListener('input', count); count();
  $('fAudio').addEventListener('change', function () { var f = this.files && this.files[0]; this.value = ''; if (f) decode(f); });
  $('voiceDel').addEventListener('click', function () { stopVoice(); setVoice(null); });
}
if (!A || !T) { document.body.textContent = 'Страница не загрузилась полностью. Обновите её.'; }
else {
  try { start(); } catch (e) { $('fade').style.opacity = 0; $('make').hidden = false; formError('Этот браузер не показывает 3D. Откройте страницу в Chrome, Safari или Яндекс Браузере.'); }
}
})();
