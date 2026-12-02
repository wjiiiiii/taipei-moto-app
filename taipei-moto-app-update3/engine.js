/* engine.js — 把 API 的計算搬進瀏覽器（和 Python 版同一套演算法）
 * 提供 Engine.call(path, opts)，回傳和 API 相同格式的資料：/places /plans /route /dining /parking
 * 資料檔放在 data/ 資料夾（由 export_static.py 產生）。瀏覽器與 Node 都能執行（Node 用來和 Python 版比對）。
 */
(function (root) {
  'use strict';
  const DETOUR = 1.3, SPEED_KMH = 25.0, MIN_TIME_DIFF_MIN = 3, MIN_REL_DIFF = 0.10;
  const SLOT_BOUNDS = [[0, 6, '深夜（0-6點）'], [6, 9, '早峰（6-9點）'], [9, 12, '上午（9-12點）'], [12, 14, '午間（12-14點）'],
    [14, 18, '下午（14-18點）'], [18, 21, '晚峰（18-21點）'], [21, 24, '夜間（21-24點）']];
  const BBOX = [24.95, 25.22, 121.44, 121.68];
  const NODE_ZONE_M = 200.0, Z_CAP = 30.0, LAMS = [['最快', 0.0], ['平衡', 0.5], ['最安全', 2.0]];
  const TEA_RE = /咖啡|coffee|cafe|café|茶|甜|蛋糕|烘焙|bakery|冰|dessert|鬆餅|布丁|可麗餅|拿鐵|latte|starbucks|星巴克|路易莎|louisa|85度|麵包/i;

  // ---------- 和 Python 一致的小工具 ----------
  function roundHalfEven(x) { const f = Math.floor(x), d = x - f; if (d < 0.5) return f; if (d > 0.5) return f + 1; return f % 2 === 0 ? f : f + 1; }
  function pyRound(x, nd) {
    if (!nd) return roundHalfEven(x);
    const ex = Math.abs(x).toFixed(40), dot = ex.indexOf('.'), tail = ex.slice(dot + 1 + nd);      // 用精確的十進位展開判斷是不是剛好在中間
    if (/^50*$/.test(tail)) { const k = 10 ** nd, f = Math.floor(Math.abs(x) * k); return Math.sign(x) * (f % 2 === 0 ? f : f + 1) / k; }   // 剛好在中間：和 Python 一樣取偶數
    return Number(x.toFixed(nd));
  }
  function fixed0(x) { const r = roundHalfEven(Math.abs(x)); return String(r); }
  function fmtG(x) { return String(Number(x.toPrecision(6))); }
  const rad = x => x * Math.PI / 180;
  function haversine(a, b) {
    const la1 = rad(a.lat), lo1 = rad(a.lng), la2 = rad(b.lat), lo2 = rad(b.lng);
    const h = Math.sin((la2 - la1) / 2) ** 2 + Math.cos(la1) * Math.cos(la2) * Math.sin((lo2 - lo1) / 2) ** 2;
    return 6371 * 2 * Math.asin(Math.sqrt(h));
  }
  function slotOf(min) { const h = (min / 60) % 24; for (const [lo, hi, n] of SLOT_BOUNDS) if (h >= lo && h < hi) return n; return SLOT_BOUNDS[6][2]; }
  function hhmm(min) { const m = ((roundHalfEven(min) % 1440) + 1440) % 1440; return String(Math.floor(m / 60)).padStart(2, '0') + ':' + String(m % 60).padStart(2, '0'); }
  function parseHHMM(s) {
    const m = /^(\d{1,2}):(\d{2})$/.exec(String(s)); if (!m || +m[1] > 23 || +m[2] > 59) throw new Error(`時間格式應為 HH:MM（收到 '${s}'）`);
    return +m[1] * 60 + +m[2];
  }
  function* permutations(arr) {
    const n = arr.length; if (n === 0) { yield []; return; }
    for (let i = 0; i < n; i++) { const rest = arr.slice(0, i).concat(arr.slice(i + 1)); for (const p of permutations(rest)) yield [arr[i]].concat(p); }
  }

  function buildCSR(P, nN, nE) {
    const cnt = new Int32Array(nN + 1); for (let i = 0; i < nE; i++) cnt[P.eu[i] + 1]++;
    for (let i = 0; i < nN; i++) cnt[i + 1] += cnt[i];
    const fill = cnt.slice(0, nN), order = new Int32Array(nE);
    for (let i = 0; i < nE; i++) order[fill[P.eu[i]]++] = i;
    P.start = cnt; P.order = order; P.to = new Int32Array(nE); for (let p = 0; p < nE; p++) P.to[p] = P.ev[order[p]];
  }

  // ---------- 資料 ----------
  const D = { ready: null, places: [], byId: {}, risk: null, pack: null, poi: null };

  async function load(loader) {
    const [places, risk, man, poi] = await Promise.all([loader('places.json', 'json'), loader('risk.json', 'json'), loader('pack.json', 'json'), loader('poi.json', 'json')]);
    D.places = places; D.byId = {}; places.forEach(p => { D.byId[p.id] = p; });
    D.risk = risk;
    D.poi = poi.map(r => ({ name: r[0], lat: r[1], lng: r[2], tea: !!r[3] }));
    const bin = async (n, T) => new T(await loader(n + '.bin', 'buf'));
    const P = { man };
    [P.lat, P.lon, P.eu, P.ev, P.len, P.seg, P.node, P.geoOff, P.geoPts] = await Promise.all([bin('node_lat', Float64Array), bin('node_lon', Float64Array), bin('eu', Int32Array), bin('ev', Int32Array), bin('elen', Float64Array), bin('seg_risk', Float32Array), bin('node_risk', Float32Array), bin('geo_off', Int32Array), bin('geo_pts', Float32Array)]);
    const nN = man.n_nodes, nE = man.n_edges;
    // CSR 鄰接表（依起點穩定排序）
    buildCSR(P, nN, nE);
    P.cell = {}; man.cells.forEach((c, i) => { P.cell[man.slots[c[0]] + '|' + c[1] + '|' + c[2]] = i; });
    P.cache = {}; D.pack = P;
  }

  // ---------- 行程方案（route_engine.py） ----------
  const lvl = i => i <= D.risk.q1 ? '低' : (i <= D.risk.q2 ? '中' : '高');
  const idxOf = (pid, slot) => D.risk.table[pid][slot][0];
  function evaluate(start, order, depart, dwell, ret, speed) {
    speed = speed || SPEED_KMH;
    const stops = [start, ...order, ...(ret ? [start] : [])];
    let t = depart, ride = 0, expo = 0; const legs = [];
    for (let i = 0; i < stops.length - 1; i++) {
      const a = D.byId[stops[i]], b = D.byId[stops[i + 1]];
      const km = haversine(a, b) * DETOUR, mins = km / speed * 60, slot = slotOf(t + mins / 2);
      const idx = (idxOf(stops[i], slot) + idxOf(stops[i + 1], slot)) / 2;
      legs.push({ a: a.name, b: b.name, km, minutes: mins, depart: t, arrive: t + mins, slot, index: idx, level: lvl(idx) });
      ride += mins; expo += idx * mins; t += mins;
      if (i + 1 < stops.length - 1) t += dwell;
    }
    ride = Number(ride.toFixed(9)); expo = Number(expo.toFixed(9));   // 同 Python：去掉浮點誤差
    return { order, legs, ride_min: ride, avg_index: ride ? expo / ride : 0, end_clock: t, tag: '' };
  }
  const allPlans = (s, spots, dep, dw, ret, sp) => Array.from(permutations(spots), o => evaluate(s, o, dep, dw, ret, sp));
  const timeDiffers = (a, b) => Math.abs(a.ride_min - b.ride_min) >= Math.max(MIN_TIME_DIFF_MIN, MIN_REL_DIFF * Math.min(a.ride_min, b.ride_min));
  const riskDiffers = (a, b) => Math.abs(a.avg_index - b.avg_index) >= MIN_REL_DIFF * Math.max(a.avg_index, b.avg_index, 1e-9);
  const pareto = ps => ps.filter(p => !ps.some(q => q !== p && q.ride_min <= p.ride_min && q.avg_index <= p.avg_index && (q.ride_min < p.ride_min || q.avg_index < p.avg_index)));
  function minBy(arr, key) { let best = arr[0], bk = key(best); for (let i = 1; i < arr.length; i++) { const k = key(arr[i]); if (cmpKey(k, bk) < 0) { best = arr[i]; bk = k; } } return best; }
  function cmpKey(a, b) { if (Array.isArray(a)) { for (let i = 0; i < a.length; i++) { if (a[i] < b[i]) return -1; if (a[i] > b[i]) return 1; } return 0; } return a < b ? -1 : a > b ? 1 : 0; }
  function bestPlans(start, spots, dep, dw, ret, sp) {
    const plans = allPlans(start, spots, dep, dw, ret, sp), front = pareto(plans);
    const F = minBy(front, p => [p.ride_min, p.avg_index]), S = minBy(front, p => [p.avg_index, p.ride_min]);
    const tmin = Math.min(...plans.map(p => p.ride_min)), tmax = Math.max(...plans.map(p => p.ride_min));
    const rmin = Math.min(...plans.map(p => p.avg_index)), rmax = Math.max(...plans.map(p => p.avg_index));
    const tn = p => (p.ride_min - tmin) / ((tmax - tmin) || 1), rn = p => (p.avg_index - rmin) / ((rmax - rmin) || 1);
    const B = minBy(front, p => 0.5 * tn(p) + 0.5 * rn(p));
    let cards = [S];
    if (F !== S) { const t = timeDiffers(F, S), r = riskDiffers(F, S); if (t && r) cards.push(F); else if (t) cards = [F]; }
    if (cards.every(c => B !== c && (timeDiffers(B, c) || riskDiffers(B, c)))) cards.push(B);
    cards.sort((a, b) => (a.avg_index - b.avg_index) || (-a.ride_min - -b.ride_min));
    const labels = { 1: ['最推薦'], 2: ['最安全', '最快'], 3: ['最安全', '平衡', '最快'] }[cards.length];
    cards.forEach((c, i) => { c.tag = labels[i]; });
    return [cards, plans.length];
  }
  function diffText(plan, ref, name) {
    const dt = plan.ride_min - ref.ride_min, dr = ref.avg_index ? (plan.avg_index - ref.avg_index) / ref.avg_index * 100 : 0;
    const t = dt >= 0.5 ? `多花 ${fixed0(dt)} 分鐘` : (dt <= -0.5 ? `少花 ${fixed0(-dt)} 分鐘` : '時間差不多');
    const r = dr <= -1 ? `風險指數低 ${fixed0(-dr)}%` : (dr >= 1 ? `風險指數高 ${fixed0(dr)}%` : '風險相近');
    return `與${name}相比：${t}，${r}`;
  }
  function tradeoff(plan, plans) {
    if (plans.length < 2) return [];
    const fast = minBy(plans, p => p.ride_min), safe = minBy(plans, p => p.avg_index), out = [];
    if (plan !== fast) out.push(diffText(plan, fast, '最快方案'));
    if (plan !== safe) out.push(diffText(plan, safe, '最安全方案'));
    return out;
  }
  function headline(plans) {
    if (plans.length < 2) return null;
    const fast = minBy(plans, p => p.ride_min), safe = minBy(plans, p => p.avg_index);
    return diffText(safe, fast, '最快方案').replace('與最快方案相比：', '最安全方案比最快方案');
  }
  const typesOf = (txt, n = 2) => String(txt).split('、').filter(t => t && !t.startsWith('其他') && !t.includes('對照表未列')).slice(0, n);
  const conf = n => n >= 100 ? 'high' : (n >= 30 ? 'medium' : 'low');
  const metaObj = () => ({ data_year: 114, events: D.risk.n_city, definition: '114 年臺北市死傷交通事故（每起事故只記第 1 當事人）；此處取第 1 當事人為機車者。指數是事故密度相對全市平均的倍數，是件數指標，不是發生事故的機率（沒有車流量）。', api_version: 'static-1.0' });

  function plansCall(req) {
    const bad = [req.start, ...req.stops].filter(i => !D.byId[i]);
    if (bad.length || new Set(req.stops).size !== req.stops.length) throw new Error(`地點 id 無效或重複：${bad.length ? bad : req.stops}`);
    if (req.stops.length < 2 || req.stops.length > 4) throw new Error('選擇的內容不符合規則，請檢查地點數量（要 2～4 個）。');
    const dwell = req.dwell_min == null ? 60 : req.dwell_min, ret = !!req.return_to_start;
    const [cards, n] = bestPlans(req.start, req.stops, parseHHMM(req.depart || '10:00'), dwell, ret, req.speed_kmh ? +req.speed_kmh : 0);
    const safest = minBy(cards, p => p.avg_index), high = p => p.legs.filter(l => l.level === '高').length, out = [];
    for (const p of cards) {
      const stops = [req.start, ...p.order, ...(ret ? [req.start] : [])], legs = [];
      p.legs.forEach((l, i) => {
        const bId = stops[i + 1], rb = D.risk.table[bId][l.slot], nAcc = rb[1];
        legs.push({ from_id: stops[i], to_id: bId, from: l.a, to: l.b, km: pyRound(l.km, 1), minutes: roundHalfEven(l.minutes), departs: hhmm(l.depart), slot: l.slot,
          risk_level: l.level, risk_index: pyRound(l.index, 2), dest_accidents_500m: nAcc, confidence: conf(nAcc), dest_top_types: typesOf(rb[2]) });
      });
      const worst = legs.reduce((a, g) => g.risk_index > a.risk_index ? g : a, legs[0]), why = [];
      if (worst.risk_level === '低') why.push('這個順序整體風險不高，沒有特別需要避開的路段。');
      else {
        const t = worst.dest_top_types.length ? `，常見${worst.dest_top_types.join('、')}` : '';
        why.push(`風險最高的一段是「${worst.from} → ${worst.to}」（${worst.slot.split('（')[0]}，指數 ${fmtPy(worst.risk_index)}，${worst.risk_level}）：${worst.to} 周邊 500 公尺在 114 年有 ${worst.dest_accidents_500m} 起事故${t}。`);
      }
      if (cards.length > 1) {
        const k = high(p) - high(safest);
        if (p === safest && cards.some(c => high(c) > high(p))) why.push(`這個順序比其他方案少經過 ${Math.max(...cards.map(high)) - high(p)} 段高風險路段，所以風險較低。`);
        else if (k > 0) why.push(`比最安全的順序多經過 ${k} 段高風險路段，換來較短的時間。`);
      }
      if (p.legs.some(l => l.slot === '早峰（6-9點）' || l.slot === '晚峰（18-21點）')) why.push('有路程落在上下班尖峰，全市這兩個時段的事故本來就比較多。');
      out.push({ label: p.tag, order: p.order.map(i => ({ id: i, name: D.byId[i].name })), ride_minutes: roundHalfEven(p.ride_min), ends_at: hhmm(p.end_clock),
        avg_risk_index: pyRound(p.avg_index, 2), risk_level: lvl(p.avg_index), tradeoff: tradeoff(p, cards), why, legs });
    }
    return { orders_compared: n, headline: headline(cards), plans: out,
      basis: [`資料：114 年臺北市死傷交通事故（每起事故只記第 1 當事人），取第 1 當事人為機車者共 ${D.risk.n_city.toLocaleString('en-US')} 起。`,
        '算法：風險指數＝地點周邊 500 公尺的事故密度 ÷ 全市平均；每一段取兩端地點指數的平均；只有時間或風險差 10% 以上的順序，才會被當成不同方案。',
        '限制：這是事故「件數」指標，不是發生事故的機率（沒有車流量）；路線是直線估算，不是導航；同一地點在不同時段的差別不穩定，僅供參考。'],
      notes: ['路線為直線距離×1.3、時速 25 公里的估算，非導航結果。', '此端點使用逐地點×時段的原始指數（尚未平滑）。'], meta: metaObj() };
  }
  const fmtPy = x => { const s = String(x); return s.includes('.') || s.includes('e') ? s : s + '.0'; };

  // ---------- 風險路線（risk_router.py） ----------
  class Heap {
    constructor() { this.d = []; this.n = []; }
    less(i, j) { return this.d[i] < this.d[j] || (this.d[i] === this.d[j] && this.n[i] < this.n[j]); }
    swap(i, j) { [this.d[i], this.d[j]] = [this.d[j], this.d[i]]; [this.n[i], this.n[j]] = [this.n[j], this.n[i]]; }
    push(d, n) { this.d.push(d); this.n.push(n); let i = this.d.length - 1; while (i > 0) { const p = (i - 1) >> 1; if (this.less(i, p)) { this.swap(i, p); i = p; } else break; } }
    pop() { const rd = this.d[0], rn = this.n[0], ld = this.d.pop(), ln = this.n.pop(); if (this.d.length) { this.d[0] = ld; this.n[0] = ln; let i = 0, L = this.d.length; for (;;) { let l = 2 * i + 1, r = l + 1, m = i; if (l < L && this.less(l, m)) m = l; if (r < L && this.less(r, m)) m = r; if (m === i) break; this.swap(i, m); i = m; } } return [rd, rn]; }
    get size() { return this.d.length; }
  }
  function table(cell, speed) {
    const P = D.pack, key = cell + '|' + speed; if (P.cache[key]) return P.cache[key];
    const nE = P.man.n_edges, h = new Float64Array(nE), rSeg = new Float64Array(nE), rNode = new Float64Array(nE), z = new Float64Array(nE), ratio = [];
    const tot = new Float64Array(nE), nodeFac = NODE_ZONE_M / 1000.0 / speed, nN = P.man.n_nodes;
    for (let i = 0; i < nE; i++) {
      const km = P.len[i] / 1000.0; h[i] = km / speed;
      rSeg[i] = P.seg[cell * nE + i] / 1000.0 * km * h[i];
      rNode[i] = P.node[cell * nN + P.ev[i]] / 1000.0 * nodeFac;
      tot[i] = rSeg[i] + rNode[i];
      if (h[i] > 0 && tot[i] > 0) ratio.push(tot[i] / h[i]);
    }
    let ref = 1.0;
    if (ratio.length) { ratio.sort((a, b) => a - b); const m = ratio.length >> 1; ref = ratio.length % 2 ? ratio[m] : (ratio[m - 1] + ratio[m]) / 2; }
    for (let i = 0; i < nE; i++) z[i] = h[i] > 0 ? Math.min(tot[i] / h[i] / ref, Z_CAP) : 0.0;
    return (P.cache[key] = { h, rSeg, rNode, z });
  }
  function dijkstra(P, src, dst, w) {
    const dist = new Float64Array(P.man.n_nodes).fill(1e30), prevN = new Int32Array(P.man.n_nodes).fill(-1), prevP = new Int32Array(P.man.n_nodes);
    dist[src] = 0; const pq = new Heap(); pq.push(0, src);
    while (pq.size) {
      const [d, u] = pq.pop(); if (u === dst) break; if (d > dist[u]) continue;
      for (let p = P.start[u]; p < P.start[u + 1]; p++) { const v = P.to[p], nd = d + w[p]; if (nd < dist[v]) { dist[v] = nd; prevN[v] = u; prevP[v] = p; pq.push(nd, v); } }
    }
    if (dist[dst] >= 1e30) return null;
    const nodes = [dst], edges = []; while (nodes[nodes.length - 1] !== src) { const v = nodes[nodes.length - 1]; edges.push(P.order[prevP[v]]); nodes.push(prevN[v]); }
    return [nodes.reverse(), edges.reverse()];
  }
  function snap(lat, lon) {
    const P = D.pack, c = Math.cos(rad(lat)); let bi = 0, bd = Infinity;
    for (let i = 0; i < P.lat.length; i++) { const d = Math.hypot((P.lat[i] - lat) * 111000.0, (P.lon[i] - lon) * 111000.0 * c); if (d < bd) { bd = d; bi = i; } }
    return [bi, bd];
  }
  function plan(o, d, slot, wk, rain, speed) {
    const P = D.pack, ck = `${slot}|${wk}|${rain}`;
    if (!(ck in P.cell)) return { error: `不支援的情境：${slot}、weekend=${wk}、rain=${rain}` };
    const T = table(P.cell[ck], speed), routes = {};
    for (const [name, lam] of LAMS) {
      const w = new Float64Array(P.man.n_edges); for (let p = 0; p < w.length; p++) { const e = P.order[p]; w[p] = T.h[e] * (1.0 + lam * T.z[e]); }
      const res = dijkstra(D.pack, o, d, w); if (!res) return { error: '找不到可行駛的路線（起訖點可能在機車不能通行的路段）' };
      const [nodes, edges] = res; let km = 0, hr = 0, rs = 0, rn = 0;
      for (const e of edges) { km += P.len[e]; hr += T.h[e]; rs += T.rSeg[e]; rn += T.rNode[e]; }
      const hits = edges.map(e => [P.ev[e], T.rNode[e]]).sort((a, b) => b[1] - a[1]).slice(0, 5).filter(x => x[1] > 0).map(x => [x[0], P.man.names[x[0]], x[1]]);
      routes[name] = { edges, lam, dist_km: km / 1000.0, minutes: hr * 60.0, risk: rs + rn, top_nodes: hits };
    }
    const base = routes['最快'];
    for (const r of Object.values(routes)) {
      r.extra_km = r.dist_km - base.dist_km; r.extra_min = r.minutes - base.minutes;
      r.risk_change_pct = base.risk > 0 ? (r.risk / base.risk - 1.0) * 100.0 : 0.0;
      const drop = -r.risk_change_pct; r.cp = (r.extra_km > 0.05 && drop > 0) ? drop / r.extra_km : null;
    }
    return { routes };
  }
  function polyline(edges, maxPts, P) {
    P = P || D.pack; const pts = [];
    edges.forEach((i, k) => { for (let j = P.geoOff[i] + (k === 0 ? 0 : 1); j < P.geoOff[i + 1]; j++) pts.push([P.geoPts[2 * j], P.geoPts[2 * j + 1]]); });
    let keep = pts;
    if (pts.length > maxPts) { const s = new Set(); for (let i = 0; i < maxPts; i++) s.add(roundHalfEven(i * (pts.length - 1) / (maxPts - 1))); keep = [...s].sort((a, b) => a - b).map(i => pts[i]); }
    return keep.map(([a, b]) => [pyRound(a, 5), pyRound(b, 5)]);
  }
  function junctions(top, n = 3) {
    const P = D.pack, out = [], seen = new Set();
    for (const [node, nm] of top) { const name = nm || '無名路口'; if (seen.has(name) && name !== '無名路口') continue; seen.add(name); out.push({ name, lat: pyRound(P.lat[node], 5), lng: pyRound(P.lon[node], 5) }); }
    return out.slice(0, n);
  }
  function routeJson(lat1, lng1, lat2, lng2, slot, wk, rain, speed, maxPts) {
    const P = D.pack, [o, od] = snap(lat1, lng1), [d, dd] = snap(lat2, lng2);
    if (o === d) throw new Error('起點和終點太近（對到同一個路口），請選遠一點的地點。');
    const out = plan(o, d, slot, wk, rain, speed); if (out.error) throw new Error(out.error);
    const R = out.routes, names = LAMS.map(x => x[0]), same = {};
    names.forEach((nm, i) => { same[nm] = null; for (let j = 0; j < i; j++) if (R[names[j]].edges.length === R[nm].edges.length && R[names[j]].edges.every((e, k) => e === R[nm].edges[k])) { same[nm] = names[j]; break; } });
    const res = names.map(nm => { const r = R[nm]; return { name: nm, same_as: same[nm], distance_km: pyRound(r.dist_km, 2), minutes: pyRound(r.minutes, 1), extra_km: pyRound(r.extra_km, 2), extra_min: pyRound(r.extra_min, 1),
      risk_index: pyRound(100.0 + r.risk_change_pct, 1), risk_change_pct: pyRound(r.risk_change_pct, 1), cp: r.cp !== null ? pyRound(r.cp, 1) : null, top_junctions: junctions(r.top_nodes), path: polyline(r.edges, maxPts) }; });
    const lines = [];
    for (const nm of names.slice(1)) {
      const r = R[nm];
      if (same[nm] === names[0]) lines.push(`「${nm}」和「${names[0]}」是同一條路線：這一趟不用繞路。`);
      else if (same[nm]) lines.push(`「${nm}」和「${same[nm]}」是同一條路線。`);
      else lines.push(`「${nm}」：多走 ${fmtG(pyRound(r.extra_km, 2))} 公里、多花 ${fmtG(pyRound(r.extra_min, 1))} 分鐘，風險指數${r.risk_change_pct <= 0 ? '降' : '升'} ${fixed0(r.risk_change_pct)}%。`);
    }
    return { error: null, origin: { lat: pyRound(P.lat[o], 5), lng: pyRound(P.lon[o], 5), snap_m: roundHalfEven(od) }, destination: { lat: pyRound(P.lat[d], 5), lng: pyRound(P.lon[d], 5), snap_m: roundHalfEven(dd) },
      condition: { slot, weekend: wk, rain, speed_kmh: speed }, routes: res, summary: lines,
      notes: ['風險指數是和「最快」路線比的相對值（最快 = 100），不是事故發生的機率。', '雨天、深夜的風險值偏低，是因為騎車的人少，不代表比較安全。', '降幅是模型自己的風險指數，不是事故真的少了這麼多。'], meta: metaObj() };
  }
  function routeCall(q) {
    const xy = id => { const p = D.byId[id]; if (!p) throw new Error(`地點 id 無效：${id}（請見 /places）`); return [p.lat, p.lng]; };
    let a, b;
    if (q.from_id) a = xy(q.from_id); else if (q.from_lat != null) a = [+q.from_lat, +q.from_lng];
    if (q.to_id) b = xy(q.to_id); else if (q.to_lat != null) b = [+q.to_lat, +q.to_lng];
    if (!a || !b) throw new Error('請提供起點與終點：from_id／to_id，或 from_lat、from_lng、to_lat、to_lng');
    for (const [la, lo] of [a, b]) if (!(BBOX[0] <= la && la <= BBOX[1] && BBOX[2] <= lo && lo <= BBOX[3])) throw new Error('座標超出台北市範圍');
    const out = routeJson(a[0], a[1], b[0], b[1], slotOf(parseHHMM(q.time || '18:30')), +(q.weekend || 0), +(q.rain || 0), +(q.speed_kmh || 25), +(q.max_points || 400));
    return out;
  }

  // ---------- 順路餐飲（dining.py） ----------
  function alongLeg(a, b, kind, corridor, limit) {
    const lat0 = (a.lat + b.lat) / 2, kx = 111320 * Math.cos(rad(lat0)), ky = 110540;
    const ax = a.lng * kx, ay = a.lat * ky, bx = b.lng * kx, by = b.lat * ky, vx = bx - ax, vy = by - ay, L2 = vx * vx + vy * vy || 1.0;
    const rows = [];
    for (const p of D.poi) {
      if ((kind === 'tea') !== p.tea) continue;
      const px = p.lng * kx, py = p.lat * ky; let t = ((px - ax) * vx + (py - ay) * vy) / L2; t = Math.min(1, Math.max(0, t));
      const d = Math.hypot(px - (ax + t * vx), py - (ay + t * vy)); if (d <= corridor) rows.push({ p, d, t });
    }
    let m = rows.filter(r => r.t >= 0.1 && r.t <= 0.9); if (m.length < 3) m = rows;
    const sel = m.slice().sort((x, y) => x.d - y.d).slice(0, limit).sort((x, y) => x.t - y.t);
    return [sel.map(r => ({ name: r.p.name, off_route_m: roundHalfEven(r.d), along_pct: roundHalfEven(r.t * 100), lat: r.p.lat, lng: r.p.lng })), m.length];
  }
  function diningCall(q) {
    const ids = String(q.stops || '').split(',').filter(Boolean), kind = q.kind || 'meal', corridor = +(q.corridor_m || 150), limit = +(q.limit || 6);
    if (ids.length < 2 || ids.some(i => !D.byId[i])) throw new Error('stops 至少兩個、且必須是 /places 裡的 id');
    const legs = [];
    for (let i = 0; i < ids.length - 1; i++) {
      const A = D.byId[ids[i]], B = D.byId[ids[i + 1]], [items, n] = alongLeg(A, B, kind, corridor, limit);
      legs.push({ from_id: ids[i], to_id: ids[i + 1], from: A.name, to: B.name, km: pyRound(haversine(A, B) * DETOUR, 1), matched: n, items });
    }
    return { kind, corridor_m: corridor, legs, notes: ['「順路」＝離兩點連線不遠（路線目前是直線估算，不是真實導航路線）。', '資料來自 OpenStreetMap，沒有評價、營業時間、價格；排序只依離路線的距離，不代表好吃或推薦。', '下午茶是用店名關鍵字（咖啡、茶、甜點等）推測，可能不準。'], meta: metaObj() };
  }

  // ---------- 停車（parking.py；瀏覽器直接連臺北市開放資料） ----------
  const PK = 'https://tcgbusfs.blob.core.windows.net/blobtcmsv/', pkCache = {};
  function twd97(x, y) {
    x = +x; y = +y; if (x > 100 && x < 130 && y > 15 && y < 35) return [y, x];
    const a = 6378137.0, f = 1 / 298.257222101, e2 = 2 * f - f * f, ep2 = e2 / (1 - e2), k0 = 0.9999, lon0 = rad(121.0), fe = 250000.0;
    const m = y / k0, mu = m / (a * (1 - e2 / 4 - 3 * e2 ** 2 / 64 - 5 * e2 ** 3 / 256)), e1 = (1 - Math.sqrt(1 - e2)) / (1 + Math.sqrt(1 - e2));
    const phi1 = mu + (3 * e1 / 2 - 27 * e1 ** 3 / 32) * Math.sin(2 * mu) + (21 * e1 ** 2 / 16 - 55 * e1 ** 4 / 32) * Math.sin(4 * mu) + (151 * e1 ** 3 / 96) * Math.sin(6 * mu) + (1097 * e1 ** 4 / 512) * Math.sin(8 * mu);
    const s = Math.sin(phi1), c = Math.cos(phi1), t = Math.tan(phi1), c1 = ep2 * c * c, t1 = t * t, n1 = a / Math.sqrt(1 - e2 * s * s), r1 = a * (1 - e2) / (1 - e2 * s * s) ** 1.5, d = (x - fe) / (n1 * k0);
    const lat = phi1 - (n1 * t / r1) * (d ** 2 / 2 - (5 + 3 * t1 + 10 * c1 - 4 * c1 ** 2 - 9 * ep2) * d ** 4 / 24 + (61 + 90 * t1 + 298 * c1 + 45 * t1 ** 2 - 252 * ep2 - 3 * c1 ** 2) * d ** 6 / 720);
    const lon = lon0 + (d - (1 + 2 * t1 + c1) * d ** 3 / 6 + (5 - 2 * c1 + 28 * t1 - 3 * c1 ** 2 + 8 * ep2 + 24 * t1 ** 2) * d ** 5 / 120) / c;
    return [lat * 180 / Math.PI, lon * 180 / Math.PI];
  }
  function parkList(p) { if (Array.isArray(p)) return p; for (const path of [['data', 'park'], ['park'], ['data']]) { let cur = p; for (const k of path) cur = cur && typeof cur === 'object' && !Array.isArray(cur) ? cur[k] : null; if (Array.isArray(cur)) return cur; } throw new Error('找不到停車場清單'); }
  const lowerKeys = rows => rows.map(r => { const o = {}; for (const k of Object.keys(r)) o[k.toLowerCase()] = r[k]; return o; });
  async function getJson(name, ttl) {
    const hit = pkCache[name]; if (hit && Date.now() - hit.t < ttl) return hit.v;
    const ctl = new AbortController(), tm = setTimeout(() => ctl.abort(), 8000);
    try { const r = await fetch(PK + name, { signal: ctl.signal }); if (!r.ok) throw new Error('HTTP ' + r.status); const v = JSON.parse((await r.text()).replace(/^﻿/, '')); pkCache[name] = { t: Date.now(), v }; return v; }
    catch (e) { if (hit) return hit.v; throw e; } finally { clearTimeout(tm); }
  }
  async function parkingCall(q) {
    const lat = +q.lat, lng = +q.lng, radius = +(q.radius_m || 500), limit = +(q.limit || 5), motoOnly = q.motorcycle_only !== 'false';
    let st, dy = null;
    try { st = lowerKeys(parkList(await getJson('TCMSV_alldesc.json', 6 * 3600e3))); }
    catch (e) { throw new Error('連不上臺北市停車資料來源（可能是網路或瀏覽器限制），請稍後再試。'); }
    try { dy = lowerKeys(parkList(await getJson('TCMSV_allavailable.json', 30e3))); } catch (e) { dy = null; }
    const avail = {}; (dy || []).forEach(r => { const v = parseFloat(r.availablemotor); avail[String(r.id)] = isNaN(v) ? null : v; });
    const items = [];
    for (const r of st) {
      const x = parseFloat(r.tw97x), y = parseFloat(r.tw97y); if (isNaN(x) || isNaN(y)) continue;
      const total = parseFloat(r.totalmotor) || 0; if (motoOnly && total <= 0) continue;
      const [la, lo] = twd97(x, y), d = Math.hypot((lo - lng) * 111320 * Math.cos(rad(lat)), (la - lat) * 110540); if (d > radius) continue;
      let a = avail[String(r.id)]; a = (a == null || a < 0) ? null : Math.trunc(a);
      const txt = String(r.payex || ''), parts = txt.replace(/。/g, ';').replace(/\n/g, ';').split(';').map(s => s.trim()).filter(Boolean), moto = parts.filter(s => s.includes('機車'));
      items.push({ id: String(r.id), name: r.name, area: r.area, address: r.address, lat: pyRound(la, 6), lng: pyRound(lo, 6), distance_m: roundHalfEven(d), walk_min: Math.max(1, roundHalfEven(d / 80)),
        total_motor: Math.trunc(total), available_motor: a, availability: a === null ? '未提供即時資料' : (a === 0 ? '已滿' : '有空位'), fee_note: moto.length ? moto.slice(0, 2).join('；') : (txt.slice(0, 60) + (txt.length > 60 ? '…' : '')) });
    }
    const rank = { '有空位': 0, '未提供即時資料': 1, '已滿': 2 }; items.sort((p, q2) => (rank[p.availability] - rank[q2.availability]) || (p.distance_m - q2.distance_m));
    return { query: { lat, lng, radius_m: radius, motorcycle_only: motoOnly }, items: items.slice(0, limit), total_found: items.length, source: 'live', updated: null, realtime: !!dy,
      ranking: '有空位的優先，其次是沒有即時資料的，已滿的排最後；同一類再依距離由近到遠。',
      notes: ['資料來自臺北市停車場資訊（北市好停車的開放資料）；只收錄登記在停管處的停車場，不含路邊停車格。', '「機車總格位」為 0 的停車場預設不列；是否真的能停機車、實際費率請以現場公告為準。'], meta: metaObj() };
  }


  // ---------- 腳踏車（組員的 bike_route_system notebook；資料由 build_bike_pack.py 產生，第一次用到才下載） ----------
  const BIKE_KMH = 12.0, WALK_M_MIN = 80, ALPHA = 1.0, BETA = 0.3, ALPHA_SAFE = 3.0;
  const BIKE_ROUTES = [['最短距離', 'len'], ['車道優先', 'bike'], ['最低風險', 'safe']];
  let bikeLoading = null;
  async function loadBike() {
    if (D.bike) return D.bike;
    if (!bikeLoading) bikeLoading = (async () => {
      const ld = D.loader, man = await ld('bike_meta.json', 'json'), yb = await ld('youbike.json', 'json'), bin = async (n, T) => new T(await ld('bike_' + n + '.bin', 'buf'));
      const P = { man, yb: yb.map(r => ({ name: r[0], lat: r[1], lng: r[2], cap: r[3] })) };
      [P.lat, P.lon, P.eu, P.ev, P.len, P.flags, P.risk, P.geoOff, P.geoPts, P.snapOk] = await Promise.all([bin('node_lat', Float64Array), bin('node_lon', Float64Array), bin('eu', Int32Array), bin('ev', Int32Array), bin('len', Float32Array), bin('flags', Uint8Array), bin('risk', Uint16Array), bin('geo_off', Int32Array), bin('geo_pts', Float32Array), bin('snap_ok', Uint8Array)]);
      buildCSR(P, man.n_nodes, man.n_edges);
      P.cell = {}; man.cells.forEach((c, i) => { P.cell[man.slots[c[0]] + '|' + c[1] + '|' + c[2]] = i; });
      P.cache = {}; return (D.bike = P);
    })();
    return bikeLoading;
  }
  function bikeTable(P, cell) {
    if (P.cache[cell]) return P.cache[cell];
    const nE = P.man.n_edges, [low, mid, q99] = P.man.q[cell], len = new Float64Array(nE), bike = new Float64Array(nE), safe = new Float64Array(nE), known = new Uint8Array(nE), risk = new Float64Array(nE);
    for (let i = 0; i < nE; i++) {
      const raw = P.risk[cell * nE + i], isCyc = (P.flags[i] & 2) !== 0, friendly = P.flags[i] !== 0;
      known[i] = raw !== 65535 ? 1 : 0; risk[i] = known[i] ? raw / 65534 : (isCyc ? low : mid);
      const rn = Math.min(risk[i] / q99, 1.5); len[i] = P.len[i];
      bike[i] = len[i] * (1 + ALPHA * rn) * (friendly ? 1 - BETA : 1); safe[i] = len[i] * (1 + ALPHA_SAFE * rn);
    }
    return (P.cache[cell] = { len, bike, safe, known, risk });
  }
  function bikeSnap(P, lat, lon) {
    const c = Math.cos(rad(lat)); let bi = -1, bd = Infinity;
    for (let i = 0; i < P.lat.length; i++) { if (!P.snapOk[i]) continue; const d = (P.lat[i] - lat) ** 2 + ((P.lon[i] - lon) * c) ** 2; if (d < bd) { bd = d; bi = i; } }
    return bi;
  }
  function nearestStations(P, lat, lng, n) {
    const c = Math.cos(rad(lat));
    return P.yb.map(s => ({ s, d: Math.hypot((s.lat - lat) * 111000, (s.lng - lng) * 111000 * c) })).sort((a, b) => a.d - b.d).slice(0, n);
  }
  async function bikeRouteCall(q) {
    const P = await loadBike(), xy = id => { const p = D.byId[id]; if (!p) throw new Error(`地點 id 無效：${id}`); return [p.lat, p.lng]; };
    const a = q.from_id ? xy(q.from_id) : [+q.from_lat, +q.from_lng], b = q.to_id ? xy(q.to_id) : [+q.to_lat, +q.to_lng];
    for (const [la, lo] of [a, b]) if (!(BBOX[0] <= la && la <= BBOX[1] && BBOX[2] <= lo && lo <= BBOX[3])) throw new Error('座標超出台北市範圍');
    const slot = slotOf(parseHHMM(q.time || '12:00')), wk = +(q.weekend || 0), rain = +(q.rain || 0), ck = `${slot}|${wk}|${rain}`;
    if (!(ck in P.cell)) throw new Error(`不支援的情境：${ck}`);
    const sFrom = nearestStations(P, a[0], a[1], 1)[0], sTo = nearestStations(P, b[0], b[1], 1)[0];
    const n1 = bikeSnap(P, sFrom.s.lat, sFrom.s.lng), n2 = bikeSnap(P, sTo.s.lat, sTo.s.lng);
    if (n1 === n2) throw new Error('起點和終點附近是同一個 YouBike 站，用走的就可以了。');
    const T = bikeTable(P, P.cell[ck]), maxPts = +(q.max_points || 200), out = [];
    for (const [name, key] of BIKE_ROUTES) {
      const w = new Float64Array(P.man.n_edges); for (let p = 0; p < w.length; p++) w[p] = T[key][P.order[p]];
      const res = dijkstra(P, n1, n2, w); if (!res) throw new Error('找不到可以騎的路線，請換一個地點。');
      const edges = res[1]; let L = 0, Lf = 0, Lk = 0, Rk = 0;
      for (const e of edges) { const l = T.len[e]; L += l; if (P.flags[e]) Lf += l; if (T.known[e]) { Lk += l; Rk += T.risk[e] * l; } }
      const avg = Lk ? Rk / Lk : null, cov = L ? Lk / L * 100 : 0;
      out.push({ name, edges, distance_km: pyRound(L / 1000, 2), minutes: pyRound(L / 1000 / BIKE_KMH * 60, 1), lane_pct: pyRound(L ? Lf / L * 100 : 0, 1),
        risk_avg: avg === null ? null : pyRound(avg, 3), coverage_pct: pyRound(cov, 1), risk_vs_shortest_pct: null, same_as: null, path: polyline(edges, maxPts, P) });
    }
    out.forEach((r, i) => { for (let k = 0; k < i; k++) if (out[k].edges.length === r.edges.length && out[k].edges.every((e, m) => e === r.edges[m])) { r.same_as = out[k].name; break; } });
    const b0 = out[0]; out.forEach(r => { r.risk_vs_shortest_pct = (r !== b0 && b0.risk_avg && r.risk_avg !== null && r.coverage_pct >= 50 && b0.coverage_pct >= 50) ? pyRound((r.risk_avg / b0.risk_avg - 1) * 100, 1) : null; delete r.edges; });
    const st = (s, from) => ({ name: s.s.name, lat: s.s.lat, lng: s.s.lng, capacity: s.s.cap, walk_m: roundHalfEven(s.d * 1.3), walk_min: Math.max(1, roundHalfEven(s.d * 1.3 / WALK_M_MIN)) });
    const lines = [];
    out.slice(1).forEach(r => { if (r.same_as) lines.push(`「${r.name}」和「${r.same_as}」是同一條路線。`); else { const base = out[0]; lines.push(`「${r.name}」：比最短距離多 ${fmtG(pyRound(r.distance_km - base.distance_km, 2))} 公里，車道比例 ${r.lane_pct}%。`); } });
    return { error: null, origin: { lat: a[0], lng: a[1] }, destination: { lat: b[0], lng: b[1] }, borrow: st(sFrom), giveback: st(sTo), routes: out, summary: lines,
      condition: { slot, weekend: wk, rain, speed_kmh: BIKE_KMH }, low_confidence: out.some(r => r.coverage_pct < 50),
      notes: ['路線沿著 OpenStreetMap 的真實道路和官方自行車道計算，騎乘時間以時速 12 公里估算（不含找車、還車、等紅燈）。',
        '風險分數是「機車」事故資料算出的 0～1 百分位（越高越危險），不是腳踏車事故的機率；只計算有資料的路段，「風險資料涵蓋率」太低時參考價值有限。',
        'YouBike 站點是固定名單，不代表現在有車可借或有位可還，出發前請用 YouBike 官方 App 確認。'], meta: metaObj() };
  }
  async function youbikeCall(q) {
    const P = await loadBike(), lat = +q.lat, lng = +q.lng;
    return { items: nearestStations(P, lat, lng, +(q.limit || 3)).map(x => ({ name: x.s.name, lat: x.s.lat, lng: x.s.lng, capacity: x.s.cap, distance_m: roundHalfEven(x.d), walk_min: Math.max(1, roundHalfEven(x.d / WALK_M_MIN)) })),
      notes: ['站點是固定名單（總車位數），不是即時車輛數；出發前請用 YouBike 官方 App 確認有車可借／有位可還。'] };
  }


  // ---------- 想吃什麼：把午餐／晚餐排進行程（只比對店名；OpenStreetMap 沒有菜系資料） ----------
  const FOOD = { '牛肉麵': '牛肉麵', '滷肉飯': '滷肉飯|魯肉飯', '雞肉飯': '雞肉飯', '便當': '便當|餐盒', '小籠包': '小籠|湯包|包子', '拉麵': '拉麵|ラーメン|麵屋', '火鍋': '火鍋|鍋物|涮|麻辣鍋',
    '燒肉': '燒肉|燒烤|烤肉|串燒', '熱炒': '熱炒|快炒|海產', '日式料理': '壽司|丼|日式|居酒屋|定食|燒鳥', '義大利麵': '義大利|pasta|披薩|pizza|義式', '餃子': '餃|鍋貼', '素食': '素食|蔬食',
    '小吃': '小吃|滷味|鹽酥雞|蚵仔煎|臭豆腐|肉圓|切仔麵|米粉', '牛排': '牛排|steak', '早午餐': '早午餐|brunch|蛋餅', '咖啡': '咖啡|coffee|cafe|café', '甜點': '甜點|蛋糕|烘焙|dessert|冰|豆花|鬆餅' };
  const WIN = { lunch: [11 * 60 + 30, 13 * 60 + 30], dinner: [17 * 60 + 30, 20 * 60 + 30] }, MEAL_MIN = 60, MEAL_LABEL = { lunch: '午餐', dinner: '晚餐' };
  function foodRegex(text) {
    const t = String(text || '').trim(); if (!t) return null; if (FOOD[t]) return new RegExp(FOOD[t], 'i');
    const parts = t.split(/[、,，\s/]+/).filter(Boolean).map(s => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')); return parts.length ? new RegExp(parts.join('|'), 'i') : null;
  }
  const toMin = s => { const [h, m] = String(s).split(':').map(Number); return h * 60 + m; };
  function nearLine(a, b, re, corridor) {
    const lat0 = (a.lat + b.lat) / 2, kx = 111320 * Math.cos(rad(lat0)), ky = 110540, ax = a.lng * kx, ay = a.lat * ky, vx = b.lng * kx - ax, vy = b.lat * ky - ay, L2 = vx * vx + vy * vy || 1.0, out = [];
    for (const p of D.poi) {
      if (!re.test(p.name)) continue;
      const px = p.lng * kx, py = p.lat * ky; let t = ((px - ax) * vx + (py - ay) * vy) / L2; t = Math.min(1, Math.max(0, t));
      const d = Math.hypot(px - (ax + t * vx), py - (ay + t * vy)); if (d <= corridor) out.push({ p, d, t });
    }
    return out;
  }
  function mealsCall(req) {
    const stops = req.stops, legs = req.legs, n = legs.length, a0 = legs.map(l => toMin(l.departs)), len = legs.map(l => +l.minutes), shift = new Array(n).fill(0), delay = new Array(n).fill(0);
    const meals = [], skipped = [], corridor = +(req.corridor_m || 400);
    for (const m of (req.meals || [])) {
      const re = foodRegex(m.text); if (!re || !WIN[m.type]) continue;
      const [w0, w1] = WIN[m.type], center = (w0 + w1) / 2, label = MEAL_LABEL[m.type], A = i => a0[i] + shift[i] + (i ? 0 : 0);
      let best = null, anyOverlap = false;
      for (let i = 0; i < n; i++) {
        const s = A(i), e = s + len[i]; if (e < w0 || s > w1) continue; anyOverlap = true;
        const cands = nearLine(D.byId[stops[i]], D.byId[stops[i + 1]], re, corridor).map(c => ({ ...c, start: s + c.t * len[i] })).filter(c => c.start >= w0 && c.start <= w1 - 30);
        if (cands.length) { const rank = Math.min(...cands.map(c => c.d + 2 * Math.abs(c.start - center))); if (!best || rank < best.rank) best = { leg: i, rank, cands }; }
      }
      if (best) {
        const i = best.leg, s = A(i), items = best.cands.slice().sort((x, y) => (x.d + 2 * Math.abs(x.start - center)) - (y.d + 2 * Math.abs(y.start - center))).slice(0, 4)
          .map(c => ({ name: c.p.name, lat: c.p.lat, lng: c.p.lng, off_route_m: roundHalfEven(c.d), along_pct: roundHalfEven(c.t * 100), start: hhmm(s + c.t * len[i]), start_min: Math.round(s + c.t * len[i]) }));
        meals.push({ type: m.type, label, text: m.text, kind: 'on_leg', leg_index: i, delay_min: MEAL_MIN, items });
        delay[i] += MEAL_MIN; for (let k = i + 1; k < n; k++) shift[k] += MEAL_MIN; continue;
      }
      // 沿路沒有符合的店：看行程停留的景點附近（吃飯算在停留時間內，不順延）
      let fb = null;
      for (let j = 1; j <= n - 1; j++) {
        const arr = A(j - 1) + len[j - 1] + delay[j - 1], dep = A(j); if (dep < w0 || arr > w1) continue;
        const P0 = D.byId[stops[j]], res = nearLine(P0, P0, re, 400).map(c => ({ ...c, start: Math.max(arr, w0) })).sort((x, y) => x.d - y.d);
        if (res.length && (!fb || res[0].d < fb.cands[0].d)) fb = { j, cands: res };
      }
      if (fb) meals.push({ type: m.type, label, text: m.text, kind: 'at_stop', stop_index: fb.j, delay_min: 0,
        items: fb.cands.slice(0, 4).map(c => ({ name: c.p.name, lat: c.p.lat, lng: c.p.lng, off_route_m: roundHalfEven(c.d), start: hhmm(c.start), start_min: Math.round(c.start) })) });
      else skipped.push({ type: m.type, label, text: m.text, reason: anyOverlap ? `沿路和景點附近找不到店名含「${m.text}」的店（只比對店名，可能是 OpenStreetMap 沒收錄）。` : `你的行程沒有經過${label}時間（${hhmm(w0)}～${hhmm(w1)}），所以沒有安排。` });
    }
    return { meals, skipped, delay_by_leg: delay, total_delay_min: delay.reduce((x, y) => x + y, 0),
      notes: ['只比對店名（例如店名有「牛肉麵」），OpenStreetMap 沒有菜系資料，沒有評價、營業時間和價格，出發前請用地圖查營業時間。', `吃飯時間預設 ${MEAL_MIN} 分鐘；後面的時間已順延，但風險仍用原本的出發時間估算。`] };
  }

  // ---------- 對外介面 ----------
  async function call(path, opts) {
    await D.ready;
    const [p, qs] = path.split('?'), q = Object.fromEntries(new URLSearchParams(qs || ''));
    if (p === '/places') return D.places;
    if (p === '/plans') return plansCall(JSON.parse((opts && opts.body) || '{}'));
    if (p === '/route') return routeCall(q);
    if (p === '/dining') return diningCall(q);
    if (p === '/bikeroute') return bikeRouteCall(q);
    if (p === '/youbike') return youbikeCall(q);
    if (p === '/meals') return mealsCall(JSON.parse((opts && opts.body) || '{}'));
    if (p === '/parking') return parkingCall(q);
    if (p === '/health') return { ok: true, api_version: 'static-1.0' };
    throw new Error('這個版本沒有這項功能：' + p);
  }
  function init(loader) { D.loader = loader; D.ready = load(loader); return D.ready; }
  root.Engine = { init, call, _D: D, FOOD };
  if (typeof module !== 'undefined') module.exports = root.Engine;
})(typeof window !== 'undefined' ? window : globalThis);
