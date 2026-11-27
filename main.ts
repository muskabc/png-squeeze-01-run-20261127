// Lossless PNG squeezer for 1280x720 screenshots.
// Reads each stored RGBA PNG under the input dir, rewrites the identical pixels
// in the smallest valid PNG form it can find: colour-type reduction
// (palette / grey / RGB where exact), several palette orderings, per-row
// filter search (fixed, heuristic and brute-force trial deflates), and a
// small search over zlib settings. Deterministic: fixed work per image,
// no clock, no randomness, sorted instance order.
import { chmodSync, copyFileSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------- PNG container ----------
const SIG = [137, 80, 78, 71, 13, 10, 26, 10];
const CRC_T = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
  CRC_T[n] = c;
}
function crc32(buf: Uint8Array, start: number, end: number): number {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_T[(c ^ buf[i]) & 255] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function buildPng(chunks: Array<[string, Uint8Array]>): Uint8Array {
  let total = 8;
  for (const [, d] of chunks) total += 12 + d.length;
  const out = new Uint8Array(total);
  const dv = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = 8;
  for (const [type, data] of chunks) {
    dv.setUint32(at, data.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
    out.set(data, at + 8);
    dv.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdr(w: number, h: number, ct: number): Uint8Array {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, w);
  v.setUint32(4, h);
  d[8] = 8;
  d[9] = ct;
  return d;
}
function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// ---------- decode to RGBA ----------
const CH: Record<number, number> = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
function decodeToRgba(bytes: Uint8Array): { w: number; h: number; rgba: Uint8Array } {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let w = 0;
  let h = 0;
  let ct = 6;
  let palette: Uint8Array | null = null;
  let trns: Uint8Array | null = null;
  const idat: Uint8Array[] = [];
  while (at + 12 <= bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      w = dv.getUint32(0);
      h = dv.getUint32(4);
      ct = data[9];
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
  }
  const bpp = CH[ct];
  const stride = w * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const samples = new Uint8Array(h * stride);
  for (let y = 0; y < h; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) {
      samples.set(raw.subarray(src, src + stride), o);
    } else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) {
        const left = i >= bpp ? samples[o + i - bpp] : 0;
        const up = y > 0 ? samples[p + i] : 0;
        samples[o + i] = raw[src + i] + ((left + up) >> 1);
      }
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = w * h;
  const rgba = new Uint8Array(n * 4);
  if (ct === 6) {
    rgba.set(samples);
  } else if (ct === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (ct === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = g;
      rgba[d + 1] = g;
      rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (ct === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s];
      rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = (palette as Uint8Array).length / 3;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = (palette as Uint8Array)[e * 3];
      rgba[d + 1] = (palette as Uint8Array)[e * 3 + 1];
      rgba[d + 2] = (palette as Uint8Array)[e * 3 + 2];
      rgba[d + 3] = trns !== null && e < trns.length ? trns[e] : 255;
      void entries;
    }
  }
  return { w, h, rgba };
}

// ---------- analysis ----------
type Colour = { key: number; r: number; g: number; b: number; a: number; count: number; first: number };
function analyse(rgba: Uint8Array): { opaque: boolean; grey: boolean; colours: Colour[] | null } {
  let opaque = true;
  let grey = true;
  const map = new Map<number, Colour>();
  let many = false;
  const n = rgba.length / 4;
  for (let i = 0; i < n; i++) {
    const d = i * 4;
    const r = rgba[d];
    const g = rgba[d + 1];
    const b = rgba[d + 2];
    const a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      const key = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
      const hit = map.get(key);
      if (hit) hit.count++;
      else if (map.size >= 256) many = true;
      else map.set(key, { key, r, g, b, a, count: 1, first: i });
    }
  }
  return { opaque, grey, colours: many ? null : [...map.values()] };
}
function transparentKeyOf(rgba: Uint8Array, grey: boolean): number | null {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}
function samplesFor(rgba: Uint8Array, ct: number): Uint8Array {
  if (ct === 6) return rgba;
  const n = rgba.length / 4;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0; i < n; i++) {
    const d = i * 4;
    const s = i * ch;
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// ---------- palette orderings ----------
function orderPalette(colours: Colour[], kind: string): Colour[] {
  const list = [...colours];
  if (kind === 'count') list.sort((x, y) => y.count - x.count || x.key - y.key);
  else if (kind === 'luminance') {
    const lum = (c: Colour) => 299 * c.r + 587 * c.g + 114 * c.b;
    list.sort((x, y) => lum(x) - lum(y) || x.key - y.key);
  } else if (kind === 'first') list.sort((x, y) => x.first - y.first);
  else if (kind === 'value') list.sort((x, y) => x.key - y.key);
  else if (kind === 'nn') {
    // Greedy nearest-neighbour walk in RGBA space from the commonest colour:
    // neighbouring indices then hold similar colours, so Sub deltas stay tiny.
    const rest = new Set(list);
    let start = list[0];
    for (const c of list) if (c.count > start.count) start = c;
    const seq: Colour[] = [start];
    rest.delete(start);
    let cur = start;
    while (rest.size > 0) {
      let best: Colour | null = null;
      let bestD = Infinity;
      for (const c of rest) {
        const dr = c.r - cur.r;
        const dg = c.g - cur.g;
        const db = c.b - cur.b;
        const da = c.a - cur.a;
        const dist = dr * dr + dg * dg + db * db + 2 * da * da;
        if (dist < bestD || (dist === bestD && best !== null && c.key < best.key)) {
          bestD = dist;
          best = c;
        }
      }
      seq.push(best as Colour);
      rest.delete(best as Colour);
      cur = best as Colour;
    }
    return seq;
  }
  return list;
}
type Form = { ct: number; bpp: number; samples: Uint8Array; plte: Uint8Array | null; trns: Uint8Array | null; label: string };
function paletteForm(rgba: Uint8Array, colours: Colour[], kind: string): Form {
  const entries = orderPalette(colours, kind);
  const index = new Map<number, number>();
  entries.forEach((c, i) => index.set(c.key, i));
  const plte = new Uint8Array(entries.length * 3);
  let lastT = -1;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) lastT = i;
  });
  const trns = lastT < 0 ? null : Uint8Array.from(entries.slice(0, lastT + 1), (c) => c.a);
  const n = rgba.length / 4;
  const idx = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    const d = i * 4;
    const key = ((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0;
    idx[i] = index.get(key) as number;
  }
  return { ct: 3, bpp: 1, samples: idx, plte, trns, label: 'pal-' + kind };
}
function formsFor(rgba: Uint8Array): Form[] {
  const { opaque, grey, colours } = analyse(rgba);
  const forms: Form[] = [];
  if (colours !== null) {
    for (const kind of ['count', 'luminance', 'nn']) forms.push(paletteForm(rgba, colours, kind));
  }
  const key = opaque ? null : transparentKeyOf(rgba, grey);
  if (grey) {
    if (opaque || key !== null) {
      const trns = key === null ? null : Uint8Array.of(0, key);
      forms.push({ ct: 0, bpp: 1, samples: samplesFor(rgba, 0), plte: null, trns, label: 'grey' });
    } else {
      forms.push({ ct: 4, bpp: 2, samples: samplesFor(rgba, 4), plte: null, trns: null, label: 'grey-alpha' });
    }
  }
  if (opaque || key !== null) {
    const trns = key === null ? null : Uint8Array.of(0, (key >>> 16) & 255, 0, (key >>> 8) & 255, 0, key & 255);
    // The RGB+tRNS form only holds the image when it is not grey-keyed above;
    // for grey images the grey form already covers it with fewer bytes.
    if (!grey) forms.push({ ct: 2, bpp: 3, samples: samplesFor(rgba, 2), plte: null, trns, label: 'rgb' });
    else if (colours === null) forms.push({ ct: 2, bpp: 3, samples: samplesFor(rgba, 2), plte: null, trns: null, label: 'rgb-grey' });
  } else if (!grey) {
    forms.push({ ct: 6, bpp: 4, samples: rgba, plte: null, trns: null, label: 'rgba' });
  }
  return forms;
}

// ---------- filtering ----------
function filterInto(type: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array): void {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      const left = i >= bpp ? cur[i - bpp] : 0;
      const up = prev === null ? 0 : prev[i];
      out[i] = cur[i] - ((left + up) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}
function signedCost(row: Uint8Array): number {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}
const HIST = new Uint32Array(256);
const LOG2 = new Float64Array(8192);
for (let i = 1; i < LOG2.length; i++) LOG2[i] = Math.log2(i);
function entropyCost(row: Uint8Array): number {
  HIST.fill(0);
  for (let i = 0; i < row.length; i++) HIST[row[i]]++;
  let cost = 0;
  const n = row.length;
  const logN = LOG2[n];
  for (let v = 0; v < 256; v++) {
    const c = HIST[v];
    if (c > 0) cost += c * (logN - LOG2[c]);
  }
  return cost;
}
type Choice = number | 'minsum' | 'entropy' | 'brute';
function filteredData(samples: Uint8Array, w: number, h: number, bpp: number, choice: Choice): Uint8Array {
  const stride = w * bpp;
  const raw = new Uint8Array(h * (stride + 1));
  const trials: Uint8Array[] = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    trials.push(row);
  }
  for (let y = 0; y < h; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterInto(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let bestType = 0;
    let bestCost = Infinity;
    const before = raw.subarray(Math.max(0, at - 32768), at);
    for (let t = 0; t < 5; t++) {
      filterInto(t, cur, prev, bpp, trials[t].subarray(1));
      let cost: number;
      if (choice === 'minsum') cost = signedCost(trials[t].subarray(1));
      else if (choice === 'entropy') cost = entropyCost(trials[t].subarray(1));
      else {
        const opts = before.length === 0
          ? { level: 4, memLevel: 9 }
          : { level: 4, memLevel: 9, dictionary: before };
        cost = deflateSync(trials[t], opts).length;
      }
      if (cost < bestCost) {
        bestCost = cost;
        bestType = t;
      }
    }
    raw.set(trials[bestType], at);
  }
  return raw;
}

// ---------- deflate search ----------
const SCREEN_OPTS = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };
const FIRST_OPTS = { level: 9, memLevel: 9, windowBits: 15, strategy: constants.Z_DEFAULT_STRATEGY };
function bestDeflate(raw: Uint8Array, first?: Uint8Array): Uint8Array {
  const tries = [
    { level: 9, memLevel: 9, windowBits: 15, strategy: constants.Z_FILTERED },
    { level: 9, memLevel: 8, windowBits: 14, strategy: constants.Z_DEFAULT_STRATEGY },
  ];
  let best: Uint8Array | null = first ?? null;
  for (const opts of tries) {
    const z = deflateSync(raw, opts);
    const u = new Uint8Array(z.buffer, z.byteOffset, z.length);
    if (best === null || u.length < best.length) best = u;
  }
  return best as Uint8Array;
}
function pngFor(w: number, h: number, form: Form, idat: Uint8Array): Uint8Array {
  const chunks: Array<[string, Uint8Array]> = [['IHDR', ihdr(w, h, form.ct)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return buildPng(chunks);
}
function overhead(form: Form): number {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

function squeeze(rgba: Uint8Array, w: number, h: number): Uint8Array {
  const forms = formsFor(rgba);
  type Cand = { form: Form; raw: Uint8Array; screen: number; choice: Choice };
  const cands: Cand[] = [];
  for (const form of forms) {
    const isPal = form.ct === 3;
    const choices: Choice[] = isPal ? [0, 1, 4, 'minsum', 'entropy'] : [0, 1, 2, 3, 4, 'minsum', 'entropy'];
    for (const choice of choices) {
      const raw = filteredData(form.samples, w, h, form.bpp, choice);
      const z = deflateSync(raw, SCREEN_OPTS);
      cands.push({ form, raw, screen: z.length + overhead(form), choice });
    }
  }
  cands.sort((a, b) => a.screen - b.screen);
  // Candidate raws for the final deflate: the three best screened plus
  // brute-force rows for the best form (and a second form when close).
  const finals: Array<{ form: Form; raw: Uint8Array }> = [];
  for (let i = 0; i < Math.min(3, cands.length); i++) finals.push({ form: cands[i].form, raw: cands[i].raw });
  const seenForms = new Set<Form>();
  let bruteDone = 0;
  for (const cand of cands) {
    if (seenForms.has(cand.form)) continue;
    if (bruteDone >= 2) break;
    if (bruteDone === 1 && cand.screen > cands[0].screen * 1.02) break;
    seenForms.add(cand.form);
    bruteDone++;
    finals.push({ form: cand.form, raw: filteredData(cand.form.samples, w, h, cand.form.bpp, 'brute') });
  }
  // Stage 1: one strong deflate setting ranks the finals; stage 2: the
  // full setting search runs only on the best two, which keeps the wall
  // budget while losing almost nothing (rankings rarely flip by setting).
  const staged = finals.map((f) => {
    const z = deflateSync(f.raw, FIRST_OPTS);
    const u = new Uint8Array(z.buffer, z.byteOffset, z.length);
    return { form: f.form, raw: f.raw, first: u, size: u.length + overhead(f.form) };
  });
  staged.sort((a, b) => a.size - b.size);
  let bestPng: Uint8Array | null = null;
  for (let i = 0; i < Math.min(2, staged.length); i++) {
    const png = pngFor(w, h, staged[i].form, bestDeflate(staged[i].raw, staged[i].first));
    if (bestPng === null || png.length < bestPng.length) bestPng = png;
  }
  return bestPng as Uint8Array;
}

// ---------- main ----------
const ids = readdirSync(IN_DIR).sort();
for (const id of ids) {
  const src = join(IN_DIR, id, 'image.png');
  const dstDir = join(OUT_DIR, id);
  mkdirSync(dstDir, { recursive: true });
  const dst = join(dstDir, 'image.png');
  try {
    const img = decodeToRgba(new Uint8Array(readFileSync(src)));
    writeFileSync(dst, squeeze(img.rgba, img.w, img.h));
  } catch {
    copyFileSync(src, dst);
  }
  try {
    chmodSync(dst, 0o644);
  } catch {
    // Permissions are best-effort; the bytes are what counts.
  }
}
