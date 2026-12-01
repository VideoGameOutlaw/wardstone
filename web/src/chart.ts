// The survey sheet: concrete states as pegs, the abstract state as an enclosing ward.
import { State, type Itv } from "./domains.ts";
import { INT_MAX, INT_MIN } from "./lang.ts";
import { el } from "./plan.ts";

type Pt = [number, number];
export type View = { x: Itv; y: Itv };

// Clips a polygon by a*x + b*y <= c.
export function clip(poly: Pt[], a: number, b: number, c: number): Pt[] {
  const out: Pt[] = [];
  for (let i = 0; i < poly.length; i++) {
    const p = poly[i]!, q = poly[(i + 1) % poly.length]!;
    const dp = a * p[0] + b * p[1] - c, dq = a * q[0] + b * q[1] - c;
    if (dp <= 1e-9) out.push(p);
    if ((dp < -1e-9 && dq > 1e-9) || (dp > 1e-9 && dq < -1e-9)) {
      const t = dp / (dp - dq);
      out.push([p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])]);
    }
  }
  return out;
}

// The projection of a closed octagon on two variables, cut to the view.
export function ward(s0: State, x: number, y: number, v: View): Pt[] {
  if (s0.bottom) return [];
  const s = s0.clone();
  s.close();
  let p: Pt[] = [[v.x.lo, v.y.lo], [v.x.hi, v.y.lo], [v.x.hi, v.y.hi], [v.x.lo, v.y.hi]];
  const rx = s.range(x), ry = s.range(y);
  p = clip(p, 1, 0, rx.hi);
  p = clip(p, -1, 0, -rx.lo);
  p = clip(p, 0, 1, ry.hi);
  p = clip(p, 0, -1, -ry.lo);
  if (x !== y && s.relational) for (const a of [1, -1]) for (const b of [1, -1]) {
    const c = s.pair(x, a, y, b);
    if (c !== Infinity) p = clip(p, a, b, c);
  }
  return p;
}

export function chooseView(states: State[], samples: number[][], x: number, y: number): View {
  const pick = (v: number): Itv => {
    let lo = Infinity, hi = -Infinity;
    for (const e of samples) { lo = Math.min(lo, e[v]!); hi = Math.max(hi, e[v]!); }
    for (const s of states) {
      if (s.bottom) continue;
      const r = s.range(v);
      if (r.lo > INT_MIN && Math.abs(r.lo) < 1e6) { lo = Math.min(lo, r.lo); hi = Math.max(hi, r.lo); }
      if (r.hi < INT_MAX && Math.abs(r.hi) < 1e6) { lo = Math.min(lo, r.hi); hi = Math.max(hi, r.hi); }
    }
    if (lo > hi) { lo = 0; hi = 1; }
    const pad = Math.max(1, (hi - lo) * 0.18);
    return { lo: lo - pad, hi: hi + pad };
  };
  return { x: pick(x), y: pick(y) };
}

function ticks(r: Itv): number[] {
  const span = r.hi - r.lo;
  const raw = span / 5;
  const mag = 10 ** Math.floor(Math.log10(raw));
  const step = Math.max(1, [1, 2, 5, 10].map((k) => k * mag).find((k) => k >= raw) ?? raw);
  const out: number[] = [];
  for (let t = Math.ceil(r.lo / step) * step; t <= r.hi; t += step) out.push(Math.round(t));
  return out;
}

export function drawChart(svg: SVGSVGElement, o: { before: State | null; now: State; samples: number[][]; x: number; y: number; names: string[]; view: View; phase: string }): void {
  const S = 344, L = 46, R = 14, T = 14, B = 40;
  svg.replaceChildren();
  svg.setAttribute("viewBox", `0 0 ${S} ${S}`);
  const px = (v: number): number => L + ((v - o.view.x.lo) / (o.view.x.hi - o.view.x.lo)) * (S - L - R);
  const py = (v: number): number => S - B - ((v - o.view.y.lo) / (o.view.y.hi - o.view.y.lo)) * (S - B - T);
  const defs = el("defs", {});
  const pat = el("pattern", { id: "hachure", width: 7, height: 7, patternUnits: "userSpaceOnUse", patternTransform: "rotate(38)" });
  pat.append(el("rect", { width: 7, height: 7, class: "ward-ground" }), el("line", { x1: 0, y1: 0, x2: 0, y2: 7, class: "ward-line" }));
  defs.append(pat);
  svg.append(defs, el("rect", { x: L, y: T, width: S - L - R, height: S - T - B, class: "sheet" }));
  for (const t of ticks(o.view.x)) {
    svg.append(el("line", { x1: px(t), y1: T, x2: px(t), y2: S - B, class: t === 0 ? "axis" : "grid" }));
    svg.append(el("text", { x: px(t), y: S - B + 16, class: "tick", "text-anchor": "middle" }, String(t).replace("-", "−")));
  }
  for (const t of ticks(o.view.y)) {
    svg.append(el("line", { x1: L, y1: py(t), x2: S - R, y2: py(t), class: t === 0 ? "axis" : "grid" }));
    svg.append(el("text", { x: L - 6, y: py(t) + 4, class: "tick", "text-anchor": "end" }, String(t).replace("-", "−")));
  }
  svg.append(el("text", { x: (L + S - R) / 2, y: S - 6, class: "axis-name", "text-anchor": "middle" }, o.names[o.x] ?? ""));
  svg.append(el("text", { x: 12, y: (T + S - B) / 2, class: "axis-name", "text-anchor": "middle" }, o.names[o.y] ?? ""));
  const shape = (p: Pt[], cls: string): void => {
    if (!p.length) return;
    // Degenerate wards (a point or a segment) still need to be visible.
    svg.append(el("path", { d: `M${p.map((q) => `${px(q[0]).toFixed(1)} ${py(q[1]).toFixed(1)}`).join("L")}z`, class: cls }));
    const xs = p.map((q) => q[0]), ys = p.map((q) => q[1]);
    if (Math.max(...xs) - Math.min(...xs) < 1e-9 && Math.max(...ys) - Math.min(...ys) < 1e-9) svg.append(el("rect", { x: px(xs[0]!) - 7, y: py(ys[0]!) - 7, width: 14, height: 14, class: cls }));
  };
  shape(ward(o.now, o.x, o.y, o.view), `ward ${o.phase}`);
  if (o.before) shape(ward(o.before, o.x, o.y, o.view), "ward-old");
  const seen = new Set<string>();
  for (const e of o.samples) {
    const k = `${e[o.x]},${e[o.y]}`;
    if (seen.has(k) || seen.size > 400) continue;
    seen.add(k);
    const x = e[o.x]!, y = e[o.y]!;
    if (x < o.view.x.lo || x > o.view.x.hi || y < o.view.y.lo || y > o.view.y.hi) continue;
    svg.append(el("circle", { cx: px(x), cy: py(y), r: 3, class: "peg" }));
  }
  if (o.now.bottom && !o.samples.length) svg.append(el("text", { x: (L + S - R) / 2, y: S / 2, class: "axis-name", "text-anchor": "middle" }, "not reached yet"));
}
