// Draws the control-flow graph as the ground plan of a castle: points are rooms,
// loop heads are gate towers, edges are passages.
import type { Cfg } from "./lang.ts";
import type { State } from "./domains.ts";

const NS = "http://www.w3.org/2000/svg";
export function el(tag: string, attrs: Record<string, string | number>, text?: string): SVGElement {
  const e = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, String(v));
  if (text !== undefined) e.textContent = text;
  return e;
}

type Place = { x: number; y: number };
const W = 138, H = 36, GX = 14, GY = 26, MARGIN = 27;

export function layout(g: Cfg): { at: Place[]; w: number; h: number } {
  // Longest path over forward edges; numbering already follows the source.
  const back = (e: { from: number; to: number }): boolean => g.nodes[e.to]!.loop && e.to <= e.from && reaches(g, e.to, e.from);
  const rank = g.nodes.map(() => 0);
  for (let k = 0; k < g.nodes.length; k++) {
    for (const e of g.edges) if (!back(e)) rank[e.to] = Math.max(rank[e.to]!, rank[e.from]! + 1);
    // What follows a loop is drawn below its whole body.
    for (const h of g.nodes) if (h.loop) {
      const out = Math.max(...g.edges.filter((e) => e.from === h.id).map((e) => e.to));
      for (let b = h.id + 1; b < out; b++) rank[out] = Math.max(rank[out]!, rank[b]! + 1);
    }
  }
  const rows: number[][] = [];
  g.nodes.forEach((n) => (rows[rank[n.id]!] ??= []).push(n.id));
  const widest = Math.max(...rows.map((r) => r.length));
  const w = Math.max(344, widest * W + (widest - 1) * GX + 2 * MARGIN);
  const at: Place[] = g.nodes.map(() => ({ x: 0, y: 0 }));
  rows.forEach((r, k) => {
    const total = r.length * W + (r.length - 1) * GX;
    r.forEach((id, i) => (at[id] = { x: (w - total) / 2 + i * (W + GX), y: 12 + k * (H + GY) }));
  });
  return { at, w, h: 12 + rows.length * (H + GY) };
}
function reaches(g: Cfg, a: number, b: number): boolean {
  const seen = new Set<number>([a]);
  const st = [a];
  while (st.length) {
    const v = st.pop()!;
    if (v === b) return true;
    for (const e of g.edges) if (e.from === v && !seen.has(e.to)) { seen.add(e.to); st.push(e.to); }
  }
  return false;
}

export function roomLabel(g: Cfg, id: number): string {
  const n = g.nodes[id]!;
  if (id === g.entry) return "gate";
  if (n.loop) return `loop, line ${n.line}`;
  const ins = g.edges.filter((e) => e.to === id);
  if (ins.length === 1 && ins[0]!.text) return ins[0]!.text;
  return n.label || "join";
}

export function drawPlan(svg: SVGSVGElement, g: Cfg, states: State[], current: number, selected: number, pick: (id: number) => void): void {
  const { at, w, h } = layout(g);
  const focused = document.activeElement?.getAttribute("data-room");
  svg.replaceChildren();
  svg.setAttribute("viewBox", `0 0 ${w} ${h}`);
  svg.style.maxWidth = `${w}px`;
  const defs = el("defs", {});
  const m = el("marker", { id: "arrow", viewBox: "0 0 8 8", refX: 7, refY: 4, markerWidth: 7, markerHeight: 7, orient: "auto" });
  m.append(el("path", { d: "M0 0L8 4L0 8z", class: "arrowhead" }));
  defs.append(m);
  svg.append(defs);
  let lane = 0, right = 0;
  for (const e of g.edges) {
    const a = at[e.from]!, b = at[e.to]!;
    if (b.y <= a.y) {
      const x = 8 + (lane++ % 3) * 6;
      svg.append(el("path", { d: `M${a.x} ${a.y + H / 2}C${x} ${a.y + H / 2} ${x} ${a.y + H / 2} ${x} ${a.y} L${x} ${b.y + H} C${x} ${b.y + H / 2} ${x} ${b.y + H / 2} ${b.x} ${b.y + H / 2}`, class: "passage back", "marker-end": "url(#arrow)" }));
    } else if (b.y - a.y > H + GY + 1 && a.x === b.x) {
      const x = w - 8 - (right++ % 3) * 6, r = a.x + W;
      svg.append(el("path", { d: `M${r} ${a.y + H / 2}C${x} ${a.y + H / 2} ${x} ${a.y + H / 2} ${x} ${a.y + H} L${x} ${b.y} C${x} ${b.y + H / 2} ${x} ${b.y + H / 2} ${b.x + W + 1} ${b.y + H / 2}`, class: "passage", "marker-end": "url(#arrow)" }));
    } else {
      const x1 = a.x + W / 2, x2 = b.x + W / 2, y1 = a.y + H, y2 = b.y - (g.nodes[e.to]!.loop ? 7 : 1);
      svg.append(el("path", { d: `M${x1} ${y1}C${x1} ${y1 + GY * 0.7} ${x2} ${y2 - GY * 0.7} ${x2} ${y2}`, class: "passage", "marker-end": "url(#arrow)" }));
    }
  }
  for (const n of g.nodes) {
    const p = at[n.id]!;
    const s = states[n.id]!;
    const cls = ["room", s.bottom ? "unseen" : "seen", n.loop ? "tower" : "", n.id === current ? "current" : "", n.id === selected ? "selected" : ""].join(" ");
    const label = roomLabel(g, n.id);
    const r = el("g", { class: cls, tabindex: 0, role: "button", "data-room": n.id, "aria-label": `Point ${n.id}: ${label}${s.bottom ? ", not reached" : ""}`, "aria-pressed": n.id === selected ? "true" : "false" });
    if (n.loop) {
      // crenellated outline
      const t = 6, step = W / 11;
      let d = `M${p.x} ${p.y + H}L${p.x} ${p.y}`;
      for (let k = 0; k < 11; k++) d += `L${p.x + k * step} ${p.y - (k % 2 ? 0 : t)}L${p.x + (k + 1) * step} ${p.y - (k % 2 ? 0 : t)}`;
      r.append(el("path", { d: `${d}L${p.x + W} ${p.y + H}z`, class: "wall" }));
    } else r.append(el("rect", { x: p.x, y: p.y, width: W, height: H, class: "wall" }));
    const short = label.length > 17 ? `${label.slice(0, 16)}…` : label;
    r.append(el("text", { x: p.x + 8, y: p.y + 23, class: "name" }, short));
    const title = el("title", {}, label);
    r.append(title);
    r.addEventListener("click", () => pick(n.id));
    r.addEventListener("keydown", (ev) => {
      const k = (ev as KeyboardEvent).key;
      if (k === "Enter" || k === " ") { ev.preventDefault(); pick(n.id); }
    });
    svg.append(r);
    if (focused === String(n.id)) (r as unknown as HTMLElement).focus({ preventScroll: true });
  }
}
