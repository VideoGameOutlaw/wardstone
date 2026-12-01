// Runs the real page code against a minimal DOM, so that a broken view fails here
// as well as in the browser tests.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { EXAMPLES } from "../src/examples.ts";
import { parse } from "../src/lang.ts";
import { layout } from "../src/plan.ts";

class Fake {
  tag: string;
  children: Fake[] = [];
  attrs = new Map<string, string>();
  style: Record<string, string> = {};
  dataset: Record<string, string> = {};
  handlers = new Map<string, ((e: unknown) => void)[]>();
  value = "";
  className = "";
  max = "";
  selectedIndex = 0;
  scope = "";
  private own = "";
  constructor(tag: string) { this.tag = tag; }
  set textContent(t: string) { this.own = t; this.children = []; }
  get textContent(): string { return this.own + this.children.map((c) => c.textContent).join(" "); }
  setAttribute(k: string, v: string): void { this.attrs.set(k, v); }
  getAttribute(k: string): string | null { return this.attrs.get(k) ?? null; }
  append(...c: Fake[]): void { this.children.push(...c); }
  replaceChildren(...c: Fake[]): void { this.children = c; }
  addEventListener(k: string, f: (e: unknown) => void): void { this.handlers.set(k, [...(this.handlers.get(k) ?? []), f]); }
  fire(k: string, e: unknown = {}): void { for (const f of this.handlers.get(k) ?? []) f(e); }
  all(tag: string): Fake[] { return this.children.flatMap((c) => [...(c.tag === tag ? [c] : []), ...c.all(tag)]); }
}

test("every example draws a plan, a ward, a table and findings", async () => {
  const html = readFileSync(new URL("../index.html", import.meta.url), "utf8");
  const ids = new Map([...html.matchAll(/<(\w+)[^>]*\bid="([^"]+)"/g)].map((m) => [m[2]!, new Fake(m[1]!)]));
  const env = globalThis as unknown as Record<string, unknown>;
  env["document"] = { getElementById: (i: string) => ids.get(i) ?? null, createElementNS: (_: string, t: string) => new Fake(t), createElement: (t: string) => new Fake(t), activeElement: null };
  env["window"] = { setTimeout: (f: () => void) => { f(); return 1; }, clearTimeout: () => undefined, setInterval: () => 1, clearInterval: () => undefined };
  env["Option"] = class extends Fake { constructor(t: string, v = "") { super("option"); this.textContent = t; this.value = v; } };
  env["fetch"] = async () => ({ ok: true, json: async () => JSON.parse(readFileSync(new URL("../reports.json", import.meta.url), "utf8")) as unknown });
  ids.get("delay")!.value = "1";
  ids.get("narrow")!.value = "2";
  await import("../src/main.ts");
  await new Promise((r) => setTimeout(r, 20));
  const id = (s: string): Fake => ids.get(s)!;
  EXAMPLES.forEach((e, i) => {
    id("example").selectedIndex = i;
    id("example").fire("change");
    const g = parse(e.text);
    for (const b of ["first", "next", "next", "last"]) {
      id(b).fire("click");
      assert.equal(id("plan").all("g").length, g.nodes.length, e.name);
      assert.ok(id("chart").all("line").length > 4, `${e.name}: no grid`);
      assert.ok(id("bounds").children.length >= 1);
      assert.ok(id("sentence").textContent.length > 20);
      for (const svg of ["plan", "chart"]) for (const p of id(svg).all("path")) assert.ok(!/NaN|Infinity/.test(p.getAttribute("d") ?? ""), `${e.name}: bad path`);
    }
    assert.ok(id("chart").all("circle").length > 0, `${e.name}: no pegs`);
    assert.ok(id("chart").all("path").some((p) => (p.getAttribute("class") ?? "").startsWith("ward")), `${e.name}: no ward`);
    assert.ok(id("findings").children.length > 0);
    assert.match(id("bounds").textContent, /pegs inside (\d+) of \1$/, e.name);
  });
  id("plan").all("g")[1]!.fire("keydown", { key: "Enter", preventDefault: () => undefined });
  id("source").value = "int x = ;";
  id("source").fire("input");
  assert.match(id("message").textContent, /^Line 1: /);
  assert.ok(id("reports").all("li").length > 5);
});

test("the plan stays inside its frame and rooms do not overlap", () => {
  for (const e of EXAMPLES) {
    const g = parse(e.text);
    const { at, w, h } = layout(g);
    assert.ok(w <= 360, `${e.name} needs ${w}px, more than a phone shows at full size`);
    at.forEach((p, i) => {
      assert.ok(p.x >= 20 && p.x + 138 <= w - 20 && p.y >= 0 && p.y + 36 <= h, e.name);
      at.forEach((q, j) => assert.ok(i === j || Math.abs(p.x - q.x) >= 138 || Math.abs(p.y - q.y) >= 36, `${e.name}: rooms ${i} and ${j}`));
    });
  }
});
