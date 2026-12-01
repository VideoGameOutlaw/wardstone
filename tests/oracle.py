#!/usr/bin/env python3
"""Exact oracles for octagons (enumeration) and polyhedra (rational arithmetic)."""
import itertools, json, subprocess, sys
from fractions import Fraction as Q

out = subprocess.run([sys.argv[1], "dump", sys.argv[2] if len(sys.argv) > 2 else "400"], capture_output=True, text=True, check=True).stdout
bad = 0
n_oct = n_poly = 0


def check(ok, *what):
    global bad
    if not ok:
        bad += 1
        if bad < 15:
            print("mismatch:", *what)


def matrix(points, n):
    m = [[max((1 - 2 * (i % 2)) * p[i // 2] - (1 - 2 * (j % 2)) * p[j // 2] for p in points) for j in range(2 * n)] for i in range(2 * n)]
    return [v for row in m for v in row]


def octagon(c):
    n = c["n"]
    pts = [p for p in itertools.product(range(-4, 5), repeat=n) if all(a * p[x] + b * p[y] <= k for x, a, y, b, k in c["cons"])]
    check(c["empty"] == (not pts), "emptiness", c["cons"])
    if not pts:
        return
    # Tight closure is exact on integer octagons, so every entry must equal the true maximum.
    check(matrix(pts, n) == c["m"], "closure", c["cons"])
    x, y, k = c["x"], c["y"], c["c"]
    if c["kind"] == 0:
        img = {p[:x] + (v,) + p[x + 1:] for p in pts for v in range(-4, 5)}
    elif c["kind"] == 1:
        img = {p[:x] + (p[x] + k + e,) + p[x + 1:] for p in pts for e in (0, 1)}
    else:
        img = {p[:x] + (c["sign"] * p[y] + k,) + p[x + 1:] for p in pts}
    check(matrix(list(img), n) == c["m2"], "transfer", c["kind"], c["cons"])


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def solve(rows, d):
    """Unique solution of d equations, or None."""
    m = [[Q(v) for v in r[1:]] + [Q(-r[0])] for r in rows]
    for col in range(d):
        piv = next((i for i in range(col, d) if m[i][col] != 0), None)
        if piv is None:
            return None
        m[col], m[piv] = m[piv], m[col]
        m[col] = [v / m[col][col] for v in m[col]]
        for i in range(d):
            if i != col and m[i][col] != 0:
                f = m[i][col]
                m[i] = [a - f * b for a, b in zip(m[i], m[col])]
    return tuple(m[i][d] for i in range(d))


def vertices(cons, d):
    vs = set()
    for sub in itertools.combinations(cons, d):
        p = solve(sub, d)
        if p is not None and all(dot(c, (1,) + p) >= 0 for c in cons):
            vs.add(p)
    return vs


def gens_of(p):
    return [tuple(Q(v, g[0]) for v in g[1:]) for g in p["rays"] if g[0] > 0]


def satisfied(con, p, eq):
    return all(dot(con, g) == 0 for g in p["lines"]) and all((dot(con, g) == 0) if eq else (dot(con, g) >= 0) for g in p["rays"])


def inside(pt, p):
    x = (1,) + pt
    return all(dot(c, x) == 0 for c in p["eqs"]) and all(dot(c, x) >= 0 for c in p["ineqs"])


def polyhedron(c):
    d = c["d"]
    for name, cons in (("a", c["c1"]), ("b", c["c2"])):
        p = c[name]
        if p["empty"]:
            # No grid point may satisfy the constraints.
            check(not any(all(dot(k, (1,) + g) >= 0 for k in cons) for g in itertools.product([Q(v, 2) for v in range(-14, 15)] if d == 2 else range(-7, 8), repeat=d)), "empty", cons)
            continue
        check(all(satisfied(k, p, False) for k in cons), "generators violate a constraint", cons)
        bounded = not p["lines"] and all(g[0] > 0 for g in p["rays"])
        if bounded:
            check(vertices(cons, d) == set(gens_of(p)), "vertices", cons)
        for g in gens_of(p):
            check(inside(g, p), "generator outside own constraints")
        # Both descriptions agree on sample points.
        for g in itertools.product(range(-3, 4), repeat=d):
            g = tuple(map(Q, g))
            check(inside(g, p) == all(dot(k, (1,) + g) >= 0 for k in cons), "constraint form", cons, g)
    a, b, j, w = c["a"], c["b"], c["join"], c["widen"]
    if not a["empty"] and not b["empty"]:
        for k in j["eqs"]:
            check(satisfied(k, a, True) and satisfied(k, b, True), "join equality")
        for k in j["ineqs"]:
            check(satisfied(k, a, False) and satisfied(k, b, False), "join is not an upper bound")
            # A facet of the hull touches a generator of one of the operands.
            if any(k[1:]):
                check(any(dot(k, g) == 0 for g in a["rays"] + b["rays"]), "join facet is not tight")
        # Generators of the hull come from the operands.
        own = set(gens_of(a)) | set(gens_of(b))
        if not a["lines"] and not b["lines"] and not j["lines"]:
            check(set(gens_of(j)) <= own, "join has a new vertex")
        for k in w["ineqs"]:
            check(satisfied(k, j, False), "widening is not an upper bound")
        for k in w["eqs"]:
            check(satisfied(k, j, True), "widening equality")
    if not a["empty"]:
        x, e = c["x"], c["e"]
        s = c["assign"]
        for g in gens_of(a):
            img = list(g)
            img[x] = dot(e, (1,) + g)
            check(inside(tuple(img), s), "assignment loses a point")
        if not a["lines"] and all(g[0] > 0 for g in a["rays"]):
            imgs = set()
            for g in gens_of(a):
                img = list(g)
                img[x] = dot(e, (1,) + g)
                imgs.add(tuple(img))
            check(set(gens_of(s)) <= imgs, "assignment adds a vertex")


for line in out.splitlines():
    c = json.loads(line)
    if c["t"] == "oct":
        n_oct += 1
        octagon(c)
    else:
        n_poly += 1
        polyhedron(c)
print(f"{n_oct} octagon cases, {n_poly} polyhedron cases, {bad} mismatches")
sys.exit(bad != 0)
