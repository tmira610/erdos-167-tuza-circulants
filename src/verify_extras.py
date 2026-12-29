#!/usr/bin/env python3
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
import solve_exact as se
import hunt_counterexample as hc

print("=== Sparse Tight Circulants at n=50, 51, 52 ===")
for n in [50, 51, 52]:
    with open(f"tight_n{n}.txt") as f:
        masks = [int(line.strip()) for line in f if line.strip()]
    cands = []
    for m in masks:
        steps = se.mask_to_steps(n, m)
        if se.is_connected(n, steps):
            cands.append((len(steps), m, steps))
    cands.sort()
    shown = 0
    for _, m, steps in cands[:6]:
        nu, tau = se.solve_exact_tuza(n, m)
        if nu > 0:
            print(f"  n={n} mask={m} S={steps} nu={nu} tau={tau} ratio={tau/nu:.4f} conn=True")
            shown += 1
            if shown >= 2:
                break

print("\n=== Checking dense graphs with >250 triangles (including the 4 MILP timeouts) ===")
for fam_name, glist in [
    ("Glued", hc.gen_glued_k4_k5_and_blowups()),
    ("SRGs", hc.gen_srg_paley_johnson_kneser()),
    ("STS", hc.gen_sts_graphs()),
]:
    for name, n, edges in glist:
        edges = hc.canonical_edges(edges)
        tris = hc.triangles_of(n, edges)
        if len(tris) > 250:
            adj = [set() for _ in range(n)]
            for u, v in edges:
                adj[u].add(v); adj[v].add(u)
            rem = [set(s) for s in adj]
            nu_lb = 0
            for u in range(n):
                for v in list(rem[u]):
                    if v <= u or v not in rem[u]: continue
                    cn = rem[u] & rem[v]
                    ws = [w for w in cn if w > v]
                    if ws:
                        w = ws[0]
                        rem[u].remove(v); rem[v].remove(u)
                        rem[u].remove(w); rem[w].remove(u)
                        rem[v].remove(w); rem[w].remove(v)
                        nu_lb += 1
            cur = [set(s) for s in adj]
            tau_ub = 0
            while True:
                best = (0, -1, -1)
                for u in range(n):
                    for v in cur[u]:
                        if v > u:
                            d = len(cur[u] & cur[v])
                            if d > best[0]:
                                best = (d, u, v)
                if best[0] == 0: break
                _, u, v = best
                cur[u].remove(v); cur[v].remove(u)
                tau_ub += 1
            print(f"  {fam_name} | {name}: n={n}, m={len(edges)}, tris={len(tris)}, greedy nu_lb={nu_lb}, tau_ub={tau_ub}, certified_tuza={tau_ub <= 2*nu_lb}")
