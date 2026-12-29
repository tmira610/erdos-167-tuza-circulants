#!/usr/bin/env python3
"""Exact MILP solver for Tuza's Conjecture (nu and tau) on circulant graphs."""
import sys
import time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csc_matrix

def mask_to_steps(n, mask):
    half = n // 2
    return [d for d in range(1, half + 1) if (mask >> (d - 1)) & 1]

def build_edges_and_triangles(n, steps):
    adj = [set() for _ in range(n)]
    edges = []
    edge_idx = {}
    for d in steps:
        for u in range(n):
            v = (u + d) % n
            a, b = (u, v) if u < v else (v, u)
            if (a, b) not in edge_idx:
                edge_idx[(a, b)] = len(edges)
                edges.append((a, b))
                adj[a].add(b)
                adj[b].add(a)
    triangles = []
    for u in range(n):
        for v in adj[u]:
            if v <= u:
                continue
            common = adj[u].intersection(adj[v])
            for w in common:
                if w > v:
                    e1 = edge_idx[(u, v)]
                    e2 = edge_idx[(u, w)]
                    e3 = edge_idx[(v, w)]
                    triangles.append((u, v, w, e1, e2, e3))
    return edges, triangles

def solve_exact_tuza(n, mask, return_witness=False):
    steps = mask_to_steps(n, mask)
    edges, triangles = build_edges_and_triangles(n, steps)
    m = len(edges)
    t = len(triangles)
    if t == 0:
        return (0, 0, [], []) if return_witness else (0, 0)

    # Incidence matrix A (t x m): A[i, e] = 1 iff edge e in triangle i
    rows = []
    cols = []
    for i, (u, v, w, e1, e2, e3) in enumerate(triangles):
        rows.extend([i, i, i])
        cols.extend([e1, e2, e3])
    data = np.ones(len(rows), dtype=float)
    A = csc_matrix((data, (rows, cols)), shape=(t, m))

    # 1) Exact tau(G): min sum(x_e) s.t. A x >= 1, x in {0, 1}
    res_tau = milp(
        c=np.ones(m),
        integrality=np.ones(m),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A, lb=np.ones(t), ub=np.inf),
    )
    assert res_tau.success, f"tau MILP failed for n={n}, mask={mask}: {res_tau.message}"
    x_tau = np.rint(res_tau.x).astype(int)
    tau = int(x_tau.sum())
    # Explicitly verify tau hitting set
    assert np.all(A @ x_tau >= 1), "INVALID tau hitting set!"

    # 2) Exact nu(G): max sum(y_i) s.t. A^T y <= 1, y in {0, 1}
    res_nu = milp(
        c=-np.ones(t),
        integrality=np.ones(t),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A.T, lb=-np.inf, ub=np.ones(m)),
    )
    assert res_nu.success, f"nu MILP failed for n={n}, mask={mask}: {res_nu.message}"
    y_nu = np.rint(res_nu.x).astype(int)
    nu = int(y_nu.sum())
    # Explicitly verify nu packing
    assert np.all(A.T @ y_nu <= 1), "INVALID nu packing!"

    if return_witness:
        hit_edges = [edges[e] for e in range(m) if x_tau[e] == 1]
        pack_tris = [(triangles[i][0], triangles[i][1], triangles[i][2]) for i in range(t) if y_nu[i] == 1]
        return nu, tau, pack_tris, hit_edges
    return nu, tau

def is_connected(n, steps):
    if not steps:
        return n <= 1
    from math import gcd
    g = n
    for d in steps:
        g = gcd(g, d)
    return g == 1

def main():
    n = int(sys.argv[1])
    path = sys.argv[2]
    mode = sys.argv[3] if len(sys.argv) > 3 else "unresolved"
    limit = int(sys.argv[4]) if len(sys.argv) > 4 else 0

    with open(path) as f:
        masks = [int(line.strip()) for line in f if line.strip()]
    if limit > 0:
        masks = masks[:limit]

    t0 = time.time()
    counterexamples = []
    best_ratio = 0.0
    best_all = []
    best_conn_ratio = 0.0
    best_conn = []

    for idx, mask in enumerate(masks):
        nu, tau = solve_exact_tuza(n, mask)
        if tau > 2 * nu:
            counterexamples.append((mask, mask_to_steps(n, mask), nu, tau))
            print(f"!!! COUNTEREXAMPLE FOUND !!! n={n} mask={mask} S={mask_to_steps(n, mask)} nu={nu} tau={tau}", flush=True)
        if nu > 0:
            ratio = tau / nu
            steps = mask_to_steps(n, mask)
            conn = is_connected(n, steps)
            if ratio > best_ratio - 1e-9:
                if ratio > best_ratio + 1e-9:
                    best_ratio = ratio
                    best_all = []
                if len(best_all) < 5:
                    best_all.append((mask, steps, nu, tau, conn))
            if conn and ratio > best_conn_ratio - 1e-9:
                if ratio > best_conn_ratio + 1e-9:
                    best_conn_ratio = ratio
                    best_conn = []
                if len(best_conn) < 5:
                    best_conn.append((mask, steps, nu, tau))

    dt = time.time() - t0
    print(f"[{mode}] n={n}: solved {len(masks)} graphs in {dt:.2f}s | counterexamples={len(counterexamples)} | best_ratio={best_ratio:.4f} | best_conn_ratio={best_conn_ratio:.4f}")
    for m, s, nu, tau, conn in best_all[:3]:
        print(f"  top: mask={m} S={s} nu={nu} tau={tau} ratio={tau/nu:.4f} conn={conn}")
    for m, s, nu, tau in best_conn[:3]:
        print(f"  top_conn: mask={m} S={s} nu={nu} tau={tau} ratio={tau/nu:.4f}")

if __name__ == "__main__":
    main()
