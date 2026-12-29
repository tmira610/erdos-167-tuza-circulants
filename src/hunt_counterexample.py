#!/usr/bin/env python3
"""
Erdős Problem #167 (Tuza's Conjecture) — General (Non-Circulant) Counterexample Hunt
====================================================================================
Tests structured extremal families + C simulated-annealing candidates with exact SciPy MILP,
plus checks whether any connected graph achieves tau/nu > 2 (counterexample!) or
non-trivial tau/nu == 2 (not merely edge-disjoint K4/K5 blocks).
"""

import itertools
import math
import random
import sys
import time
from collections import defaultdict, deque
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csc_matrix


def canonical_edges(edges):
    s = set()
    for u, v in edges:
        if u != v:
            s.add((u, v) if u < v else (v, u))
    return sorted(s)


def is_connected(n, edges):
    if n <= 1:
        return True
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    vis = [False] * n
    q = deque([0])
    vis[0] = True
    cnt = 1
    while q:
        u = q.popleft()
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                cnt += 1
                q.append(v)
    return cnt == n


def triangles_of(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    tris = []
    for u, v in edges:
        common = adj[u].intersection(adj[v])
        for w in common:
            if w > v:
                tris.append((u, v, w))
    return tris


def solve_exact_tuza(n, edges, time_limit=8.0):
    edges = canonical_edges(edges)
    tris = triangles_of(n, edges)
    m = len(edges)
    t = len(tris)
    if t == 0:
        return 0, 0, 0.0, t, True

    e_idx = {e: i for i, e in enumerate(edges)}
    rows = []
    cols = []
    for j, (u, v, w) in enumerate(tris):
        rows.extend([e_idx[(u, v)], e_idx[(v, w)], e_idx[(u, w)]])
        cols.extend([j, j, j])
    data = np.ones(len(rows), dtype=float)
    A = csc_matrix((data, (rows, cols)), shape=(m, t))

    opts = {"time_limit": time_limit, "disp": False}

    # Exact nu(G): max 1^T y s.t. A y <= 1, y in {0, 1}
    res_nu = milp(
        c=-np.ones(t),
        integrality=np.ones(t),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A, -np.inf, np.ones(m)),
        options=opts,
    )
    # Exact tau(G): min 1^T x s.t. A^T x >= 1, x in {0, 1}
    res_tau = milp(
        c=np.ones(m),
        integrality=np.ones(m),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A.T, np.ones(t), np.inf),
        options=opts,
    )
    ok = (res_nu.status == 0 and res_tau.status == 0)
    if not ok:
        return None, None, None, t, False

    nu = int(round(-res_nu.fun))
    tau = int(round(res_tau.fun))

    # Independent verification of returned witnesses
    y = np.round(res_nu.x).astype(int)
    x = np.round(res_tau.x).astype(int)
    assert int(y.sum()) == nu
    assert int(x.sum()) == tau
    assert np.all(A @ y <= 1 + 1e-6)
    assert np.all(A.T @ x >= 1 - 1e-6)

    # Fractional LP relaxation nu* = tau* (quick)
    res_lp = milp(
        c=np.ones(m),
        integrality=np.zeros(m),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A.T, np.ones(t), np.inf),
        options={"time_limit": 2.0, "disp": False},
    )
    tau_star = float(res_lp.fun) if res_lp.status == 0 else float("nan")
    return nu, tau, tau_star, t, True


def is_pure_k4_k5_edge_disjoint_blocks(n, edges):
    """Heuristic check: do all triangles decompose into edge-disjoint K4 or K5 subgraphs?"""
    edges = canonical_edges(edges)
    tris = triangles_of(n, edges)
    if not tris:
        return True
    # Build triangle adjacency (sharing an edge)
    edge_to_tris = defaultdict(list)
    for idx, (u, v, w) in enumerate(tris):
        edge_to_tris[(u, v)].append(idx)
        edge_to_tris[(v, w)].append(idx)
        edge_to_tris[(u, w)].append(idx)
    vis = [False] * len(tris)
    for i in range(len(tris)):
        if vis[i]:
            continue
        q = deque([i])
        vis[i] = True
        comp_verts = set()
        comp_tris = 0
        while q:
            cur = q.popleft()
            comp_tris += 1
            u, v, w = tris[cur]
            comp_verts.update((u, v, w))
            for e in ((u, v), (v, w), (u, w)):
                for nxt in edge_to_tris[e]:
                    if not vis[nxt]:
                        vis[nxt] = True
                        q.append(nxt)
        # Pure K4 has 4 verts & 4 tris; pure K5 has 5 verts & 10 tris
        if not ((len(comp_verts) == 4 and comp_tris == 4) or (len(comp_verts) == 5 and comp_tris == 10)):
            return False
    return True


# -------------------- Structured Graph Generators --------------------

def gen_complete_and_deletions():
    graphs = []
    for n in range(4, 11):
        E = list(itertools.combinations(range(n), 2))
        graphs.append((f"K_{n}", n, E))
        # K_n minus matching of size k
        for k in range(1, n // 2 + 1):
            rem = {(2 * i, 2 * i + 1) for i in range(k)}
            graphs.append((f"K_{n}-M_{k}", n, [e for e in E if e not in rem]))
        # K_n minus C_k
        for k in range(3, min(n, 7) + 1):
            rem = {(min(i, (i + 1) % k), max(i, (i + 1) % k)) for i in range(k)}
            graphs.append((f"K_{n}-C_{k}", n, [e for e in E if e not in rem]))
    return graphs


def gen_glued_k4_k5_and_blowups():
    graphs = []
    # Book of K4s sharing 1 edge (2..6 pages)
    for p in range(2, 7):
        n = 2 + 2 * p
        E = [(0, 1)]
        for i in range(p):
            a, b = 2 + 2 * i, 3 + 2 * i
            E.extend([(0, a), (0, b), (1, a), (1, b), (a, b)])
        graphs.append((f"K4_book_e({p})", n, E))
        # Also with ring edges between pages
        E2 = list(E)
        for i in range(p):
            E2.append((2 + 2 * i, 2 + 2 * ((i + 1) % p)))
        graphs.append((f"K4_book_e_ring({p})", n, E2))

    # K4 ring sharing 1 vertex + chords
    for r in range(3, 7):
        n = 3 * r
        E = []
        for i in range(r):
            vs = [3 * i, 3 * i + 1, 3 * i + 2, (3 * (i + 1)) % n]
            E.extend(itertools.combinations(vs, 2))
        graphs.append((f"K4_vring({r})", n, E))
        # Add chord between opposite midpoints
        E2 = list(E) + [(3 * i + 1, (3 * (i + 1) + 1) % n) for i in range(r)]
        graphs.append((f"K4_vring_chords({r})", n, E2))

    # Overlapping K5s sharing an edge or triangle
    for p in range(2, 5):
        n = 2 + 3 * p
        E = [(0, 1)]
        for i in range(p):
            vs = [0, 1, 2 + 3 * i, 3 + 3 * i, 4 + 3 * i]
            E.extend(itertools.combinations(vs, 2))
        graphs.append((f"K5_book_e({p})", n, E))

    # Blowups of C5 (both independent parts and clique parts, balanced and unbalanced)
    for parts in [(2,2,2,2,2), (3,2,2,2,2), (3,3,2,2,2), (3,3,3,2,2), (3,3,3,3,3), (4,3,3,3,3)]:
        n = sum(parts)
        idx = []
        cur = 0
        for p in parts:
            idx.append(list(range(cur, cur + p)))
            cur += p
        # With clique parts (creates triangles across C5 edges + inside parts)
        E_cl = []
        for i in range(5):
            E_cl.extend(itertools.combinations(idx[i], 2))
            for u in idx[i]:
                for v in idx[(i + 1) % 5]:
                    E_cl.append((u, v))
        graphs.append((f"C5_cliqueblowup{parts}", n, E_cl))

    # AG(2,4): 16 points (F_4 x F_4), 20 lines of size 4 (each a K4, pairwise sharing <=1 pt!)
    # F_4 = {0,1,2,3} with x^2+x+1=0: mul table
    f4_add = [[a ^ b for b in range(4)] for a in range(4)]
    f4_mul = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    ag24_lines = []
    # Vertical lines x = c
    for c in range(4):
        ag24_lines.append([c * 4 + y for y in range(4)])
    # Lines y = m*x + b
    for m in range(4):
        for b in range(4):
            ag24_lines.append([x * 4 + f4_add[f4_mul[m][x]][b] for x in range(4)])
    rng = random.Random(167)
    for k in [4, 5, 6, 7, 8, 9, 10, 12, 16, 20]:
        for trial in range(3 if k < 20 else 1):
            chosen = rng.sample(ag24_lines, k) if trial > 0 else ag24_lines[:k]
            E = []
            for L in chosen:
                E.extend(itertools.combinations(L, 2))
            graphs.append((f"AG24_sub(k={k},t={trial})", 16, E))

    # PG(2,3): 13 points, 13 K4 lines (cyclic difference set {0,1,3,9} mod 13)
    pg23_lines = [[(i + d) % 13 for d in (0, 1, 3, 9)] for i in range(13)]
    for k in [3, 4, 5, 6, 7, 8, 10, 13]:
        for trial in range(3 if k < 13 else 1):
            chosen = rng.sample(pg23_lines, k) if trial > 0 else pg23_lines[:k]
            E = []
            for L in chosen:
                E.extend(itertools.combinations(L, 2))
            graphs.append((f"PG23_sub(k={k},t={trial})", 13, E))

    return graphs


def gen_srg_paley_johnson_kneser():
    graphs = []
    # Paley graphs P(q) for prime q = 5, 13, 17
    for q in [5, 13, 17]:
        qr = {(x * x) % q for x in range(1, q)}
        E = [(u, v) for u in range(q) for v in range(u + 1, q) if (v - u) % q in qr]
        graphs.append((f"Paley({q})", q, E))
    # Paley(9) over F_9 = F_3[i]/(i^2+1)
    f9 = [(a, b) for a in range(3) for b in range(3)]
    def f9_mul(x, y):
        return ((x[0]*y[0] - x[1]*y[1]) % 3, (x[0]*y[1] + x[1]*y[0]) % 3)
    qr9 = {f9_mul(x, x) for x in f9 if x != (0, 0)}
    E9 = []
    for i in range(9):
        for j in range(i + 1, 9):
            diff = ((f9[j][0] - f9[i][0]) % 3, (f9[j][1] - f9[i][1]) % 3)
            if diff in qr9:
                E9.append((i, j))
    graphs.append(("Paley(9)", 9, E9))

    # Shrikhande graph on Z_4 x Z_4
    sh_diff = {(0,1),(0,3),(1,0),(3,0),(1,1),(3,3)}
    E_sh = []
    for i in range(16):
        x1, y1 = divmod(i, 4)
        for j in range(i + 1, 16):
            x2, y2 = divmod(j, 4)
            if ((x2 - x1) % 4, (y2 - y1) % 4) in sh_diff:
                E_sh.append((i, j))
    graphs.append(("Shrikhande(16)", 16, E_sh))

    # Rook's graphs K_a x K_b
    for a, b in [(3,3), (3,4), (4,4), (4,5)]:
        E = []
        for i in range(a * b):
            r1, c1 = divmod(i, b)
            for j in range(i + 1, a * b):
                r2, c2 = divmod(j, b)
                if r1 == r2 or c1 == c2:
                    E.append((i, j))
        graphs.append((f"Rook({a}x{b})", a * b, E))

    # Johnson graphs J(n, k) and Kneser complements
    for n_set, k_set in [(5, 2), (6, 2), (7, 2), (6, 3)]:
        verts = list(itertools.combinations(range(n_set), k_set))
        nv = len(verts)
        Ej = []
        Ekc = []
        for i in range(nv):
            si = set(verts[i])
            for j in range(i + 1, nv):
                inter = len(si.intersection(verts[j]))
                if inter == k_set - 1:
                    Ej.append((i, j))
                if inter >= 1:
                    Ekc.append((i, j))
        graphs.append((f"Johnson({n_set},{k_set})", nv, Ej))
        if nv <= 20:
            graphs.append((f"KneserComp({n_set},{k_set})", nv, Ekc))

    # Clebsch complement (16v, 10-reg: folded 5-cube complement -> actually wait: Clebsch is 5-reg triangle-free, complement is 10-reg!)
    # Vertices = Z_2^4, Clebsch edges = weight 1 or weight 4 -> complement = weight 2 or 3
    E_cl = []
    for u in range(16):
        for v in range(u + 1, 16):
            w = bin(u ^ v).count("1")
            if w in (2, 3):
                E_cl.append((u, v))
    graphs.append(("ClebschComp(16)", 16, E_cl))

    return graphs


def gen_nonabelian_cayley():
    graphs = []
    rng = random.Random(2026)

    def make_group_cayley(name, elems, mul_fn, inv_fn, max_samples=35):
        n = len(elems)
        idx = {e: i for i, e in enumerate(elems)}
        id_e = elems[0]
        # Partition non-identity elements into {g, g^-1} pairs
        pairs = []
        seen = {id_e}
        for g in elems:
            if g in seen:
                continue
            gi = inv_fn(g)
            if gi == g:
                pairs.append((g,))
                seen.add(g)
            else:
                pairs.append((g, gi))
                seen.add(g)
                seen.add(gi)
        npairs = len(pairs)
        subsets = []
        if npairs <= 7:
            for mask in range(1, 1 << npairs):
                subsets.append([i for i in range(npairs) if (mask >> i) & 1])
            if len(subsets) > max_samples:
                subsets = rng.sample(subsets, max_samples)
        else:
            for _ in range(max_samples):
                k = rng.randint(2, min(6, npairs))
                subsets.append(sorted(rng.sample(range(npairs), k)))
        for s_idx, sub in enumerate(subsets):
            S = set()
            for p_i in sub:
                for g in pairs[p_i]:
                    S.add(g)
            E = []
            for i, g in enumerate(elems):
                for s in S:
                    j = idx[mul_fn(g, s)]
                    if i < j:
                        E.append((i, j))
            if len(E) <= 130:
                graphs.append((f"Cay({name},#{s_idx},d={len(S)})", n, E))

    # Dihedral D_m (2m elements: (r, f) with r in Z_m, f in {0,1})
    for m in [4, 5, 6, 8]:
        elems = [(r, f) for f in (0, 1) for r in range(m)]
        def d_mul(a, b, m=m):
            r1, f1 = a; r2, f2 = b
            return ((r1 + r2) % m, f1 ^ f2) if f1 == 0 else ((r1 - r2) % m, f1 ^ f2)
        def d_inv(a, m=m):
            r, f = a
            return ((-r) % m, 0) if f == 0 else (r, 1)
        make_group_cayley(f"D_{m}", elems, d_mul, d_inv, max_samples=30)

    # Permutation groups A_4 (12) and S_4 (24)
    def perm_mul(p, q):
        return tuple(p[q[i]] for i in range(len(p)))
    def perm_inv(p):
        inv = [0] * len(p)
        for i, v in enumerate(p):
            inv[v] = i
        return tuple(inv)
    def perm_even(p):
        invs = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
        return invs % 2 == 0

    s4 = list(itertools.permutations(range(4)))
    a4 = [p for p in s4 if perm_even(p)]
    make_group_cayley("A_4", a4, perm_mul, perm_inv, max_samples=40)
    make_group_cayley("S_4", s4, perm_mul, perm_inv, max_samples=35)

    # SL(2, 3) (24 elements: 2x2 matrices over F_3 with det = 1)
    sl23 = []
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for d in range(3):
                    if (a * d - b * c) % 3 == 1:
                        sl23.append((a, b, c, d))
    # Put identity first
    sl23.remove((1, 0, 0, 1))
    sl23.insert(0, (1, 0, 0, 1))
    def m_mul(x, y):
        return (
            (x[0]*y[0] + x[1]*y[2]) % 3,
            (x[0]*y[1] + x[1]*y[3]) % 3,
            (x[2]*y[0] + x[3]*y[2]) % 3,
            (x[2]*y[1] + x[3]*y[3]) % 3,
        )
    def m_inv(x):
        return (x[3] % 3, (-x[1]) % 3, (-x[2]) % 3, x[0] % 3)
    make_group_cayley("SL(2,3)", sl23, m_mul, m_inv, max_samples=35)

    return graphs


def gen_sts_graphs():
    graphs = []
    # STS(7): Fano plane (7 pts, 7 triples)
    sts7 = [(i, (i + 1) % 7, (i + 3) % 7) for i in range(7)]
    # STS(9): AG(2,3) (9 pts, 12 triples)
    sts9 = [
        (0,1,2),(3,4,5),(6,7,8),
        (0,3,6),(1,4,7),(2,5,8),
        (0,4,8),(1,5,6),(2,3,7),
        (0,5,7),(1,3,8),(2,4,6),
    ]
    # STS(13): cyclic with base blocks {0,1,4} and {0,2,7} mod 13 (26 triples)
    sts13 = [(i, (i + 1) % 13, (i + 4) % 13) for i in range(13)] +             [(i, (i + 2) % 13, (i + 7) % 13) for i in range(13)]
    # STS(15): PG(3,2) (15 nonzero vectors in F_2^4, triples {x, y, x^y})
    sts15 = []
    for x in range(1, 16):
        for y in range(x + 1, 16):
            z = x ^ y
            if z > y:
                sts15.append((x - 1, y - 1, z - 1))

    rng = random.Random(777)
    for name, n, blocks in [("STS(7)", 7, sts7), ("STS(9)", 9, sts9), ("STS(13)", 13, sts13), ("STS(15)", 15, sts15)]:
        # 1. Block-intersection graph (two blocks adjacent if they share a point)
        nb = len(blocks)
        if nb <= 26:
            Eb = []
            for i in range(nb):
                si = set(blocks[i])
                for j in range(i + 1, nb):
                    if si.intersection(blocks[j]):
                        Eb.append((i, j))
            graphs.append((f"{name}_blockInt", nb, Eb))
        # 2. Subsets of blocks -> collinearity graphs (notice: any subset of STS blocks is a linear 3-graph!)
        for frac in [0.4, 0.6, 0.75, 0.9]:
            k = max(3, int(round(frac * nb)))
            for t in range(3):
                sub = rng.sample(blocks, k)
                E = []
                for a, b, c in sub:
                    E.extend([(a, b), (b, c), (a, c)])
                graphs.append((f"{name}_sub({k},t={t})", n, E))
    return graphs


def load_sa_candidates(path):
    graphs = []
    with open(path) as f:
        for idx, line in enumerate(f):
            parts = line.strip().split()
            if not parts:
                continue
            n = int(parts[0])
            edges = []
            for tok in parts[3:]:
                u, v = tok.split(",")
                edges.append((int(u), int(v)))
            graphs.append((f"SA_n{n}_#{idx}", n, edges))
    return graphs


def main():
    t0 = time.time()
    families = [
        ("Complete & Deletions", gen_complete_and_deletions()),
        ("Glued K4/K5, Blowups, AG(2,4)/PG(2,3)", gen_glued_k4_k5_and_blowups()),
        ("SRGs, Paley, Johnson, KneserComp", gen_srg_paley_johnson_kneser()),
        ("Non-Abelian Cayley (D_m, A_4, S_4, SL(2,3))", gen_nonabelian_cayley()),
        ("STS(7,9,13,15) Complexes", gen_sts_graphs()),
        ("C Simulated Annealing (n=10..24)", load_sa_candidates("sa_candidates.txt")),
    ]

    total_tested = 0
    total_solved = 0
    total_timeout = 0
    counterexamples = []
    nontrivial_tight = []
    overall_top = []

    for fam_name, glist in families:
        f_tested = 0
        f_solved = 0
        f_timeout = 0
        f_best_ratio = 0.0
        f_best = None
        f_tight_nontriv = 0
        for name, n, edges in glist:
            f_tested += 1
            total_tested += 1
            nu, tau, tau_star, n_tris, ok = solve_exact_tuza(n, edges, time_limit=5.0)
            if not ok:
                f_timeout += 1
                total_timeout += 1
                continue
            f_solved += 1
            total_solved += 1
            if nu == 0:
                continue
            ratio = tau / nu
            if tau > 2 * nu:
                counterexamples.append((fam_name, name, n, len(canonical_edges(edges)), n_tris, nu, tau, tau_star))
                print(f"!!! COUNTEREXAMPLE FOUND !!! {fam_name} | {name} n={n} nu={nu} tau={tau}", flush=True)
            if ratio > f_best_ratio + 1e-9:
                f_best_ratio = ratio
                f_best = (name, n, len(canonical_edges(edges)), n_tris, nu, tau, tau_star, is_connected(n, canonical_edges(edges)))
            if tau == 2 * nu and is_connected(n, canonical_edges(edges)):
                pure = is_pure_k4_k5_edge_disjoint_blocks(n, edges)
                if not pure:
                    f_tight_nontriv += 1
                    if len(nontrivial_tight) < 20:
                        nontrivial_tight.append((fam_name, name, n, len(canonical_edges(edges)), n_tris, nu, tau, tau_star))
            overall_top.append((ratio, tau - 2 * nu, fam_name, name, n, len(canonical_edges(edges)), n_tris, nu, tau, tau_star))

        print(f"[FAMILY] {fam_name}: tested={f_tested}, exact_solved={f_solved}, timeout={f_timeout}, best_ratio={f_best_ratio:.4f}, nontriv_tight={f_tight_nontriv}")
        if f_best:
            bn, n_, m_, nt_, nu_, tau_, ts_, conn_ = f_best
            print(f"         best: {bn} (n={n_}, m={m_}, tris={nt_}, nu={nu_}, tau={tau_}, tau*={ts_:.2f}, ratio={tau_/nu_:.4f}, conn={conn_})")

    overall_top.sort(key=lambda x: (-x[0], -x[1], -x[8]))
    print(f"\n=== OVERALL GENERAL-GRAPH HUNT SUMMARY ({time.time() - t0:.2f}s) ===")
    print(f"Total MILP-tested={total_tested}, exact_solved={total_solved}, timeout={total_timeout}, counterexamples={len(counterexamples)}")
    print(f"Non-trivial connected tight (tau=2*nu, NOT pure K4/K5 blocks) found: {len(nontrivial_tight)}")
    for item in nontrivial_tight[:10]:
        print("  NONTRIV_TIGHT:", item)
    print("Top 10 ratios overall:")
    for item in overall_top[:10]:
        print(f"  ratio={item[0]:.4f} diff={item[1]} | {item[2]} | {item[3]} (n={item[4]}, m={item[5]}, tris={item[6]}, nu={item[7]}, tau={item[8]}, tau*={item[9]:.2f})")

if __name__ == "__main__":
    main()
