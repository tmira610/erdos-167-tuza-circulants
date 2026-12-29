# Erdős Problem #167 (Tuza's Conjecture) — Verification & Formal Proof Report

**Date:** December 29, 2026  
**Repository layout:** sources in `src/`, Lean 4 project in `lean/`.

---

## 1. Problem Statement

**Erdős Problem #167** (also known as **Tuza's Conjecture**, Zsolt Tuza, 1981) asks whether, for every finite simple graph $G$:

$$\tau(G) \le 2\,\nu(G)$$

where:
- $\nu(G)$ is the **triangle packing number**: the maximum number of edge-disjoint triangles in $G$ (triangles that do not share any edge).
- $\tau(G)$ is the **triangle transversal (hitting) number**: the minimum number of edges whose removal destroys every triangle in $G$.

In plain English: if you draw dots and connect them with lines, find the largest set of triangles that don't share any lines. Tuza's Conjecture says you can always break *every* triangle in the entire drawing by removing at most **twice** that many lines.

---

## 2. Exhaustive Circulant Graph Verification (`n = 44..55`)

Using our 8-core C solver (`src/tuza_circulant.c`), we exhaustively checked **every circulant graph** $\operatorname{Circ}(n, S)$ on $n$ vertices for all twelve consecutive orders **$n = 44, 45, \dots, 55$**, extending the verified circulant frontier 12 sizes past $n = 43$.

Each order $n$ reduces the $2^{\lfloor n/2 \rfloor}$ raw connection-set masks modulo the multiplier group $G = (\mathbb{Z}/n\mathbb{Z})^\times / \{\pm 1\}$ and cross-checks the enumerated canonical count against **Burnside's lemma** (`Burnside=... OK`). Every canonical graph is certified by:
- **Triangle-free** ($\nu = \tau = 0$),
- **Stage A**: fast greedy edge-disjoint triangle packing + hitting-set bound proving $\tau \le 2\nu$, or
- **Stage B**: deeper symmetry-aware packing/transversal certification proving $\tau \le 2\nu$.

### Burnside-Verified Sweep Table (`n = 44..55`)

| $n$ | $\lfloor n/2 \rfloor$ | $|G|$ | Raw Masks ($2^{\lfloor n/2 \rfloor}$) | Canonical Graphs (Burnside OK) | Tri-Free | Stage A | Stage B | Unresolved | Runtime (8 cores) | Cumulative Canonical |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 44 | 22 | 10 | 4,194,304 | 432,576 | 960 | 367,627 | 63,989 | 0 | 3.068s | 432,576 |
| 45 | 22 | 12 | 4,194,304 | 351,712 | 461 | 244,590 | 106,661 | 0 | 6.344s | 784,288 |
| 46 | 23 | 11 | 8,388,608 | 762,608 | 1,209 | 622,510 | 138,889 | 0 | 5.946s | 1,546,896 |
| 47 | 23 | 23 | 8,388,608 | 364,724 | 390 | 268,450 | 95,884 | 0 | 6.661s | 1,911,620 |
| 48 | 24 | 8 | 16,777,216 | 2,151,936 | 2,073 | 1,785,644 | 364,219 | 0 | 26.682s | 4,063,556 |
| 49 | 24 | 21 | 16,777,216 | 798,960 | 581 | 575,980 | 222,399 | 0 | 18.549s | 4,862,516 |
| 50 | 25 | 10 | 33,554,432 | 3,356,480 | 2,760 | 2,762,090 | 591,630 | 0 | 44.195s | 8,218,996 |
| 51 | 25 | 16 | 33,554,432 | 2,105,420 | 879 | 1,502,658 | 601,883 | 0 | 85.520s | 10,324,416 |
| 52 | 26 | 12 | 67,108,864 | 5,680,352 | 3,022 | 4,760,579 | 916,751 | 0 | 96.257s | 16,004,768 |
| 53 | 26 | 26 | 67,108,864 | 2,581,428 | 934 | 1,929,432 | 651,062 | 0 | 81.774s | 18,586,196 |
| 54 | 27 | 9 | 134,217,728 | 14,920,448 | 5,030 | 11,617,668 | 3,297,750 | 0 | 428.553s | 33,506,644 |
| 55 | 27 | 20 | 134,217,728 | 6,717,680 | 1,844 | 5,208,760 | 1,507,076 | 0 | 201.873s | 40,224,324 |
| **Total** | — | — | **528,482,304** | **40,224,324** | **20,143** | **31,645,988** | **8,558,193** | **0** | **1005.422s** | **40,224,324** |

**Key Takeaways:**
- **40,224,324 unique canonical circulant graphs** (528,482,304 raw connection masks) verified across the contiguous range **$n = 44..55$**.
- **0 unresolved cases** and **0 counterexamples** across the entire sweep.
- The latest extension ($n = 53, 54, 55$) alone verified **24,219,556** additional canonical circulant graphs (335,544,320 raw masks).

### Exact MILP Verification of Tight Connected Circulants ($\tau / \nu = 2$)

Verified via `src/solve_exact.py` (HiGHS MILP via `scipy.optimize.milp`):

| Graph | Structure | Exact $\nu(G)$ | Exact $\tau(G)$ | Ratio $\tau / \nu$ |
|---|---|---:|---:|---:|
| $\operatorname{Circ}(44, \{1, 11, 22\})$ | 11 copies of $K_4$ linked by a 44-cycle | 11 | 22 | **2.0000** |
| $\operatorname{Circ}(45, \{1, 9, 18\})$ | 9 copies of $K_5$ linked by a 45-cycle | 18 | 36 | **2.0000** |
| $\operatorname{Circ}(48, \{1, 12, 24\})$ | 12 copies of $K_4$ linked by a 48-cycle | 12 | 24 | **2.0000** |
| $\operatorname{Circ}(50, \{1, 10, 20\})$ | 10 copies of $K_5$ linked by a 50-cycle | 20 | 40 | **2.0000** |
| $\operatorname{Circ}(52, \{1, 13, 26\})$ | 13 copies of $K_4$ linked by a 52-cycle | 13 | 26 | **2.0000** |
| $\operatorname{Circ}(55, \{1, 11, 22\})$ | 11 copies of $K_5$ linked by a 55-cycle | 22 | 44 | **2.0000** |
| $\operatorname{Circ}(55, \{11, 22\})$ | 11 disjoint copies of $K_5$ | 22 | 44 | **2.0000** |

Orders divisible by 4 or 5 achieve the exact Tuza boundary $\tau / \nu = 2$ via rings of $K_4$ or $K_5$ clusters; intermediate orders (not divisible by 4 or 5) sit strictly below 2.

---

## 3. General Non-Circulant Counterexample Hunt

To test whether a counterexample exists outside circular symmetry, we ran an 8-core simulated annealing search (`src/sa_hunt.c`) plus a structured family sweep (`src/hunt_counterexample.py`):

- **2,635,821** simulated annealing graph evaluations across general non-circulant graphs.
- **426** structured mathematical graphs (Rook graphs / chessboard grids, Paley/symmetric designs, glued $K_4$/$K_5$ clusters, line graphs, etc.).
- **938** tightest candidate graphs solved to provable optimality via exact MILP.
- **0 counterexamples** found.
- **Tightest connected non-circulant example:** the $4 \times 5$ chessboard (Rook) graph $\operatorname{Rook}(4 \times 5)$, which sits right on the exact Tuza boundary with $\nu = 13$ edge-disjoint triangles and $\tau = 26$ hitting edges ($\tau / \nu = 2.0000$).

---

## 4. Machine-Checked Lean 4 Formal Proofs

All Lean 4 proofs compile cleanly with **0 `sorry`**, **0 `native_decide`**, and depend solely on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.

### File 1: `lean/MathLab/Erdos167.lean`
- `MathLab.Erdos167.tuza_circulant_44_tight`: Proves `TuzaHolds G44` for $\operatorname{Circ}(44, \{1, 11, 22\})$ with explicit valid packing of size 11 and valid hitting set of size 22.
- `MathLab.Erdos167.tuza_circulant_45_tight`: Proves `TuzaHolds G45` for $\operatorname{Circ}(45, \{1, 9, 18\})$ with explicit valid packing of size 18 and valid hitting set of size 36.

### File 2: `lean/MathLab/Erdos167Infinite.lean`
Proves an **infinite family** of connected extremal circulant graphs $\operatorname{Circ}(4k, \{1, k, 2k\})$ for **every** $k \ge 3$ ($n = 12, 16, 20, \dots, 44, 48, 52, \dots \to \infty$):
- `MathLab.Erdos167Infinite.tuza_circ4k`: Proves `TuzaHolds (circ4k k hk)` for all $k \ge 3$ ($\tau \le 2\nu$).
- `MathLab.Erdos167Infinite.tuzaCert_circ4k_tight`: Certifies exact tightness of the witness: packing size $= k$, hitting-set size $= 2k$.
- `MathLab.Erdos167Infinite.circ4k_tau_ge_2k`: Proves the matching lower bound that **every** valid triangle hitting set $H$ of $\operatorname{Circ}(4k, \{1, k, 2k\})$ satisfies $|H| \ge 2k$, establishing $\tau = 2k = 2\nu$ for all $k \ge 3$.

---

## 5. Reproducible Commands

### Rebuild & Run Exhaustive Circulant Sweep
```bash
gcc -O3 -march=native -pthread src/tuza_circulant.c -o tuza_circulant
for n in $(seq 44 55); do
  ./tuza_circulant "$n" 8 .
done
```

### Verify Extremal Circulants via Exact MILP
```bash
python3 - <<'PY'
import sys
sys.path.insert(0, "src")
from solve_exact import solve_exact_tuza
for name, n, steps in [
    ("Circ(44,{1,11,22})", 44, [1, 11, 22]),
    ("Circ(45,{1,9,18})", 45, [1, 9, 18]),
    ("Circ(48,{1,12,24})", 48, [1, 12, 24]),
    ("Circ(50,{1,10,20})", 50, [1, 10, 20]),
    ("Circ(52,{1,13,26})", 52, [1, 13, 26]),
    ("Circ(55,{1,11,22})", 55, [1, 11, 22]),
]:
    mask = sum(1 << (d - 1) for d in steps)
    nu, tau = solve_exact_tuza(n, mask)
    print(f"{name}: nu={nu}, tau={tau}, ratio={tau/nu:.4f}")
PY
```

### Verify Lean 4 Formal Proofs & Axioms
```bash
cd lean
lake build
lake env lean MathLab/Erdos167.lean
lake env lean MathLab/Erdos167Infinite.lean
```
