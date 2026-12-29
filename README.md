# Erdős Problem #167 (Tuza's Conjecture): circulant verification and Lean 4 proofs

This repository contains computational checks and Lean 4 proofs related to **Tuza's Conjecture** ([Erdős Problem #167](https://www.erdosproblems.com/167)). It does **not** settle the conjecture for every graph.

## Plain-English summary

Draw dots and connect some of them with lines. A triangle is three dots all joined to each other. Tuza's Conjecture says: if the largest collection of triangles that share no lines has size `ν`, then you can always destroy every triangle by deleting at most `2ν` lines.

We checked that statement for every circular (circulant) network on 44 through 55 dots, searched a large collection of non-circular networks, and machine-checked proofs for a few extremal circular examples, including one infinite family. No counterexample turned up. The conjecture remains open in general.

## What was checked

### Circulant sweep, `n = 44..55`

The C solver `src/tuza_circulant.c` enumerates circulant graphs `Circ(n, S)` up to the multiplier group `(Z/nZ)^× / {±1}` and checks the canonical count against Burnside's lemma. Each canonical graph is certified triangle-free, or certified by a packing/hitting argument (Stage A or Stage B) showing `τ ≤ 2ν`.

| n | floor(n/2) | \|G\| | Raw masks | Canonical graphs (Burnside OK) | Triangle-free | Stage A | Stage B | Unresolved | Runtime (8 cores) | Cumulative canonical |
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

- **40,224,324** canonical circulant graphs
- **0** unresolved cases
- **0** counterexamples

Exact MILP checks of the tight connected examples include `Circ(44, {1, 11, 22})` with `ν = 11`, `τ = 22`, and `Circ(45, {1, 9, 18})` with `ν = 18`, `τ = 36`.

### Non-circulant hunt

- **2,635,821** simulated-annealing evaluations (`src/sa_hunt.c`)
- **426** structured graphs (rook graphs, symmetric designs, glued `K4`/`K5` clusters, and related families; `src/hunt_counterexample.py`)
- **938** of the tightest candidates solved exactly by MILP
- **0** counterexamples
- Tight connected non-circulant example: the `4 × 5` rook graph, `ν = 13`, `τ = 26`

### Lean 4

The proofs use Lean `4.37.1`, with no `sorry` and no `native_decide`. The printed axiom dependencies are the standard ones: `propext`, `Classical.choice`, and `Quot.sound`.

`lean/MathLab/Erdos167.lean`

- `MathLab.Erdos167.tuza_circulant_44_tight`: `TuzaHolds` for `Circ(44, {1, 11, 22})`, with a packing of size 11 and a hitting set of size 22.
- `MathLab.Erdos167.tuza_circulant_45_tight`: `TuzaHolds` for `Circ(45, {1, 9, 18})`, with a packing of size 18 and a hitting set of size 36.

`lean/MathLab/Erdos167Infinite.lean`

- `MathLab.Erdos167Infinite.tuza_circ4k`: for every `k ≥ 3`, `Circ(4k, {1, k, 2k})` has a Tuza certificate.
- `MathLab.Erdos167Infinite.tuzaCert_circ4k_tight`: that certificate has packing size `k` and hitting-set size `2k`.
- `MathLab.Erdos167Infinite.circ4k_tau_ge_2k`: every valid triangle-hitting set of `Circ(4k, {1, k, 2k})` has size at least `2k`. Together with the explicit hitting set of size `2k`, this gives `τ = 2k`.

`TuzaHolds G` means that there is a valid edge-disjoint triangle packing `P` and a valid triangle-hitting edge set `H` with `|H| ≤ 2|P|`. That is a sufficient certificate for `τ(G) ≤ 2 ν(G)`.

## Layout

```
src/tuza_circulant.c          exhaustive circulant checker
src/sa_hunt.c                 simulated-annealing search
src/solve_exact.py            exact MILP for circulant masks
src/hunt_counterexample.py    structured non-circulant families
src/verify_extras.py          extra MILP / greedy checks
lean/                         standalone Lean 4 project
REPORT.md                     detailed report
LICENSE                       MIT
```

Default output paths in the copied sources were changed from the original workspace paths to the current directory, so the programs can be run from the repository root. The algorithms are otherwise unchanged.

## Reproduce

Requirements: `gcc` with pthread support, Python 3 with `numpy` and `scipy`, and Lean 4 via `elan` (the project pins `leanprover/lean4:v4.37.1`).

### Circulant checker

From the repository root:

```bash
gcc -O3 -march=native -pthread src/tuza_circulant.c -o tuza_circulant
./tuza_circulant 12 8 .
for n in $(seq 44 55); do
  ./tuza_circulant "$n" 8 .
done
```

The full `n = 44..55` sweep took about 1005 seconds on 8 cores in the original run. `n = 12` is a short sanity check. Each run writes `tight_n<n>.txt` and `unresolved_n<n>.txt` in the output directory and prints whether the Burnside count matched.

### Exact MILP on named circulants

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

### Non-circulant hunt

```bash
gcc -O3 -march=native -pthread src/sa_hunt.c -o sa_hunt -lm
./sa_hunt 8 sa_candidates.txt
python3 src/hunt_counterexample.py
python3 src/verify_extras.py
```

`verify_extras.py` reads `tight_n50.txt`, `tight_n51.txt`, and `tight_n52.txt`, which the circulant checker writes. Run those orders first if you want that script.

### Lean 4

```bash
cd lean
lake build
lake env lean MathLab/Erdos167.lean
lake env lean MathLab/Erdos167Infinite.lean
```

The last two commands reprint the axiom dependencies of the main theorems.

## License

MIT. See [LICENSE](LICENSE).
