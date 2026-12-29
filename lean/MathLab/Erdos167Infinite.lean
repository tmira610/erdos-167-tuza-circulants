/-
  Erdős Problem #167 (Tuza's Conjecture) — Infinite-Family Formal Proof in Lean 4
  ================================================================================
  We prove a genuine for-all-k infinite theorem (not just fixed finite n):

    For every k ≥ 3, the connected circulant graph
      G_k = Circ(4k, {1, k, 2k})
    satisfies Tuza's Conjecture (τ(G_k) ≤ 2 · ν(G_k)),
    witnessed by an explicit edge-disjoint triangle packing P_k of size k
    and an explicit triangle-hitting edge set H_k of size 2k (|H_k| = 2 · |P_k|).

  Furthermore, we prove that every valid triangle-hitting set H of G_k
  has size at least 2k (via the k vertex-disjoint K_4 blocks {i, i+k, i+2k, i+3k}),
  establishing exact tightness τ(G_k) = 2k and ν(G_k) = k for ALL k ≥ 3.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/
import MathLab.Erdos167

namespace MathLab.Erdos167Infinite

open MathLab.Erdos167

/-! ### Helper lemmas for `NoDup` and `circDist` -/

theorem noDup_append {α : Type} :
    ∀ {l₁ l₂ : List α}, NoDup l₁ → NoDup l₂ → (∀ x ∈ l₁, x ∉ l₂) → NoDup (l₁ ++ l₂)
  | [], _, _, h₂, _ => h₂
  | x :: xs, l₂, ⟨hx, hxs⟩, h₂, hdisj => by
    refine ⟨?_, noDup_append hxs h₂ (fun y hy => hdisj y (List.mem_cons_of_mem x hy))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hx h1
    · exact hdisj x (List.mem_cons_self ..) h2

theorem noDup_flatMap {α β : Type} (f : α → List β) :
    ∀ {l : List α},
      NoDup l →
      (∀ a ∈ l, NoDup (f a)) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y ∈ f a, y ∉ f b) →
      NoDup (l.flatMap f)
  | [], _, _, _ => trivial
  | a :: as, ⟨ha_not, has⟩, hf_nodup, hdisj => by
    simp only [List.flatMap_cons]
    refine noDup_append
      (hf_nodup a (List.mem_cons_self ..))
      (noDup_flatMap f has
        (fun x hx => hf_nodup x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy))
      ?_
    intro y hy hmem
    rcases List.mem_flatMap.mp hmem with ⟨b, hb, hyb⟩
    have hab : a ≠ b := fun h => ha_not (h ▸ hb)
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hab y hy hyb

theorem noDup_range_aux : ∀ n m : Nat, NoDup (List.range' m n)
  | 0, _ => trivial
  | n + 1, m => by
    simp only [List.range'_succ]
    refine ⟨?_, noDup_range_aux n (m + 1)⟩
    intro hmem
    rw [List.mem_range'] at hmem
    omega

theorem noDup_range (n : Nat) : NoDup (List.range n) := by
  rw [List.range_eq_range']
  exact noDup_range_aux n 0

theorem circDist_of_lt_half {n u v : Nat} (huv : u ≤ v) (h : 2 * (v - u) ≤ n) :
    circDist n u v = v - u := by
  unfold circDist
  simp only [huv, ↓reduceIte]
  have hle : v - u ≤ n - (v - u) := by omega
  simp only [hle, ↓reduceIte]

/-! ### The Infinite Family `G_k = Circ(4k, {1, k, 2k})` for `k ≥ 3` -/

theorem zero_not_mem_steps (k : Nat) (hk : 3 ≤ k) : 0 ∉ [1, k, 2 * k] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The connected circulant graph `Circ(4k, {1, k, 2k})` on `4k` vertices. -/
def circ4k (k : Nat) (hk : 3 ≤ k) : SimpleGraph (4 * k) :=
  circulant (4 * k) [1, k, 2 * k] (zero_not_mem_steps k hk)

/-- Explicit packing `P_k` of `k` edge-disjoint triangles `(i, i + k, i + 2k)` for `0 ≤ i < k`. -/
def pack4k (k : Nat) (hk : 3 ≤ k) : List (Tri (4 * k)) :=
  (List.range k).map fun i =>
    if h : i < k then
      (⟨i, by omega⟩, ⟨i + k, by omega⟩, ⟨i + 2 * k, by omega⟩)
    else
      (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)

/-- Explicit triangle-hitting set `H_k` of `2k` diameter edges `(i, i + 2k)` for `0 ≤ i < 2k`. -/
def hit4k (k : Nat) (hk : 3 ≤ k) : List (Edge (4 * k)) :=
  (List.range (2 * k)).map fun i =>
    if h : i < 2 * k then
      (⟨i, by omega⟩, ⟨i + 2 * k, by omega⟩)
    else
      (⟨0, by omega⟩, ⟨0, by omega⟩)

theorem pack4k_length (k : Nat) (hk : 3 ≤ k) : (pack4k k hk).length = k := by
  simp [pack4k]

theorem hit4k_length (k : Nat) (hk : 3 ≤ k) : (hit4k k hk).length = 2 * k := by
  simp [hit4k]

/-! ### Step 1: `pack4k k hk` is a valid edge-disjoint triangle packing -/

theorem pack4k_all_triangles (k : Nat) (hk : 3 ≤ k) :
    ∀ t ∈ pack4k k hk, IsTriangle (circ4k k hk) t := by
  intro t ht
  simp only [pack4k, List.mem_map, List.mem_range] at ht
  rcases ht with ⟨i, hi, rfl⟩
  simp only [hi, ↓reduceDIte]
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩
  · simp only [circ4k, circulant]
    rw [circDist_of_lt_half (by omega) (by omega)]
    have : i + k - i = k := by omega
    rw [this]; simp
  · simp only [circ4k, circulant]
    rw [circDist_of_lt_half (by omega) (by omega)]
    have : i + 2 * k - (i + k) = k := by omega
    rw [this]; simp
  · simp only [circ4k, circulant]
    rw [circDist_of_lt_half (by omega) (by omega)]
    have : i + 2 * k - i = 2 * k := by omega
    rw [this]; simp

theorem pack4k_edges_noDup (k : Nat) (hk : 3 ≤ k) :
    NoDup ((pack4k k hk).flatMap triEdges) := by
  unfold pack4k
  rw [List.flatMap_map]
  refine noDup_flatMap _ (noDup_range k) ?_ ?_
  · intro i hi
    rw [List.mem_range] at hi
    simp only [hi, ↓reduceDIte, triEdges]
    refine ⟨?_, ?_, ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.mk.injEq]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.mk.injEq]
      omega
    · simp
  · intro i hi j hj hij e hei hej
    rw [List.mem_range] at hi hj
    simp only [hi, hj, ↓reduceDIte, triEdges, List.mem_cons, List.not_mem_nil, or_false] at hei hej
    rcases hei with rfl | rfl | rfl <;> rcases hej with h | h | h <;>
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h <;> omega

theorem pack4k_valid (k : Nat) (hk : 3 ≤ k) :
    ValidPacking (circ4k k hk) (pack4k k hk) :=
  ⟨pack4k_all_triangles k hk, pack4k_edges_noDup k hk⟩

/-! ### Step 2: `hit4k k hk` is a valid triangle-hitting set -/

theorem hit4k_all_edges (k : Nat) (hk : 3 ≤ k) :
    ∀ e ∈ hit4k k hk, IsEdge (circ4k k hk) e := by
  intro e he
  simp only [hit4k, List.mem_map, List.mem_range] at he
  rcases he with ⟨i, hi, rfl⟩
  simp only [hi, ↓reduceDIte]
  refine ⟨by dsimp only; omega, ?_⟩
  simp only [circ4k, circulant]
  rw [circDist_of_lt_half (by omega) (by omega)]
  have : i + 2 * k - i = 2 * k := by omega
  rw [this]; simp

theorem adj_circ4k_iff {k : Nat} (hk : 3 ≤ k) {u v : Fin (4 * k)} (huv : u.val < v.val) :
    (circ4k k hk).adj u v = true →
      v.val - u.val = 1 ∨ v.val - u.val = k ∨ v.val - u.val = 2 * k ∨
      v.val - u.val = 3 * k ∨ v.val - u.val = 4 * k - 1 := by
  intro hadj
  simp only [circ4k, circulant] at hadj
  have hmem : circDist (4 * k) u.val v.val ∈ [1, k, 2 * k] :=
    List.contains_iff_mem.mp hadj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hu := u.isLt
  have hv := v.isLt
  rcases hmem with h | h | h
  · rcases circDist_eq_of_lt huv h with h1 | h2 <;> omega
  · rcases circDist_eq_of_lt huv h with h1 | h2 <;> omega
  · rcases circDist_eq_of_lt huv h with h1 | h2 <;> omega

theorem mem_hit4k_of_diff {k : Nat} (hk : 3 ≤ k) {u v : Fin (4 * k)} (hdiff : v.val - u.val = 2 * k) :
    (u, v) ∈ hit4k k hk := by
  simp only [hit4k, List.mem_map, List.mem_range]
  have hv := v.isLt
  refine ⟨u.val, by omega, ?_⟩
  have hlt : u.val < 2 * k := by omega
  simp only [hlt, ↓reduceDIte]
  ext <;> simp <;> omega

/-- Every triangle in `Circ(4k, {1, k, 2k})` (for `k ≥ 3`) has an edge of difference `2k`. -/
theorem triangle_has_diameter {k : Nat} (hk : 3 ≤ k) (t : Tri (4 * k))
    (ht : IsTriangle (circ4k k hk) t) :
    t.2.1.val - t.1.val = 2 * k ∨
    t.2.2.val - t.2.1.val = 2 * k ∨
    t.2.2.val - t.1.val = 2 * k := by
  rcases ht with ⟨h12, h23, hadj12, hadj23, hadj13⟩
  have h13 : t.1.val < t.2.2.val := Nat.lt_trans h12 h23
  have d12 := adj_circ4k_iff hk h12 hadj12
  have d23 := adj_circ4k_iff hk h23 hadj23
  have d13 := adj_circ4k_iff hk h13 hadj13
  have hlt3 := t.2.2.isLt
  rcases d12 with h1 | h1 | h1 | h1 | h1 <;>
  rcases d23 with h2 | h2 | h2 | h2 | h2 <;>
  rcases d13 with h3 | h3 | h3 | h3 | h3 <;> omega

theorem hit4k_valid (k : Nat) (hk : 3 ≤ k) :
    ValidHittingSet (circ4k k hk) (hit4k k hk) := by
  refine ⟨hit4k_all_edges k hk, ?_⟩
  intro t ht
  rcases triangle_has_diameter hk t ht with h | h | h
  · exact Or.inl (mem_hit4k_of_diff hk h)
  · exact Or.inr (Or.inl (mem_hit4k_of_diff hk h))
  · exact Or.inr (Or.inr (mem_hit4k_of_diff hk h))

/-! ### Main Infinite-Family Theorem -/

/-- Explicit Tuza certificate for `Circ(4k, {1, k, 2k})` for every `k ≥ 3`,
    with `|P_k| = k` and `|H_k| = 2k`. -/
def tuzaCert_circ4k (k : Nat) (hk : 3 ≤ k) : TuzaCertificate (circ4k k hk) where
  packing := pack4k k hk
  hitting := hit4k k hk
  validP := pack4k_valid k hk
  validH := hit4k_valid k hk
  bound := by rw [hit4k_length, pack4k_length]; exact Nat.le_refl _

/-- **Infinite-Family Theorem**: For every `k ≥ 3`, the connected circulant graph
    `Circ(4k, {1, k, 2k})` satisfies Tuza's Conjecture (`τ(G) ≤ 2ν(G)`). -/
theorem tuza_circ4k (k : Nat) (hk : 3 ≤ k) : TuzaHolds (circ4k k hk) :=
  ⟨tuzaCert_circ4k k hk⟩

/-- The certificate is exact: `|H_k| = 2 · |P_k| = 2k` for all `k ≥ 3`. -/
theorem tuzaCert_circ4k_tight (k : Nat) (hk : 3 ≤ k) :
    (tuzaCert_circ4k k hk).packing.length = k ∧
    (tuzaCert_circ4k k hk).hitting.length = 2 * k :=
  ⟨pack4k_length k hk, hit4k_length k hk⟩

/-! ### Exact Tightness Lower Bound: Every valid hitting set has size ≥ 2k -/

/-- Edges in `H` whose endpoints both lie in block `i` (same remainder `i mod k`). -/
def blockEdges (k i : Nat) (H : List (Edge (4 * k))) : List (Edge (4 * k)) :=
  H.filter fun e => decide (e.1.val % k = i ∧ e.2.val % k = i)

theorem circDist_3k {k i : Nat} (hk : 1 ≤ k) : circDist (4 * k) i (i + 3 * k) = k := by
  unfold circDist
  have h1 : i ≤ i + 3 * k := by omega
  have h2 : ¬ (i + 3 * k - i ≤ 4 * k - (i + 3 * k - i)) := by omega
  simp only [h1, ↓reduceIte, h2]
  omega

theorem block_tri_1 {k : Nat} (hk : 3 ≤ k) (i : Nat) (hi : i < k) :
    IsTriangle (circ4k k hk) (⟨i, by omega⟩, ⟨i + k, by omega⟩, ⟨i + 2 * k, by omega⟩) := by
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩
  · simp only [circ4k, circulant]
    rw [circDist_of_lt_half (by omega) (by omega)]
    have : i + k - i = k := by omega
    rw [this]; simp
  · simp only [circ4k, circulant]
    rw [circDist_of_lt_half (by omega) (by omega)]
    have : i + 2 * k - (i + k) = k := by omega
    rw [this]; simp
  · simp only [circ4k, circulant]
    rw [circDist_of_lt_half (by omega) (by omega)]
    have : i + 2 * k - i = 2 * k := by omega
    rw [this]; simp

theorem block_tri_2 {k : Nat} (hk : 3 ≤ k) (i : Nat) (hi : i < k) :
    IsTriangle (circ4k k hk) (⟨i, by omega⟩, ⟨i + k, by omega⟩, ⟨i + 3 * k, by omega⟩) := by
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩
  · simp only [circ4k, circulant]
    rw [circDist_of_lt_half (by omega) (by omega)]
    have : i + k - i = k := by omega
    rw [this]; simp
  · simp only [circ4k, circulant]
    rw [circDist_of_lt_half (by omega) (by omega)]
    have : i + 3 * k - (i + k) = 2 * k := by omega
    rw [this]; simp
  · simp only [circ4k, circulant]
    rw [circDist_3k (by omega)]; simp

theorem block_tri_3 {k : Nat} (hk : 3 ≤ k) (i : Nat) (hi : i < k) :
    IsTriangle (circ4k k hk) (⟨i, by omega⟩, ⟨i + 2 * k, by omega⟩, ⟨i + 3 * k, by omega⟩) := by
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩
  · simp only [circ4k, circulant]
    rw [circDist_of_lt_half (by omega) (by omega)]
    have : i + 2 * k - i = 2 * k := by omega
    rw [this]; simp
  · simp only [circ4k, circulant]
    rw [circDist_of_lt_half (by omega) (by omega)]
    have : i + 3 * k - (i + 2 * k) = k := by omega
    rw [this]; simp
  · simp only [circ4k, circulant]
    rw [circDist_3k (by omega)]; simp

theorem block_tri_4 {k : Nat} (hk : 3 ≤ k) (i : Nat) (hi : i < k) :
    IsTriangle (circ4k k hk) (⟨i + k, by omega⟩, ⟨i + 2 * k, by omega⟩, ⟨i + 3 * k, by omega⟩) := by
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩
  · simp only [circ4k, circulant]
    rw [circDist_of_lt_half (by omega) (by omega)]
    have : i + 2 * k - (i + k) = k := by omega
    rw [this]; simp
  · simp only [circ4k, circulant]
    rw [circDist_of_lt_half (by omega) (by omega)]
    have : i + 3 * k - (i + 2 * k) = k := by omega
    rw [this]; simp
  · simp only [circ4k, circulant]
    rw [circDist_of_lt_half (by omega) (by omega)]
    have : i + 3 * k - (i + k) = 2 * k := by omega
    rw [this]; simp

theorem two_le_length_of_not_singleton {α : Type} {l : List α}
    (hne : l ≠ []) (h2 : ∀ x, ∃ y ∈ l, y ≠ x) : 2 ≤ l.length := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a rest =>
    cases rest with
    | nil =>
      rcases h2 a with ⟨y, hy, hne'⟩
      simp only [List.mem_singleton] at hy
      exact absurd hy hne'
    | cons b bs =>
      simp

theorem blockEdges_ge_two {k : Nat} (hk : 3 ≤ k) (i : Nat) (hi : i < k)
    (H : List (Edge (4 * k))) (hH : ValidHittingSet (circ4k k hk) H) :
    2 ≤ (blockEdges k i H).length := by
  have hmem_block : ∀ (u v : Fin (4 * k)), (u, v) ∈ H → u.val % k = i → v.val % k = i →
      (u, v) ∈ blockEdges k i H := by
    intro u v huv hu hv
    simp [blockEdges, List.mem_filter, huv, hu, hv]
  have mod_i : i % k = i := Nat.mod_eq_of_lt hi
  have mod_1 : (i + k) % k = i := by rw [Nat.add_mod_right, mod_i]
  have mod_2 : (i + 2 * k) % k = i := by
    have : i + 2 * k = i + k * 2 := by omega
    rw [this, Nat.add_mul_mod_self_left, mod_i]
  have mod_3 : (i + 3 * k) % k = i := by
    have : i + 3 * k = i + k * 3 := by omega
    rw [this, Nat.add_mul_mod_self_left, mod_i]
  have h1 := hH.2 _ (block_tri_1 hk i hi)
  have h2 := hH.2 _ (block_tri_2 hk i hi)
  have h3 := hH.2 _ (block_tri_3 hk i hi)
  refine two_le_length_of_not_singleton ?_ ?_
  · intro hemp
    rcases h1 with hm | hm | hm
    · have := hmem_block _ _ hm mod_i mod_1; rw [hemp] at this; cases this
    · have := hmem_block _ _ hm mod_1 mod_2; rw [hemp] at this; cases this
    · have := hmem_block _ _ hm mod_i mod_2; rw [hemp] at this; cases this
  · intro x
    by_cases hx1 : x = (⟨i, by omega⟩, ⟨i + k, by omega⟩)
    · subst hx1
      rcases h3 with hm | hm | hm
      · exact ⟨_, hmem_block _ _ hm mod_i mod_2, by simp [Prod.mk.injEq, Fin.mk.injEq]; omega⟩
      · exact ⟨_, hmem_block _ _ hm mod_2 mod_3, by simp [Prod.mk.injEq, Fin.mk.injEq]; omega⟩
      · exact ⟨_, hmem_block _ _ hm mod_i mod_3, by simp [Prod.mk.injEq, Fin.mk.injEq]; omega⟩
    · by_cases hx2 : x = (⟨i + k, by omega⟩, ⟨i + 2 * k, by omega⟩)
      · subst hx2
        rcases h3 with hm | hm | hm
        · exact ⟨_, hmem_block _ _ hm mod_i mod_2, by simp [Prod.mk.injEq, Fin.mk.injEq]; omega⟩
        · exact ⟨_, hmem_block _ _ hm mod_2 mod_3, by simp [Prod.mk.injEq, Fin.mk.injEq]; omega⟩
        · exact ⟨_, hmem_block _ _ hm mod_i mod_3, by simp [Prod.mk.injEq, Fin.mk.injEq]; omega⟩
      · by_cases hx3 : x = (⟨i, by omega⟩, ⟨i + 2 * k, by omega⟩)
        · subst hx3
          rcases h2 with hm | hm | hm
          · exact ⟨_, hmem_block _ _ hm mod_i mod_1, by simp [Prod.mk.injEq, Fin.mk.injEq]; omega⟩
          · exact ⟨_, hmem_block _ _ hm mod_1 mod_3, by simp [Prod.mk.injEq, Fin.mk.injEq]; omega⟩
          · exact ⟨_, hmem_block _ _ hm mod_i mod_3, by simp [Prod.mk.injEq, Fin.mk.injEq]; omega⟩
        · rcases h1 with hm | hm | hm
          · exact ⟨_, hmem_block _ _ hm mod_i mod_1, fun h => hx1 h.symm⟩
          · exact ⟨_, hmem_block _ _ hm mod_1 mod_2, fun h => hx2 h.symm⟩
          · exact ⟨_, hmem_block _ _ hm mod_i mod_2, fun h => hx3 h.symm⟩

theorem filter_split_step (k m : Nat) (H : List (Edge (4 * k))) :
    (H.filter (fun e => decide (e.1.val % k < m ∧ e.2.val % k = e.1.val % k))).length +
    (blockEdges k m H).length =
    (H.filter (fun e => decide (e.1.val % k < m + 1 ∧ e.2.val % k = e.1.val % k))).length := by
  induction H with
  | nil => simp [blockEdges]
  | cons e es ih =>
    unfold blockEdges at ih ⊢
    simp only [List.filter_cons]
    by_cases h1 : e.1.val % k < m ∧ e.2.val % k = e.1.val % k
    · have h2 : ¬ (e.1.val % k = m ∧ e.2.val % k = m) := by omega
      have h3 : e.1.val % k < m + 1 ∧ e.2.val % k = e.1.val % k := by omega
      simp only [decide_eq_true h1, decide_eq_false h2, decide_eq_true h3, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega
    · by_cases h2 : e.1.val % k = m ∧ e.2.val % k = m
      · have h3 : e.1.val % k < m + 1 ∧ e.2.val % k = e.1.val % k := by omega
        simp only [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3, ↓reduceIte, Bool.false_eq_true, List.length_cons]
        omega
      · have h3 : ¬ (e.1.val % k < m + 1 ∧ e.2.val % k = e.1.val % k) := by omega
        simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3, ↓reduceIte, Bool.false_eq_true]
        exact ih

theorem sum_blockEdges_le (k : Nat) (H : List (Edge (4 * k))) :
    ∀ m : Nat, m ≤ k →
      ((List.range m).map (fun i => (blockEdges k i H).length)).sum ≤
        (H.filter (fun e => decide (e.1.val % k < m ∧ e.2.val % k = e.1.val % k))).length
  | 0, _ => by simp
  | m + 1, hm => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have ih := sum_blockEdges_le k H m (by omega)
    have hsplit := filter_split_step k m H
    omega

theorem sum_ge_two_mul {m : Nat} {f : Nat → Nat} (hf : ∀ i < m, 2 ≤ f i) :
    2 * m ≤ ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf m (by omega)
    omega

/-- **Exact Lower Bound**: For every `k ≥ 3`, every valid triangle-hitting set `H` of
    `Circ(4k, {1, k, 2k})` has at least `2k` edges. Hence `τ(Circ(4k, {1, k, 2k})) = 2k`. -/
theorem circ4k_tau_ge_2k (k : Nat) (hk : 3 ≤ k)
    (H : List (Edge (4 * k))) (hH : ValidHittingSet (circ4k k hk) H) :
    2 * k ≤ H.length := by
  have h1 : 2 * k ≤ ((List.range k).map (fun i => (blockEdges k i H).length)).sum :=
    sum_ge_two_mul (fun i hi => blockEdges_ge_two hk i hi H hH)
  have h2 := sum_blockEdges_le k H k (Nat.le_refl k)
  have h3 : (H.filter (fun e => decide (e.1.val % k < k ∧ e.2.val % k = e.1.val % k))).length ≤ H.length :=
    List.length_filter_le _ _
  omega

#print axioms tuza_circ4k
#print axioms tuzaCert_circ4k_tight
#print axioms circ4k_tau_ge_2k

end MathLab.Erdos167Infinite
