/- GID: D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathWidthTwo
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathWidthTwo
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.LinearCombination, mathlib/module/Mathlib.Tactic.NormNum]
   utility: none
   digest: Width two has complete maximal identity exactly at length two or length one modulo three. -/
import D5.S3.StatisticalMechanics.Sandpiles.GaoLiStrongPathBridge
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Width two

Proposition 6.1 of Gao–Li (arXiv:2008.10079v1) on lengths at least two.
The proof uses signed integer firing vectors and works for each sink directly.
-/

open scoped BigOperators Matrix
open Finset Matrix

namespace GaoLiStrongPath

private lemma path_row {j : ℕ} (u : Fin j → ℤ) (b : Fin j) :
    ((SimpleGraph.pathGraph j).lapMatrix ℤ *ᵥ u) b =
      (if h : 0 < b.val then u b - u ⟨b.val - 1, by omega⟩ else 0) +
      (if h : b.val + 1 < j then u b - u ⟨b.val + 1, h⟩ else 0) := by
  rw [SimpleGraph.lapMatrix_mulVec_apply', path_neighbors, Finset.sum_union]
  · split_ifs <;> simp
  · split_ifs <;> simp [Fin.ext_iff]

private lemma path_row_closed {j : ℕ} (u : Fin j → ℤ) (b : Fin j) :
    ((SimpleGraph.pathGraph j).lapMatrix ℤ *ᵥ u) b =
      pathWeight b * u b - ∑ a ∈ closedPath b, u a := by
  rw [SimpleGraph.lapMatrix_mulVec_apply, pathWeight, closedPath,
    card_insert_of_notMem (by simp), sum_insert (by simp), Nat.cast_add, Nat.cast_one, SimpleGraph.degree]
  ring

/-- For a zero-sum integer vector on a path, the successive differences of a solution
are the negatives of its prefix sums. -/
private lemma path_solve {j : ℕ} (q : Fin j → ℤ) (hq : ∑ b, q b = 0) :
    ∃ u : Fin j → ℤ, ∀ b, ((SimpleGraph.pathGraph j).lapMatrix ℤ *ᵥ u) b = q b := by
  let extend (k : ℕ) : ℤ := if hk : k < j then q ⟨k, hk⟩ else 0
  let partialSum (n : ℕ) : ℤ := ∑ k ∈ range n, extend k
  let potential (n : ℕ) : ℤ := -(∑ k ∈ range n, partialSum (k + 1))
  have hpartial (n : ℕ) : partialSum (n + 1) = partialSum n + extend n := sum_range_succ _ _
  have htotal : partialSum j = 0 := by
    change (∑ k ∈ range j, extend k) = 0
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [extend] using hq
  have hpotential (n : ℕ) : potential (n + 1) = potential n - partialSum (n + 1) := by
    unfold potential
    rw [sum_range_succ]
    ring
  refine ⟨fun b => potential b.val, fun b => ?_⟩
  have hleft :
      (if h : 0 < b.val then potential b.val - potential (b.val - 1) else 0) =
        -partialSum b.val := by
    split_ifs with h
    · have he : b.val - 1 + 1 = b.val := by omega
      have hs := hpotential (b.val - 1)
      rw [he] at hs
      omega
    · have he : b.val = 0 := by omega
      simp [he, partialSum]
  have hright :
      (if h : b.val + 1 < j then potential b.val - potential (b.val + 1) else 0) =
        partialSum (b.val + 1) := by
    split_ifs with h
    · have hs := hpotential b.val
      omega
    · have he : b.val + 1 = j := by omega
      simp [he, htotal]
  rw [path_row]
  change (if h : 0 < b.val then potential b.val - potential (b.val - 1) else 0) +
    (if h : b.val + 1 < j then potential b.val - potential (b.val + 1) else 0) = q b
  rw [hleft, hright, hpartial]
  simp [extend, b.isLt]

private lemma closedPath_two (a : Fin 2) : closedPath a = univ := by
  ext b
  simp only [closedPath, mem_insert, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
    Fin.ext_iff, mem_univ, iff_true]
  have ha := a.isLt
  have hb := b.isLt
  omega

private lemma weight_two (a : Fin 2) : pathWeight a = 2 := by
  simp [pathWeight, closedPath_two]

private lemma mass_two {j : ℕ} (hj : 2 ≤ j) : mass 2 j = 8 * ((j : ℤ) - 1) := by
  rw [mass_eq (by decide : 1 ≤ 2) (by omega : 1 ≤ j)]
  push_cast
  ring

private lemma row_difference {j : ℕ} (f : Fin 2 × Fin j → ℤ) (a a' : Fin 2) (b : Fin j) :
    (laplacian 2 j *ᵥ f) (a, b) - (laplacian 2 j *ᵥ f) (a', b) =
      (2 * pathWeight b) * (f (a, b) - f (a', b)) := by
  simp only [laplacian_apply, closedPath_two, weight_two]
  ring

private def rowSign (r a : Fin 2) : ℤ := if a = r then 1 else -1

private lemma sum_rowSign (r : Fin 2) : ∑ a : Fin 2, rowSign r a = 0 := by
  fin_cases r <;> simp [Fin.sum_univ_two, rowSign]

private lemma row_decomposition {j : ℕ} (r : Fin 2) (u v : Fin j → ℤ)
    (a : Fin 2) (b : Fin j) :
    (laplacian 2 j *ᵥ fun x => u x.2 + rowSign r x.1 * v x.2) (a, b) =
      2 * (((SimpleGraph.pathGraph j).lapMatrix ℤ *ᵥ u) b +
        pathWeight b * (rowSign r a * v b)) := by
  simp only [laplacian_apply, weight_two, closedPath_two, path_row_closed]
  rw [sum_comm]
  simp only [sum_add_distrib, sum_const, ← sum_mul, sum_rowSign, zero_mul, add_zero,
    card_univ, Fintype.card_fin, two_nsmul]
  ring

/-- Width two in Conjecture 6.2, for every length in its stated domain. -/
theorem cmip_width_two {j : ℕ} (hj : 2 ≤ j) : CMIP 2 j ↔ j = 2 ∨ j % 3 = 1 := by
  constructor
  · intro h
    by_cases htwo : j = 2
    · exact Or.inl htwo
    · right
      let t : Fin j := ⟨1, by omega⟩
      obtain ⟨f, hf⟩ := (maximalIdentityAt_iff_full ((0 : Fin 2), t)).mp (h (0, t))
      have hne : ((1 : Fin 2), t) ≠ (0, t) := by
        intro he
        exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst he)
      have hdiff := row_difference f 0 1 t
      have hweight : pathWeight t = 3 := by
        rw [pathWeight_eq]
        simp [t, show 2 < j by omega]
      rw [hf, hf] at hdiff
      simp only [maximalStable_eq, weight_two, hweight, ite_eq_right hne, sub_zero,
        mass_two hj] at hdiff
      norm_num at hdiff
      have hm : (j : ℤ) % 3 = 1 := by omega
      exact_mod_cast hm
  · intro h s
    have hdiv : pathWeight s.2 ∣ 2 * ((j : ℤ) - 1) := by
      by_cases hprev : 0 < s.2.val
      · by_cases hnext : s.2.val + 1 < j
        · have hmod : j % 3 = 1 := h.resolve_left (by omega)
          rw [pathWeight_eq, ite_eq_left hprev, ite_eq_left hnext]
          exact ⟨2 * (j / 3 : ℕ), by push_cast; omega⟩
        · rw [pathWeight_eq, ite_eq_left hprev, ite_eq_right hnext]
          exact ⟨(j : ℤ) - 1, by ring⟩
      · have hnext : s.2.val + 1 < j := by omega
        rw [pathWeight_eq, ite_eq_right hprev, ite_eq_left hnext]
        exact ⟨(j : ℤ) - 1, by ring⟩
    obtain ⟨k, hk⟩ := hdiv
    let q (b : Fin j) : ℤ :=
      pathWeight b - 1 - (if b = s.2 then 2 * ((j : ℤ) - 1) else 0)
    have hq : ∑ b, q b = 0 := by
      simp only [q, sum_sub_distrib, sum_pathWeight j (by omega), sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, ite_true]
      ring
    obtain ⟨u, hu⟩ := path_solve q hq
    let v (b : Fin j) : ℤ := if b = s.2 then -k else 0
    apply (maximalIdentityAt_iff_full s).mpr
    refine ⟨fun x => u x.2 + rowSign s.1 x.1 * v x.2, ?_⟩
    rintro ⟨a, b⟩
    rw [row_decomposition, hu, maximalStable_eq, weight_two, mass_two hj]
    by_cases hb : b = s.2
    · subst b
      by_cases ha : a = s.1
      · simp [q, v, rowSign, ha]
        linear_combination 2 * hk
      · have hvs : (a, s.2) ≠ s := fun he => ha (congrArg Prod.fst he)
        simp [q, v, rowSign, ha, hvs]
        linear_combination -2 * hk
    · have hvs : (a, b) ≠ s := fun he => hb (congrArg Prod.snd he)
      simp [q, v, hb, hvs]
      ring

end GaoLiStrongPath
