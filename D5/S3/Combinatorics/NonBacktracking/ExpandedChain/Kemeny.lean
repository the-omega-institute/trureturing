/- GID: D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The first-hit Kemeny average of an expanded chain is a quadratic in its lengths. -/

import D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Expansion
import Mathlib.Algebra.BigOperators.Intervals

/-! # The Kemeny constant of an expanded chain -/

open Matrix

namespace D5.S3.Combinatorics.NonBacktracking.ExpandedChain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The stationary-target average from a fixed start for a chain with uniform stationary law. -/
noncomputable def targetAverage (P : Matrix ι ι ℝ) (a : ι) : ℝ :=
  (∑ b, firstHit P b a) / (Fintype.card ι : ℝ)

/-- The uniform average over both the start and the target, as in Li–Sun–Yang (2.4). -/
noncomputable def uniformKemeny (P : Matrix ι ι ℝ) : ℝ :=
  (∑ a, targetAverage P a) / (Fintype.card ι : ℝ)

/-- The symmetric interaction of distinct core states, with zero diagonal. -/
noncomputable def interaction (Q : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  let Z := fundamental Q
  Z i i + Z j j - Z i j - Z j i

/-- The fundamental-matrix interaction is symmetric in the two darts. -/
theorem interaction_symm (Q : Matrix ι ι ℝ) (i j : ι) :
    interaction Q i j = interaction Q j i := by unfold interaction; ring

private theorem sum_lt_indicator (n s : ℕ) (hs : s ≤ n) :
    (∑ k : Fin n, if k.val < s then (1 : ℝ) else 0) = s := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < s then (1 : ℝ) else 0)]
  rw [← Finset.sum_filter]
  have h : (Finset.range n).filter (fun k => k < s) = Finset.range s := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [h]

private theorem sum_positions (n : ℕ) (hn : 0 < n) :
    (∑ k : Fin n, (k.val : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ))]
  have h : (∑ k ∈ Finset.range n, (k : ℝ)) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_mul] using congrArg (fun k : ℕ => (k : ℝ)) (Finset.sum_range_id_mul_two n)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
  linarith

private theorem sum_formula {ℓ : ι → ℕ} (Q : Matrix ι ι ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (a : State ℓ) :
    (∑ b, hitFormula Q b a) =
      (∑ i, (ℓ i : ℝ) * ((ℓ i : ℝ) - 1) / 2) +
        (∑ i, ∑ j, (ℓ i : ℝ) * ℓ j * interaction Q i j) / 2 := by
  let x : ι → ℝ := fun i => ℓ i
  let N : ℝ := totalLength ℓ
  let Z := fundamental Q
  have hN : N = ∑ i, x i := by simp [N, x, totalLength]
  have hsum :
      (∑ b, hitFormula Q b a) =
        (∑ i, x i * corePotential Q x i a.1) +
        (∑ i, x i * (x i - 1) / 2) := by
    rw [Fintype.sum_sigma]
    simp only [hitFormula, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos (i : ι) := sum_positions (ℓ i) (hℓ i)
    have hovershoot (i : ι) :
        (∑ k : Fin (ℓ i), if a.1 = i ∧ k.val < a.2.val then N else 0) =
          if a.1 = i then N * a.2.val else 0 := by
      by_cases hi : a.1 = i
      · subst i
        simp only [true_and, ite_true]
        rw [← sum_lt_indicator (ℓ a.1) a.2.val (Nat.le_of_lt a.2.isLt), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        split <;> simp
      · simp [hi]
    simp_rw [hpos, show (fun i => (ℓ i : ℝ)) = x from rfl]
    change ((∑ i, x i * corePotential Q x i a.1) +
      ∑ i, x i * (x i - 1) / 2) - (∑ i, x i * a.2.val) +
      (∑ i, ∑ k : Fin (ℓ i), if a.1 = i ∧ k.val < a.2.val then N else 0) = _
    simp_rw [hovershoot, eq_comm (a := a.1), Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_mul, ← hN]
    ring
  rw [hsum]
  have hpot :
      (∑ i, x i * corePotential Q x i a.1) =
        (∑ i, x i * (N * Z i i - (Z *ᵥ x) i)) := by
    calc
      _ = ∑ i, (x i * (N * Z i i - (Z *ᵥ x) i) +
          (x i * (Z *ᵥ x) a.1 - N * (Z a.1 i * x i))) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [corePotential]
        rw [← hN]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← hN, ← Finset.mul_sum]
        change (∑ i, x i * (N * Z i i - (Z *ᵥ x) i)) +
          (N * (Z *ᵥ x) a.1 - N * (Z *ᵥ x) a.1) = _
        ring
  have hsym :
      (∑ i, ∑ j, x i * x j * interaction Q i j) =
        2 * (∑ i, x i * (N * Z i i - (Z *ᵥ x) i)) := by
    let f : ι → ι → ℝ := fun i j => x i * (Z i i * x j - Z i j * x j)
    have hf (i : ι) : (∑ j, f i j) = x i * (N * Z i i - (Z *ᵥ x) i) := by
      simp only [f, ← Finset.mul_sum, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct]
      simp only [← hN, mul_comm N]
    calc
      _ = ∑ i, ∑ j, (f i j + f j i) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        dsimp [interaction, f, Z]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        have hswap : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
        rw [hswap]
        simp_rw [hf]
        ring
  rw [hpot]
  change _ = (∑ i, x i * (x i - 1) / 2) + _ / 2
  rw [hsym]
  ring

/-- Every start has the same stationary-target average. The ordered interaction
sum counts each unordered dart pair twice. -/
theorem expanded_target_average [Nonempty ι] {Q : Matrix ι ι ℝ}
    (hrow : Q ∈ rowStochastic ℝ ι) (hcol : Q ∈ colStochastic ℝ ι)
    (hirr : Irreducible Q) {ℓ : ι → ℕ} (hℓ : ∀ i, 0 < ℓ i) (a : State ℓ) :
    targetAverage (transition Q) a =
      ((∑ i, (ℓ i : ℝ) * ((ℓ i : ℝ) - 1) / 2) +
        (∑ i, ∑ j, (ℓ i : ℝ) * ℓ j * interaction Q i j) / 2) / totalLength ℓ := by
  unfold targetAverage
  simp_rw [(expanded_first_hit hrow hcol hirr hℓ _).2.1]
  rw [sum_formula Q hℓ a]
  simp [State, Fintype.card_sigma, totalLength]

/-- The fixed-start formula also holds for the uniform average over starts. -/
theorem expanded_uniform_kemeny [Nonempty ι] {Q : Matrix ι ι ℝ}
    (hrow : Q ∈ rowStochastic ℝ ι) (hcol : Q ∈ colStochastic ℝ ι)
    (hirr : Irreducible Q) {ℓ : ι → ℕ} (hℓ : ∀ i, 0 < ℓ i) :
    uniformKemeny (transition (ℓ := ℓ) Q) =
      ((∑ i, (ℓ i : ℝ) * ((ℓ i : ℝ) - 1) / 2) +
        (∑ i, ∑ j, (ℓ i : ℝ) * ℓ j * interaction Q i j) / 2) / totalLength ℓ := by
  have : Nonempty (State ℓ) := ⟨⟨Classical.choice ‹Nonempty ι›,
    ⟨0, hℓ (Classical.choice ‹Nonempty ι›)⟩⟩⟩
  unfold uniformKemeny
  simp_rw [expanded_target_average hrow hcol hirr hℓ, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The coefficient on an unoriented square is one plus the interaction of its two darts. -/
noncomputable def edgeSquare {E : Type*} (Q : Matrix ι ι ℝ)
    (dart : E × Fin 2 ≃ ι) (e : E) : ℝ :=
  1 + interaction Q (dart (e, 0)) (dart (e, 1))

/-- The coefficient on a pair of distinct edges is the sum of its four dart interactions. -/
noncomputable def edgePair {E : Type*} (Q : Matrix ι ι ℝ)
    (dart : E × Fin 2 ≃ ι) (e f : E) : ℝ :=
  ∑ o : Fin 2, ∑ p : Fin 2, interaction Q (dart (e, o)) (dart (f, p))

/-- The homogeneous numerator, written as half of the symmetric coefficient-matrix sum. -/
noncomputable def edgeQuadratic {E : Type*} [Fintype E] [DecidableEq E]
    (Q : Matrix ι ι ℝ) (dart : E × Fin 2 ≃ ι) (x : E → ℝ) : ℝ :=
  (∑ e, ∑ f, (if e = f then 2 * edgeSquare Q dart e else edgePair Q dart e f) *
    x e * x f) / 2

private theorem half_pair_diag {E : Type*} (Q : Matrix ι ι ℝ) (dart : E × Fin 2 ≃ ι) (e : E) :
    edgePair Q dart e e = 2 * (edgeSquare Q dart e - 1) := by
  unfold edgeSquare edgePair
  simp only [Fin.sum_univ_two, show ∀ i, interaction Q i i = 0 by
    intro i; unfold interaction; ring, zero_add, add_zero]
  rw [interaction_symm Q (dart (e, 1)) (dart (e, 0))]
  ring

omit [DecidableEq ι] in
/-- Counting both orientations gives twice the total unoriented length. -/
theorem total_length_of_pairs {E : Type*} [Fintype E]
    (dart : E × Fin 2 ≃ ι) (x : E → ℕ) :
    totalLength (fun i => x (dart.symm i).1) = 2 * ∑ e, x e := by
  unfold totalLength
  rw [← Equiv.sum_comp dart (fun i => x (dart.symm i).1), Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Fin.sum_univ_two]
  simp_rw [← two_mul, ← Finset.mul_sum]

/-- Giving each edge the same length in its two orientations turns the sum over darts
into the source quadratic, with denominator twice the total unoriented length. -/
theorem expanded_edge_quadratic [Nonempty ι] {E : Type*} [Fintype E] [DecidableEq E]
    {Q : Matrix ι ι ℝ} (hrow : Q ∈ rowStochastic ℝ ι) (hcol : Q ∈ colStochastic ℝ ι)
    (hirr : Irreducible Q) (dart : E × Fin 2 ≃ ι) (x : E → ℕ) (hx : ∀ e, 0 < x e) :
    let ℓ := fun i => x (dart.symm i).1
    uniformKemeny (transition (ℓ := ℓ) Q) + 1 / 2 =
      edgeQuadratic Q dart (fun e => x e) / (2 * ∑ e, (x e : ℝ)) := by
  dsimp only
  let ℓ : ι → ℕ := fun i => x (dart.symm i).1
  have hℓ (i : ι) : 0 < ℓ i := hx _
  rw [expanded_uniform_kemeny hrow hcol hirr hℓ]
  have reindex (f : ι → ℝ) : (∑ i, f i) = ∑ e : E, ∑ o : Fin 2, f (dart (e,o)) := by
    rw [← Fintype.sum_prod_type (fun p : E × Fin 2 => f (dart p))]
    exact (Equiv.sum_comp dart f).symm
  have hlength : (totalLength ℓ : ℝ) = 2 * ∑ e, (x e : ℝ) := by
    exact_mod_cast total_length_of_pairs dart x
  have hN : (totalLength ℓ : ℝ) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hle : ℓ i ≤ totalLength ℓ :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (ℓ j)) (Finset.mem_univ i)
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt ((hℓ i).trans_le hle))
  have hpositions : (∑ i, (ℓ i : ℝ) * ((ℓ i : ℝ) - 1) / 2) =
      (∑ e, (x e : ℝ) ^ 2) - (totalLength ℓ : ℝ) / 2 := by
    rw [reindex, hlength]
    simp only [ℓ, Equiv.symm_apply_apply, Fin.sum_univ_two]
    simp_rw [show ∀ a : ℝ, a * (a - 1) / 2 + a * (a - 1) / 2 = a ^ 2 - a from
      fun a => by ring, Finset.sum_sub_distrib]
    ring
  have hinteract : (∑ i, ∑ j, (ℓ i : ℝ) * ℓ j * interaction Q i j) =
      ∑ e, ∑ f, edgePair Q dart e f * x e * x f := by
    rw [reindex]
    apply Finset.sum_congr rfl
    intro e _
    conv_lhs => arg 2; ext o; rw [reindex]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    simp only [edgePair, Finset.sum_mul, ℓ, Equiv.symm_apply_apply]
    apply Finset.sum_congr rfl
    intro o _
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hquad : edgeQuadratic Q dart (fun e => x e) =
      (∑ e, (x e : ℝ) ^ 2) + (∑ e, ∑ f, edgePair Q dart e f * x e * x f) / 2 := by
    have hpoint (e f : E) :
        (if e = f then 2 * edgeSquare Q dart e else edgePair Q dart e f) * x e * x f =
          (if e = f then 2 * (x e : ℝ) ^ 2 else 0) + edgePair Q dart e f * x e * x f := by
      by_cases h : e = f
      · subst f
        simp only [ite_true, half_pair_diag]
        ring
      · simp [h]
    simp only [edgeQuadratic, hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← Finset.mul_sum]
    ring
  rw [← hlength, hpositions, hinteract, hquad]
  field_simp
  ring

end D5.S3.Combinatorics.NonBacktracking.ExpandedChain
