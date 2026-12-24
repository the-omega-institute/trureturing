/- GID: D5/S3/Quantum/PureState/UnitDiagonalHalfOptimum
   generality: G
   mirror-B: D5/B/S3/Quantum/PureState/UnitDiagonalHalfOptimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The one-half optimum, its rigidity and stability for unit-diagonal Gram matrices. -/

import D5.S3.Quantum.Matrix.CartesianVariance
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a complex matrix `C` with unit diagonal and a real vector `p` with `diagonal p ≤ C` in the
Loewner order, the mean of `p` and the mean off-diagonal entry of `C` compete for one unit. -/

set_option autoImplicit false

open _root_.Matrix Finset
open scoped BigOperators ComplexOrder
open D5.S3.Quantum.Matrix.CartesianVariance (psd_entry_bound)

namespace D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mean real part of the off-diagonal entries. For a matrix dominating a real diagonal matrix
this is the mean off-diagonal entry itself, by `offDiagonalMean_range`. -/
noncomputable def offDiagonalMean (C : Matrix ι ι ℂ) : ℝ :=
  𝔼 x ∈ (univ : Finset ι).offDiag, (C x.1 x.2).re

/-- The principal two-by-two minors of the slack matrix. -/
private theorem entry_bound {C : Matrix ι ι ℂ} {p : ι → ℝ} (h1 : ∀ i, C i i = 1)
    (hp : (C - diagonal fun i => (p i : ℂ)).PosSemidef) {i j : ι} (hij : i ≠ j) :
    ‖C i j‖ ^ 2 ≤ (1 - p i) * (1 - p j) := by
  simpa [Complex.sq_norm, Matrix.sub_apply, diagonal_apply, h1, hij] using psd_entry_bound hp i j

private theorem sum_offDiag (f : ι × ι → ℝ) :
    ∑ x ∈ univ.offDiag, f x = (∑ i, ∑ j, f (i, j)) - ∑ i, f (i, i) := by
  have h := Finset.sum_union (f := f) (Finset.disjoint_diag_offDiag (univ : Finset ι))
  rw [Finset.diag_union_offDiag, Finset.univ_product_univ, Fintype.sum_prod_type,
    Finset.sum_diag] at h
  linarith

private theorem card_offDiag_real : ((univ : Finset ι).offDiag.card : ℝ)
    = Fintype.card ι * (Fintype.card ι - 1) := by
  have := sum_offDiag (ι := ι) (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at this
  rw [this]
  ring

omit [DecidableEq ι] in
private theorem two_le_card [Nontrivial ι] : (2 : ℝ) ≤ Fintype.card ι := by
  exact_mod_cast Fintype.one_lt_card (α := ι)

/-- The mean squared deviation from any constant, together with the dispersion of `p`. -/
private theorem deviation_le [Nontrivial ι] {C : Matrix ι ι ℂ} {p : ι → ℝ}
    (h1 : ∀ i, C i i = 1) (hp : (C - diagonal fun i => (p i : ℂ)).PosSemidef) (t : ℝ) :
    𝔼 x ∈ univ.offDiag, ‖C x.1 x.2 - (t : ℂ)‖ ^ 2
        + (∑ i, (p i - 𝔼 j, p j) ^ 2) / (Fintype.card ι * (Fintype.card ι - 1))
      ≤ (1 - 𝔼 i, p i) ^ 2 - 2 * t * offDiagonalMean C + t ^ 2 := by
  have hd := two_le_card (ι := ι)
  have hm := (Fintype.card_mul_expect p).symm
  set d : ℝ := (Fintype.card ι : ℝ) with hdd
  set m : ℝ := 𝔼 i, p i
  have hN : 0 < d * (d - 1) := by nlinarith
  have hexp (z : ℂ) : ‖z - t‖ ^ 2 = ‖z‖ ^ 2 - 2 * t * z.re + t ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have hs : ∑ x ∈ univ.offDiag, ‖C x.1 x.2‖ ^ 2
      ≤ ∑ x ∈ univ.offDiag, (1 - p x.1) * (1 - p x.2) :=
    sum_le_sum fun x hx => entry_bound h1 hp (mem_offDiag.mp hx).2.2
  rw [sum_offDiag (fun x : ι × ι => (1 - p x.1) * (1 - p x.2))] at hs
  simp only [← Finset.mul_sum, ← Finset.sum_mul] at hs
  have ha : ∑ i, (1 - p i) = d * (1 - m) := by
    rw [sum_sub_distrib, hm]
    simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, ← hdd]
    ring
  have hv : ∑ i, (1 - p i) * (1 - p i) = d * (1 - m) ^ 2 + ∑ i, (p i - m) ^ 2 := by
    have (i : ι) : (1 - p i) * (1 - p i)
        = (p i - m) ^ 2 + 2 * (1 - m) * (1 - p i) - (1 - m) ^ 2 := by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul,
      card_univ, ← hdd]
    linear_combination -2 * (1 - m) * hm
  rw [ha, hv] at hs
  rw [offDiagonalMean, Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    card_offDiag_real, ← hdd]
  simp only [hexp, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul,
    card_offDiag_real]
  rw [← add_div, div_le_iff₀ hN]
  have e := div_mul_cancel₀ (∑ x ∈ (univ : Finset ι).offDiag, (C x.1 x.2).re) hN.ne'
  rw [← hdd]
  linear_combination hs + 2 * t * e

private theorem slack_mean_nonneg [Nontrivial ι] {C : Matrix ι ι ℂ} {p : ι → ℝ}
    (h1 : ∀ i, C i i = 1) (hp : (C - diagonal fun i => (p i : ℂ)).PosSemidef) :
    0 ≤ 1 - 𝔼 i, p i := by
  have hd := two_le_card (ι := ι)
  have h : 0 ≤ ∑ i, (1 - p i) := sum_nonneg fun i _ => by
    have hi := hp.diag_nonneg (i := i)
    rw [Matrix.sub_apply, h1, diagonal_apply_eq] at hi
    exact Complex.zero_le_real.mp (by push_cast; exact hi)
  rw [sum_sub_distrib, ← Fintype.card_mul_expect p] at h
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at h
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (Fintype.card ι : ℝ) * (1 - 𝔼 i, p i))
    (by linarith)

omit [DecidableEq ι] in
private theorem dispersion_nonneg [Nontrivial ι] (C : Matrix ι ι ℂ) (p : ι → ℝ) (t : ℝ) :
    0 ≤ 𝔼 x ∈ univ.offDiag, ‖C x.1 x.2 - (t : ℂ)‖ ^ 2 ∧
    0 ≤ (∑ i, (p i - 𝔼 j, p j) ^ 2) / ((Fintype.card ι : ℝ) * (Fintype.card ι - 1)) := by
  have hd := two_le_card (ι := ι)
  exact ⟨Finset.expect_nonneg fun _ _ => by positivity,
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by nlinarith)⟩

/-- The mean off-diagonal entry is real and lies between two linear functions of the mean of `p`. -/
theorem offDiagonalMean_range [Nontrivial ι] {C : Matrix ι ι ℂ} {p : ι → ℝ}
    (h1 : ∀ i, C i i = 1) (hp : (C - diagonal fun i => (p i : ℂ)).PosSemidef) :
    𝔼 x ∈ (univ : Finset ι).offDiag, C x.1 x.2 = (offDiagonalMean C : ℂ) ∧
    -(1 - 𝔼 i, p i) / (Fintype.card ι - 1) ≤ offDiagonalMean C ∧
    offDiagonalMean C ≤ 1 - 𝔼 i, p i := by
  have hd := two_le_card (ι := ι)
  have hcard := card_offDiag_real (ι := ι)
  have hN : (0 : ℝ) < Fintype.card ι * (Fintype.card ι - 1) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have hswap : ∑ x ∈ (univ : Finset ι).offDiag, (C x.1 x.2).im
        = ∑ x ∈ (univ : Finset ι).offDiag, -(C x.1 x.2).im := by
      refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
      · intro x hx; simpa [eq_comm] using hx
      · intro x hx; simpa [eq_comm] using hx
      · intro x _; rfl
      · intro x _; rfl
      · intro x hx
        have hne := (mem_offDiag.mp hx).2.2
        have h := congrArg Complex.im (hp.isHermitian.apply x.2 x.1)
        simp only [Matrix.sub_apply, diagonal_apply, hne, hne.symm, ite_false, sub_zero,
          Complex.star_def, Complex.conj_im] at h
        simp [← h]
    rw [sum_neg_distrib] at hswap
    rw [offDiagonalMean, Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
    rw [Complex.ofReal_div, Complex.ofReal_natCast]
    congr 1
    apply Complex.ext
    · simp
    · rw [Complex.im_sum, Complex.ofReal_im]
      linarith
  · have h := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg (fun _ => (1 : ℂ)))).1
    have e : (star (fun _ : ι => (1 : ℂ)) ⬝ᵥ ((C - diagonal fun i => (p i : ℂ)) *ᵥ fun _ => 1)).re
        = (∑ i, ∑ j, (C i j).re) - ∑ i, p i := by
      simp [dotProduct, mulVec, Matrix.sub_apply, diagonal_apply, sum_sub_distrib]
    have hs := sum_offDiag (fun x : ι × ι => (C x.1 x.2).re)
    simp only [h1, Complex.one_re, sum_const, nsmul_eq_mul, mul_one, card_univ] at hs
    rw [e, ← Fintype.card_mul_expect p] at h
    rw [offDiagonalMean, Finset.expect_eq_sum_div_card (s := univ.offDiag), hcard,
      div_le_div_iff₀ (by linarith) hN]
    nlinarith
  · have h := deviation_le h1 hp (offDiagonalMean C)
    obtain ⟨h2, h3⟩ := dispersion_nonneg C p (offDiagonalMean C)
    exact (abs_le_of_sq_le_sq' (by linarith) (slack_mean_nonneg h1 hp)).2

/-- The upper bound is attained exactly on the line through the identity and the all-ones matrix,
and there the whole vector `p` is constant. -/
theorem offDiagonalMean_eq_iff [Nontrivial ι] {C : Matrix ι ι ℂ} {p : ι → ℝ}
    (h1 : ∀ i, C i i = 1) (hp : (C - diagonal fun i => (p i : ℂ)).PosSemidef) :
    offDiagonalMean C = 1 - 𝔼 i, p i ↔
      C = ((𝔼 i, p i : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
          + ((1 - 𝔼 i, p i : ℝ) : ℂ) • Matrix.of (fun _ _ => 1) ∧
        ∀ i, p i = 𝔼 j, p j := by
  have hd := two_le_card (ι := ι)
  have hN : (0 : ℝ) < Fintype.card ι * (Fintype.card ι - 1) := by nlinarith
  have hne : ((univ : Finset ι).offDiag).Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ), card_offDiag_real]
    exact hN
  constructor
  · intro h
    have hq := deviation_le h1 hp (1 - 𝔼 i, p i)
    obtain ⟨h2, h3⟩ := dispersion_nonneg C p (1 - 𝔼 i, p i)
    rw [h] at hq
    have hC0 : 𝔼 x ∈ univ.offDiag, ‖C x.1 x.2 - ((1 - 𝔼 i, p i : ℝ) : ℂ)‖ ^ 2 = 0 := by
      nlinarith
    have hp0 : (∑ i, (p i - 𝔼 j, p j) ^ 2) /
        ((Fintype.card ι : ℝ) * (Fintype.card ι - 1)) = 0 := by nlinarith
    rw [Finset.expect_eq_zero_iff_of_nonneg fun _ _ => by positivity] at hC0
    rw [div_eq_zero_iff, or_iff_left hN.ne',
      sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at hp0
    refine ⟨?_, fun i => sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (hp0 i (mem_univ i)))⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [h1]
    · have h0 := hC0 (i, j) (by simp [hij])
      have h4 := sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0))
      simpa [Matrix.one_apply, hij] using h4
  · rintro ⟨hC, -⟩
    rw [offDiagonalMean, ← Finset.expect_const hne (1 - 𝔼 i, p i)]
    refine Finset.expect_congr rfl fun x hx => ?_
    have h4 := congrArg Complex.re (congrFun (congrFun hC x.1) x.2)
    simpa [Matrix.one_apply, (mem_offDiag.mp hx).2.2] using h4

/-- The smaller of the two means is at most one half. Equality holds for exactly one matrix and one
vector, and that pair is admissible with a positive semidefinite matrix. -/
theorem half_optimum [Nontrivial ι] :
    (∀ (C : Matrix ι ι ℂ) (p : ι → ℝ), (∀ i, C i i = 1) →
      (C - diagonal fun i => (p i : ℂ)).PosSemidef →
        min (𝔼 i, p i) (offDiagonalMean C) ≤ 1 / 2 ∧
        (min (𝔼 i, p i) (offDiagonalMean C) = 1 / 2 ↔
          C = (1 / 2 : ℂ) • (1 + Matrix.of (fun _ _ => 1)) ∧ ∀ i, p i = 1 / 2)) ∧
    ((1 / 2 : ℂ) • (1 + Matrix.of (fun _ _ => 1)) : Matrix ι ι ℂ).PosSemidef ∧
    (∀ i, ((1 / 2 : ℂ) • (1 + Matrix.of (fun _ _ => 1)) : Matrix ι ι ℂ) i i = 1) ∧
    (((1 / 2 : ℂ) • (1 + Matrix.of (fun _ _ => 1)) : Matrix ι ι ℂ)
      - diagonal fun _ => ((1 / 2 : ℝ) : ℂ)).PosSemidef := by
  have hJ : (Matrix.of (fun _ _ => 1) : Matrix ι ι ℂ).PosSemidef := by
    convert posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℂ)) using 1
    ext i j
    simp [vecMulVec_apply]
  have h0 : (0 : ℂ) ≤ 1 / 2 := by simp
  have hsub : ((1 / 2 : ℂ) • (1 + Matrix.of (fun _ _ => 1)) : Matrix ι ι ℂ)
      - diagonal (fun _ => ((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) • Matrix.of (fun _ _ => 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  refine ⟨fun C p h1 hp => ?_, (PosSemidef.one.add hJ).smul h0, fun i => ?_, ?_⟩
  · obtain ⟨-, -, h⟩ := offDiagonalMean_range h1 hp
    refine ⟨?_, fun e => ?_, ?_⟩
    · rcases le_total (𝔼 i, p i) (1 / 2) with g | g
      · exact (min_le_left _ _).trans g
      · exact (min_le_right _ _).trans (by linarith)
    · have a := e ▸ min_le_left (𝔼 i, p i) (offDiagonalMean C)
      have b := e ▸ min_le_right (𝔼 i, p i) (offDiagonalMean C)
      have m : 𝔼 i, p i = 1 / 2 := by linarith
      obtain ⟨hC, hpm⟩ := (offDiagonalMean_eq_iff h1 hp).mp (by linarith)
      refine ⟨?_, fun i => (hpm i).trans m⟩
      rw [hC, m, smul_add]
      norm_num
    · rintro ⟨hC, hph⟩
      have m : 𝔼 i, p i = 1 / 2 := by simp [hph]
      have hv : offDiagonalMean C = 1 - 𝔼 i, p i := by
        refine (offDiagonalMean_eq_iff h1 hp).mpr ⟨?_, fun i => (hph i).trans m.symm⟩
        rw [hC, m, smul_add]
        norm_num
      rw [hv, m]
      norm_num
  · simp
    norm_num
  · rw [hsub]
    exact hJ.smul h0

/-- Stability around every point `s I + (1 - s) J` of the edge. At `s = 1 / 2` the bound is
`2 * ε + ε ^ 2`; the dispersion of `p` is controlled at the same time. -/
theorem deviation_le_of_near_edge [Nontrivial ι] {C : Matrix ι ι ℂ} {p : ι → ℝ}
    (h1 : ∀ i, C i i = 1) (hp : (C - diagonal fun i => (p i : ℂ)).PosSemidef) {s ε : ℝ}
    (hs : s ≤ 1) (hpε : s - ε ≤ 𝔼 i, p i) (hvε : 1 - s - ε ≤ offDiagonalMean C) :
    𝔼 x ∈ univ.offDiag, ‖C x.1 x.2 - ((1 - s : ℝ) : ℂ)‖ ^ 2
        + (∑ i, (p i - 𝔼 j, p j) ^ 2) / (Fintype.card ι * (Fintype.card ι - 1))
      ≤ 4 * (1 - s) * ε + ε ^ 2 := by
  have h := deviation_le h1 hp (1 - s)
  have h2 := slack_mean_nonneg h1 hp
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hvε)]

end D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum
