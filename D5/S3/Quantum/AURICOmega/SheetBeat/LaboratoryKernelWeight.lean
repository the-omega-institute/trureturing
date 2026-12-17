/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/LaboratoryKernelWeight
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/LaboratoryKernelWeight
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Laboratory pinching and squaring give a uniform kernel weight floor. -/

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A diagonal-preserving Hermitian involution controls the mixed trace of a laboratory pinch. -/

set_option autoImplicit false
set_option warningAsError true

open Matrix Unitary
open scoped BigOperators MatrixOrder

namespace D5.S3.Quantum.AURICOmega.SheetBeat.LaboratoryKernelWeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℝ

/-- The diagonal projection in the fixed laboratory coordinate frame. -/
noncomputable def pinch (Y : Mat ι) : Mat ι := diagonal Y.diag

private lemma trace_pinch (Y : Mat ι) : (pinch Y).trace = Y.trace := by
  rw [pinch, Matrix.trace_diagonal]
  rfl

/-- Project onto the negative eigenspace of a Hermitian involution. -/
noncomputable def kernelProjector (Q : Mat ι) : Mat ι := (1 / 2 : ℝ) • (1 - Q)

/-- Retain the diagonal and scale the off-diagonal part by the retention. -/
noncomputable def lastPinch (c : ℝ) (Y : Mat ι) : Mat ι :=
  c • Y + (1 - c) • pinch Y

/-- Square the input and divide by the trace of the square. -/
noncomputable def normalizedSquare (X : Mat ι) : Mat ι :=
  (X * X).trace⁻¹ • (X * X)

private lemma trace_mul_diagonal_eq (A : Mat ι) (d : ι → ℝ) :
    (A * diagonal d).trace = (pinch A * diagonal d).trace := by
  simp [Matrix.trace, Matrix.mul_diagonal, pinch, Matrix.diag_apply]

omit [DecidableEq ι] in
/-- The trace pairing of positive semidefinite matrices is nonnegative. -/
theorem trace_mul_psd {A B : Mat ι} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  let R := CFC.sqrt A
  have hR : star R = R := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have hRR : R * R = A := by
    simpa only [pow_two] using CFC.sq_sqrt A hA.nonneg
  calc
    0 ≤ (R * B * R).trace := by
      simpa only [← Matrix.star_eq_conjTranspose, hR] using
        (hB.mul_mul_conjTranspose_same R).trace_nonneg
    _ = (A * B).trace := by rw [Matrix.trace_mul_cycle, hRR]

omit [DecidableEq ι] in
private lemma trace_square_le_sq_trace {Y : Mat ι} (hY : Y.PosSemidef) :
    (Y * Y).trace ≤ Y.trace ^ 2 := by
  classical
  let e := hY.isHermitian.eigenvalues
  let U := hY.isHermitian.eigenvectorUnitary
  let D : Mat ι := diagonal e
  have hY' : Y = conjStarAlgAut ℝ (Mat ι) U D := by
    simpa [U, D, e] using hY.isHermitian.spectral_theorem
  have trace_conj (A : Mat ι) : (conjStarAlgAut ℝ (Mat ι) U A).trace = A.trace := by
    rw [conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have hsq : (Y * Y).trace = ∑ i, e i ^ 2 := by
    rw [hY', ← map_mul, trace_conj]
    simp [D, Matrix.diagonal_mul_diagonal, pow_two]
  rw [hsq, hY', trace_conj]
  change _ ≤ (diagonal e).trace ^ 2
  rw [Matrix.trace_diagonal]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hY.eigenvalues_nonneg i

private lemma trace_square_upper {Y : Mat ι} (hY : Y.PosSemidef) :
    (Y * Y).trace ≤ (Fintype.card ι : ℝ) * (pinch Y * pinch Y).trace := by
  refine (trace_square_le_sq_trace hY).trans ?_
  simpa [Matrix.trace, pinch, Matrix.diagonal_mul_diagonal, pow_two] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := Y.diag))

omit [Fintype ι] in
private lemma pinch_psd {Y : Mat ι} (hY : Y.PosSemidef) : (pinch Y).PosSemidef :=
  Matrix.PosSemidef.diagonal fun _ => hY.diag_nonneg

private lemma kernel_mul_involution {Q : Mat ι} (hQ : Q * Q = 1) :
    kernelProjector Q * Q = -kernelProjector Q := by
  rw [kernelProjector, Matrix.smul_mul, sub_mul, one_mul, hQ, ← smul_neg, neg_sub]

theorem kernelProjector_isStarProjection {Q : Mat ι} (hQ : Q.IsHermitian)
    (hQQ : Q * Q = 1) : IsStarProjection (kernelProjector Q) := by
  rw [isStarProjection_iff']
  constructor
  · calc
      kernelProjector Q * kernelProjector Q =
          (1 / 2 : ℝ) • (kernelProjector Q + kernelProjector Q) := by
        calc
          kernelProjector Q * kernelProjector Q =
              kernelProjector Q * ((1 / 2 : ℝ) • (1 - Q)) := rfl
          _ = _ := by
            rw [Matrix.mul_smul, mul_sub, mul_one, kernel_mul_involution hQQ, sub_neg_eq_add]
      _ = _ := by module
  · have hQstar : star Q = Q := hQ.eq
    rw [kernelProjector, star_smul, star_sub, star_one, hQstar, star_trivial]

/-- A zero-diagonal involution splits the laboratory dimension evenly. -/
theorem kernelProjector_rank_two {Q : Mat ι} (hcard : Fintype.card ι = 4)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = 1) (hdiag : Q.diag = 0) :
    (kernelProjector Q).rank = 2 := by
  classical
  let K := kernelProjector Q
  have hproj := kernelProjector_isStarProjection hQ hQQ
  have hKK : K * K = K := (isStarProjection_iff'.mp hproj).1
  have hKH : K.IsHermitian := (isStarProjection_iff'.mp hproj).2
  have htrQ : Q.trace = 0 := by
    change (∑ i, Q.diag i) = 0
    rw [hdiag]
    simp
  have htrK : K.trace = 2 := by
    change (kernelProjector Q).trace = _
    rw [kernelProjector, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, htrQ, hcard]
    norm_num
  let e := hKH.eigenvalues
  let U := hKH.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ (Mat ι) U
  have hdecomp : K = F (diagonal e) := by
    simpa [F, U, e] using hKH.spectral_theorem
  have hid : diagonal e * diagonal e = diagonal e := by
    apply F.injective
    calc
      F (diagonal e * diagonal e) = F (diagonal e) * F (diagonal e) := map_mul F _ _
      _ = F (diagonal e) := by rw [← hdecomp, hKK]
  have he (i : ι) : e i = if e i ≠ 0 then 1 else 0 := by
    have hi : e i * e i = e i := by
      simpa [Matrix.diagonal_mul_diagonal] using congrArg (fun A : Mat ι => A i i) hid
    by_cases hz : e i = 0
    · simp [hz]
    · simp only [hz, ne_eq, not_false_eq_true, ite_true]
      exact (mul_eq_zero.mp (show e i * (e i - 1) = 0 by nlinarith)).resolve_left hz
        |> sub_eq_zero.mp
  change K.rank = _
  rw [hKH.rank_eq_card_non_zero_eigs]
  have ht : (∑ i, e i) = 2 := by simpa [e, hKH.trace_eq_sum_eigenvalues] using htrK
  have hsum : (∑ i, e i) = (Fintype.card {i // e i ≠ 0} : ℝ) := by
    calc
      (∑ i, e i) = ∑ i, if e i ≠ 0 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ => he i
      _ = _ := by simp [Finset.sum_ite, Fintype.card_subtype]
  change Fintype.card {i // e i ≠ 0} = 2
  exact_mod_cast hsum.symm.trans ht

/-- The projector fixes exactly the vectors annihilated by the fixed Bell operator. -/
theorem kernelProjector_mulVec_eq_self_iff {B Q : Mat ι} (hB : B.IsHermitian)
    (hBsq : B * B = (4 : ℝ) • (1 + Q)) (v : ι → ℝ) :
    kernelProjector Q *ᵥ v = v ↔ B *ᵥ v = 0 := by
  have hsquare : B * B = (8 : ℝ) • (1 - kernelProjector Q) := by
    rw [hBsq, kernelProjector]
    module
  have hzero : (B * B) *ᵥ v = 0 ↔ B *ᵥ v = 0 := by
    simpa only [hB.eq] using Matrix.conjTranspose_mul_self_mulVec_eq_zero B v
  rw [← hzero, hsquare, Matrix.smul_mulVec, smul_eq_zero,
    or_iff_right (by norm_num : (8 : ℝ) ≠ 0), Matrix.sub_mulVec, Matrix.one_mulVec,
    sub_eq_zero, eq_comm]

private lemma trace_kernel_square_diagonal {Q : Mat ι} (hdiag : Q.diag = 0)
    (d : ι → ℝ) :
    (kernelProjector Q * (diagonal d * diagonal d)).trace =
      (diagonal d * diagonal d : Mat ι).trace / 2 := by
  rw [Matrix.diagonal_mul_diagonal, kernelProjector, Matrix.smul_mul, Matrix.trace_smul,
    sub_mul, one_mul, Matrix.trace_sub, trace_mul_diagonal_eq Q]
  simp [pinch, hdiag, div_eq_mul_inv, mul_comm]

private lemma mixed_trace_nonneg {Q Y : Mat ι}
    (hQ : Q.IsHermitian) (hQQ : Q * Q = 1)
    (hLab : ∀ d : ι → ℝ, ∃ e : ι → ℝ, Q * diagonal d * Q = diagonal e)
    (hY : Y.PosSemidef) :
    0 ≤ (kernelProjector Q * (Y * pinch Y + pinch Y * Y)).trace := by
  let K := kernelProjector Q
  let D := pinch Y
  let C := Q * D * Q
  let S := D + C
  let T := D - C
  have hK := kernelProjector_isStarProjection hQ hQQ
  have hKK : K * K = K := (isStarProjection_iff'.mp hK).1
  have hKstar : Kᴴ = K := (isStarProjection_iff'.mp hK).2
  have hCQ : C * Q = Q * D := by
    change (Q * D * Q) * Q = Q * D
    rw [mul_assoc (Q * D), hQQ, mul_one]
  have hQC : Q * C = D * Q := by
    change Q * (Q * D * Q) = D * Q
    rw [← mul_assoc Q (Q * D), ← mul_assoc, hQQ, one_mul]
  have hSQ : S * Q = Q * S := by simp [S, add_mul, mul_add, hCQ, hQC, add_comm]
  have hSK : S * K = K * S := by
    simp [K, kernelProjector, mul_sub, sub_mul, hSQ]
  have hKSK : K * S * K = K * S := by
    rw [mul_assoc, hSK, ← mul_assoc, hKK]
  have hsplit : D * K + K * D = K * S * K + (1 / 2 : ℝ) • T := by
    rw [hKSK]
    simp only [K, S, T, C, kernelProjector, Matrix.mul_smul, Matrix.smul_mul,
      sub_mul, mul_sub, mul_add, one_mul, mul_one, ← mul_assoc, hQQ]
    module
  have hCpsd : C.PosSemidef := by
    simpa only [hQ.eq] using (pinch_psd hY).mul_mul_conjTranspose_same Q
  have hKYKpsd : (K * Y * K).PosSemidef := by
    simpa only [hKstar] using hY.mul_mul_conjTranspose_same K
  have hpos := trace_mul_psd hKYKpsd ((pinch_psd hY).add hCpsd)
  have hCsq : (C * C).trace = (D * D).trace := by
    have hCprod : C * C = (Q * (D * D)) * Q := by
      simp only [C, mul_assoc]
      rw [← mul_assoc Q Q, hQQ, one_mul]
    rw [hCprod, Matrix.trace_mul_cycle, hQQ, one_mul]
  obtain ⟨e, he⟩ := hLab Y.diag
  have hTD : (Y * T).trace = (D * T).trace := by
    have hT : T = diagonal (Y.diag - e) := by
      change diagonal Y.diag - C = diagonal (fun i => Y.diag i - e i)
      rw [show C = diagonal e from he, Matrix.diagonal_sub]
    rw [hT, trace_mul_diagonal_eq]
  have hTsq : (T * T).trace = 2 * (D * T).trace := by
    simp only [T, sub_mul, mul_sub, Matrix.trace_sub, hCsq]
    rw [Matrix.trace_mul_comm C D]
    ring
  have hTpos : 0 ≤ (T * T).trace := by
    have hTH : Tᴴ = T := (pinch_psd hY).isHermitian.sub hCpsd.isHermitian
    simpa only [hTH] using (Matrix.posSemidef_conjTranspose_mul_self T).trace_nonneg
  have hrot : (Y * (K * S * K)).trace = ((K * Y * K) * S).trace := by
    simp only [← mul_assoc]
    rw [Matrix.trace_mul_comm _ K]
    simp only [mul_assoc]
  change 0 ≤ (K * (Y * D + D * Y)).trace
  calc
    0 ≤ ((K * Y * K) * S).trace + (1 / 2 : ℝ) * (D * T).trace := by
      have : 0 ≤ (D * T).trace := by linarith
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) this]
    _ = (K * (Y * D + D * Y)).trace := by
      have hcycle : (K * (Y * D + D * Y)).trace = (Y * (D * K + K * D)).trace := by
        simp only [mul_add, Matrix.trace_add, ← mul_assoc]
        rw [Matrix.trace_mul_cycle K D Y, ← Matrix.trace_mul_cycle Y D K]
      rw [hcycle, hsplit]
      simp only [mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, hrot, hTD,
        smul_eq_mul]

private lemma trace_lastPinch_sq {Y : Mat ι} (c : ℝ) :
    (lastPinch c Y * lastPinch c Y).trace =
      c ^ 2 * (Y * Y).trace + (1 - c ^ 2) * (pinch Y * pinch Y).trace := by
  have hYD : (Y * pinch Y).trace = (pinch Y * pinch Y).trace :=
    trace_mul_diagonal_eq Y Y.diag
  have hDY : (pinch Y * Y).trace = (pinch Y * pinch Y).trace :=
    (Matrix.trace_mul_comm ..).trans hYD
  simp only [lastPinch, add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, hYD, hDY]
  ring

/-- The mixed term is nonnegative, so the original kernel square weight survives. -/
theorem trace_kernel_lastPinch_sq_lower {Q Y : Mat ι}
    (hQ : Q.IsHermitian) (hQQ : Q * Q = 1) (hdiag : Q.diag = 0)
    (hLab : ∀ d : ι → ℝ, ∃ e : ι → ℝ, Q * diagonal d * Q = diagonal e)
    (hY : Y.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    c ^ 2 * (kernelProjector Q * (Y * Y)).trace +
        (1 - c) ^ 2 * (pinch Y * pinch Y).trace / 2 ≤
      (kernelProjector Q * (lastPinch c Y * lastPinch c Y)).trace := by
  have hmix := mixed_trace_nonneg hQ hQQ hLab hY
  have hcross := mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hc₁)) hmix
  simp only [mul_add, Matrix.trace_add] at hcross
  have hD : (kernelProjector Q * (pinch Y * pinch Y)).trace =
      (pinch Y * pinch Y).trace / 2 := trace_kernel_square_diagonal hdiag Y.diag
  simp only [lastPinch, add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, hD]
  nlinarith only [hcross]

/-- The denominator-free four-dimensional bound includes the zero input. -/
theorem kernel_weight_unnormalized {Q Y : Mat ι} (hcard : Fintype.card ι = 4)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = 1) (hdiag : Q.diag = 0)
    (hLab : ∀ d : ι → ℝ, ∃ e : ι → ℝ, Q * diagonal d * Q = diagonal e)
    (hY : Y.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    (1 - c) ^ 2 * (lastPinch c Y * lastPinch c Y).trace ≤
      2 * (1 + 3 * c ^ 2) * (kernelProjector Q * (lastPinch c Y * lastPinch c Y)).trace := by
  have hK := kernelProjector_isStarProjection hQ hQQ
  have hKpsd : (kernelProjector Q).PosSemidef := by
    have ⟨hi, hs⟩ := isStarProjection_iff'.mp hK
    simpa only [← Matrix.star_eq_conjTranspose, hs, hi] using
      (Matrix.posSemidef_conjTranspose_mul_self (kernelProjector Q))
  have hYY : (Y * Y).PosSemidef := by simpa only [pow_two] using hY.pow 2
  have hN := trace_kernel_lastPinch_sq_lower hQ hQQ hdiag hLab hY hc hc₁
  have hN₀ := mul_nonneg (sq_nonneg c) (trace_mul_psd hKpsd hYY)
  have hN' : (1 - c) ^ 2 * (pinch Y * pinch Y).trace / 2 ≤
      (kernelProjector Q * (lastPinch c Y * lastPinch c Y)).trace := by linarith
  have hD := trace_square_upper hY
  norm_num [hcard] at hD
  have hH : (lastPinch c Y * lastPinch c Y).trace ≤
      (1 + 3 * c ^ 2) * (pinch Y * pinch Y).trace := by
    rw [trace_lastPinch_sq]
    nlinarith only [mul_le_mul_of_nonneg_left hD (sq_nonneg c)]
  calc
    _ ≤ (1 - c) ^ 2 * ((1 + 3 * c ^ 2) * (pinch Y * pinch Y).trace) :=
      mul_le_mul_of_nonneg_left hH (sq_nonneg _)
    _ = 2 * (1 + 3 * c ^ 2) * ((1 - c) ^ 2 * (pinch Y * pinch Y).trace / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN' (by positivity)

omit [DecidableEq ι] in
private lemma trace_square_ne_zero {A : Mat ι} (hA : A.IsHermitian) (hA₀ : A ≠ 0) :
    (A * A).trace ≠ 0 := by
  simpa only [hA.eq] using
    (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := A)).not.mpr hA₀

/-- The half-weight at zero retention is exact for every nonzero PSD input. -/
theorem kernel_weight_at_zero {Q Y : Mat ι} (hdiag : Q.diag = 0)
    (hY : Y.PosSemidef) (hY₀ : Y ≠ 0) :
    (kernelProjector Q * normalizedSquare (lastPinch 0 Y)).trace = 1 / 2 := by
  have hD₀ : pinch Y ≠ 0 := by
    intro h
    apply hY₀
    apply hY.trace_eq_zero_iff.mp
    rw [← trace_pinch Y, h, Matrix.trace_zero]
  have hden := trace_square_ne_zero (pinch_psd hY).isHermitian hD₀
  have hhalf : (kernelProjector Q * (pinch Y * pinch Y)).trace =
      (pinch Y * pinch Y).trace / 2 := trace_kernel_square_diagonal hdiag Y.diag
  rw [show lastPinch 0 Y = pinch Y by simp [lastPinch], normalizedSquare,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hhalf]
  rw [div_eq_mul_inv _ (2 : ℝ), ← mul_assoc, inv_mul_cancel₀ hden, one_mul, one_div]

/-- A nonzero PSD input yields a trace-one PSD square with a uniform kernel weight floor. -/
theorem kernel_weight_normalized {Q Y : Mat ι} (hcard : Fintype.card ι = 4)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = 1) (hdiag : Q.diag = 0)
    (hLab : ∀ d : ι → ℝ, ∃ e : ι → ℝ, Q * diagonal d * Q = diagonal e)
    (hY : Y.PosSemidef) (hY₀ : Y ≠ 0) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    let X := lastPinch c Y
    let Z := normalizedSquare X
    Z.PosSemidef ∧ Z.trace = 1 ∧
      (1 - c) ^ 2 / (2 * (1 + 3 * c ^ 2)) ≤ (kernelProjector Q * Z).trace := by
  intro X Z
  have hX : X.PosSemidef := (hY.smul hc).add ((pinch_psd hY).smul (sub_nonneg.mpr hc₁))
  have htrX : X.trace = Y.trace := by
    change (c • Y + (1 - c) • pinch Y).trace = Y.trace
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_pinch]
    simp only [smul_eq_mul]
    ring
  have hX₀ : X ≠ 0 := by
    intro h
    apply hY₀
    apply hY.trace_eq_zero_iff.mp
    rw [← htrX, h, Matrix.trace_zero]
  have hXX : (X * X).PosSemidef := by simpa only [pow_two] using hX.pow 2
  have hden : 0 < (X * X).trace := by
    exact lt_of_le_of_ne hXX.trace_nonneg (trace_square_ne_zero hX.isHermitian hX₀).symm
  have hcoef : 0 < 2 * (1 + 3 * c ^ 2) := by positivity
  refine ⟨hXX.smul (inv_nonneg.mpr hden.le), ?_, ?_⟩
  · simp [Z, normalizedSquare, Matrix.trace_smul, smul_eq_mul, hden.ne']
  · change _ ≤ (kernelProjector Q * ((X * X).trace⁻¹ • (X * X))).trace
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm ((X * X).trace⁻¹),
      ← div_eq_mul_inv]
    apply (le_div_iff₀ hden).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hcoef).mpr
    simpa only [mul_comm ((kernelProjector Q * (X * X)).trace)] using
      kernel_weight_unnormalized hcard hQ hQQ hdiag hLab hY hc hc₁

end D5.S3.Quantum.AURICOmega.SheetBeat.LaboratoryKernelWeight
