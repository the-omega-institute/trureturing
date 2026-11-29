/- GID: D5/S3/Quantum/Semigroups/WuColdPinchingLocalization
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuColdPinchingLocalization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A temperature-uniform weighted gain from spectator pinching in Wu's cold deficit. -/

import D5.S3.Quantum.Semigroups.WuColdFullHessian
import Mathlib.Analysis.Convex.Deriv

/-! Spectator pinching in the uniform relative Gibbs neighborhood. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Matrix Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

namespace WuColdPinchingLocalization

open D5.S3.Quantum.Semigroups
open WuCubicOperatorBridge (Mat Occupation dissipator)
open WuCubicThermalBasis (e)
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence (pauliMatrix)
open WuTwoModeCliffordPluecker (jump jump_left jump_right)
open WuTwoTemperatureCubicDeficit (operatorDeficit operatorEntropy)
open WuTwoTemperatureCubicPhysicalBridge (D G GInv generator modeGenerator)
open WuUniformGibbsWeightedCubic (relativeRoot M weightedSq weightedSq_nonneg IsTransverse)
open WuColdFullHessian (deficit deficitHessian deficitHessian_variation)
open WuColdTransverseBase (transverse_base_deficit_hessian_lower_bound)
open private deficit_derivatives from D5.S3.Quantum.Semigroups.WuColdFullHessian
open private sandwich_hermitian from D5.S3.Quantum.Semigroups.WuColdLogHessianBound

private def sign (i : Occupation) : ℂ := if i.1 = 0 then 1 else -1

private def spectatorSign : Mat := diagonal sign

private theorem sign_mul_self (i : Occupation) : sign i * sign i = 1 := by
  unfold sign
  split <;> norm_num

private theorem spectatorSign_hermitian : spectatorSign.IsHermitian := by
  rw [Matrix.IsHermitian, spectatorSign, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp only [Pi.star_apply, sign]
  split <;> simp

private theorem spectatorSign_sq : spectatorSign * spectatorSign = 1 := by
  rw [spectatorSign, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext sign_mul_self)

private def spectatorUnitary : unitary Mat :=
  ⟨spectatorSign, Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, spectatorSign_hermitian.eq, spectatorSign_sq])⟩

private def conj : Mat ≃⋆ₐ[ℂ] Mat := Unitary.conjStarAlgAut ℂ Mat spectatorUnitary

private theorem conj_eq (X : Mat) : conj X = spectatorSign * X * spectatorSign := by
  simp only [conj, Unitary.conjStarAlgAut_apply, spectatorUnitary,
    Matrix.star_eq_conjTranspose, spectatorSign_hermitian.eq]

private theorem conj_apply (X : Mat) (i j : Occupation) :
    conj X i j = sign i * X i j * sign j := by
  rw [conj_eq, spectatorSign, Matrix.mul_diagonal, Matrix.diagonal_mul]

private theorem conj_diag (v : Occupation → ℂ) : conj (diagonal v) = diagonal v := by
  ext i j
  rw [conj_apply]
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    rw [mul_comm (sign i), mul_assoc, sign_mul_self, mul_one]
  · simp [Matrix.diagonal_apply_ne _ h]

private theorem conj_involutive (X : Mat) : conj (conj X) = X := by
  simp only [conj_eq]
  calc
    _ = (spectatorSign * spectatorSign) * X * (spectatorSign * spectatorSign) := by
      simp only [Matrix.mul_assoc]
    _ = X := by rw [spectatorSign_sq, one_mul, mul_one]

private theorem conj_real_smul (a : ℝ) (X : Mat) : conj (a • X) = a • conj X := by
  change conj ((a : ℂ) • X) = (a : ℂ) • conj X
  exact map_smul conj _ _

private theorem conj_hermitian {X : Mat} (hX : X.IsHermitian) : (conj X).IsHermitian :=
  hX.isSelfAdjoint.map conj

private theorem norm_conj (X : Mat) : ‖conj X‖ = ‖X‖ := by
  rw [conj_eq]
  change ‖(spectatorUnitary : Mat) * X * (spectatorUnitary : Mat)‖ = _
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

private theorem trace_conj (X : Mat) : (conj X).trace = X.trace := by
  rw [conj_eq, Matrix.trace_mul_cycle, spectatorSign_sq, one_mul]

set_option maxHeartbeats 600000 in
private theorem conj_jumps : conj (jump 0) = jump 0 ∧ conj (jump 1) = -jump 1 := by
  constructor
  · rw [jump_right]
    ext ⟨p, i⟩ ⟨q, j⟩
    rw [conj_apply]
    fin_cases p <;> fin_cases q <;>
      norm_num [sign, Matrix.kroneckerMap_apply, WuCubicThermalBasis.e,
        D5.S3.Quantum.FiniteDimensional.qubitZ, Matrix.diagonal_apply,
        pauliMatrix]
  · rw [jump_left]
    ext ⟨p, i⟩ ⟨q, j⟩
    rw [conj_apply]
    fin_cases p <;> fin_cases q <;>
      norm_num [sign, Matrix.kroneckerMap_apply, WuCubicThermalBasis.e,
        pauliMatrix, Matrix.neg_apply]

private theorem conj_dissipator (J X : Mat) :
    conj (dissipator J X) = dissipator (conj J) (conj X) := by
  simp only [dissipator, map_add, map_sub, map_mul, map_smul,
    ← Matrix.star_eq_conjTranspose, map_star]

private theorem dissipator_neg (J X : Mat) : dissipator (-J) X = dissipator J X := by
  simp [dissipator]

private theorem conj_generator (R r : ℝ) (X : Mat) :
    conj (generator R r X) = generator R r (conj X) := by
  simp only [generator, modeGenerator, map_add, map_smul, conj_dissipator,
    ← Matrix.star_eq_conjTranspose, map_star, conj_jumps.1, conj_jumps.2,
    star_neg, dissipator_neg]

private theorem conj_cfc_log (X : Mat) (hX : X.IsHermitian) :
    conj (cfc Real.log X) = cfc Real.log (conj X) :=
  conj.toStarAlgHom.map_cfc Real.log X (X.finite_real_spectrum.continuousOn _)
    conj.toStarAlgHom.toLinearMap.continuous_of_finiteDimensional hX
    (conj_hermitian hX)

private theorem conj_deficit (t : ℝ) (H : Mat) (hH : H.IsHermitian) :
    deficit t (conj H) = deficit t H := by
  let R : ℝ := 1 / t
  let A := M t (1 + H)
  have hA : A.IsHermitian := sandwich_hermitian t (Matrix.isHermitian_one.add hH)
  have hD : (D R 1).IsHermitian := by
    simp [D, Matrix.isHermitian_diagonal_iff, IsSelfAdjoint]
  have hG : conj (G R 1) = G R 1 := conj_diag _
  have hInv : conj (GInv R 1) = GInv R 1 := conj_diag _
  have hD' : conj (D R 1) = D R 1 := conj_diag _
  have hR : conj (relativeRoot t) = relativeRoot t := conj_diag _
  have hM : conj A = M t (1 + conj H) := by
    simp [A, M, hR]
  have hEnergy :
      conj (A ^ 2 * (G R 1 * generator R 1 (GInv R 1 * A * GInv R 1) * G R 1)) =
        (conj A) ^ 2 * (G R 1 * generator R 1 (GInv R 1 * conj A * GInv R 1) * G R 1) := by
    simp only [map_mul, map_pow, hG, hInv, conj_generator]
  have hEnt :
      conj (A ^ 3 * (cfc Real.log (A ^ 3) - cfc Real.log (D R 1))) =
        (conj A) ^ 3 * (cfc Real.log ((conj A) ^ 3) - cfc Real.log (D R 1)) := by
    simp only [map_mul, map_sub, conj_cfc_log _ (hA.pow 3), conj_cfc_log _ hD,
      hD', map_pow]
  change operatorDeficit R 1 (M t (1 + conj H)) = operatorDeficit R 1 A
  rw [← hM]
  unfold operatorDeficit operatorEntropy
  rw [← hEnergy, ← hEnt, ← map_pow conj A 3, trace_conj, trace_conj, trace_conj]

/-- Conditional expectation onto the two spectator occupation blocks. -/
def spectatorPinch (X : Mat) : Mat := (1 / 2 : ℝ) • (X + conj X)

private theorem pinch_fixed (X : Mat) : conj (spectatorPinch X) = spectatorPinch X := by
  simp only [spectatorPinch, conj_real_smul, map_add, conj_involutive]
  rw [add_comm]

private theorem pinch_hermitian {X : Mat} (hX : X.IsHermitian) :
    (spectatorPinch X).IsHermitian :=
  (hX.add (conj_hermitian hX)).smul (IsSelfAdjoint.all _)

private theorem pinch_norm_le (X : Mat) : ‖spectatorPinch X‖ ≤ ‖X‖ := by
  rw [spectatorPinch, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h := norm_add_le X (conj X)
  rw [norm_conj] at h
  linarith

private theorem pinch_apply_same (X : Mat) (p i j : Fin 2) :
    spectatorPinch X (p, i) (p, j) = X (p, i) (p, j) := by
  have h := sign_mul_self (p, i)
  change sign (p, i) * sign (p, j) = 1 at h
  rw [spectatorPinch, Matrix.smul_apply, Matrix.add_apply, conj_apply]
  rw [mul_comm (sign (p, i)), mul_assoc, h, mul_one]
  rw [Complex.real_smul]
  push_cast
  ring

private theorem pinch_transverse (X : Mat) : IsTransverse (X - spectatorPinch X) := by
  intro p i j
  rw [Matrix.sub_apply, pinch_apply_same, sub_self]

private theorem conj_transverse (X : Mat) :
    conj (X - spectatorPinch X) = -(X - spectatorPinch X) := by
  rw [map_sub, pinch_fixed]
  have h : (2 : ℝ) • spectatorPinch X = X + conj X := by
    rw [spectatorPinch, smul_smul]
    norm_num
  calc
    _ = (X + conj X) - X - spectatorPinch X := by abel
    _ = _ := by rw [← h, two_smul]; abel

private theorem convex_segment_gain (f : ℝ → ℝ) (k : ℝ)
    (hfirst : ∀ u ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f u)
    (hsecond : ∀ u ∈ Icc (0 : ℝ) 1, ∃ q, HasDerivAt (deriv f) q u ∧ k ≤ q)
    (hzero : deriv f 0 = 0) :
    f 0 + k / 2 ≤ f 1 := by
  let g := fun u : ℝ => f u - (k / 2) * u ^ 2
  have hgd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g (deriv f u - k * u) u := by
    refine ((hfirst u hu).hasDerivAt.sub (((hasDerivAt_id u).fun_pow 2).const_mul
      (k / 2))).congr_deriv ?_
    simp only [id_eq]
    ring
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun u => deriv f u - k * u)
      (f'' := fun u => if h : u ∈ Icc (0 : ℝ) 1 then (hsecond u h).choose - k else 0)
      (convex_Icc 0 1) (fun u hu => (hgd u hu).continuousAt.continuousWithinAt) ?_ ?_ ?_
    · intro u hu
      exact (hgd u (interior_subset hu)).hasDerivWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [dif_pos hu']
      refine HasDerivAt.hasDerivWithinAt ?_
      exact (((hsecond u hu').choose_spec.1).sub
        ((hasDerivAt_id u).const_mul k)).congr_deriv (by simp)
    · intro u hu
      rw [dif_pos (interior_subset hu)]
      exact sub_nonneg.mpr (hsecond u (interior_subset hu)).choose_spec.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h := hconv.le_slope_of_hasDerivWithinAt h0 h1 zero_lt_one (hgd 0 h0).hasDerivWithinAt
  simp [g, hzero, slope_def_field] at h
  linarith

set_option maxHeartbeats 600000 in
/-- Spectator pinching has a uniform weighted gain on the cold relative neighborhood. -/
theorem pinching_gain {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32)
    {H : Mat} (hH : H.IsHermitian) (hn : ‖H‖ ≤ 1 / 4000000) :
    deficit t (spectatorPinch H) + (9 / 10 : ℝ) * weightedSq t (H - spectatorPinch H) ≤
      deficit t H := by
  let P := spectatorPinch H
  let Y := H - P
  let f := fun u : ℝ => deficit t (P + u • Y)
  have hP : P.IsHermitian := pinch_hermitian hH
  have hY : Y.IsHermitian := hH.sub hP
  have hT : IsTransverse Y := pinch_transverse H
  have hW := weightedSq_nonneg ht.le Y
  have hcenter (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ‖P + u • Y‖ ≤ 1 / 4000000 := by
    have hp := (pinch_norm_le H).trans hn
    have heq : P + u • Y = (1 - u) • P + u • H := by
      dsimp only [Y]
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2),
      Real.norm_of_nonneg hu.1]
    calc
      _ ≤ (1-u) * (1 / 4000000) + u * (1 / 4000000) :=
        add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hu.2))
          (mul_le_mul_of_nonneg_left hn hu.1)
      _ = _ := by ring
  have hregular (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      DifferentiableAt ℝ f u ∧ HasDerivAt (deriv f) (deficitHessian t (P + u • Y) Y) u := by
    have hh := hP.add (hY.smul (IsSelfAdjoint.all u))
    have hnorm := (hcenter u hu).trans (by norm_num : (1 : ℝ) / 4000000 ≤ 1 / 16)
    have hd := deficit_derivatives ht ht32 hh hY hnorm
    let g := fun y : ℝ => deficit t (P + u • Y + y • Y)
    have hg : g = fun y : ℝ => f (y + u) := by
      funext y
      dsimp only [g, f]
      rw [add_comm y u, add_smul, add_assoc]
    have hfirst : DifferentiableAt ℝ g 0 := hd.2
    have hsecond : HasDerivAt (deriv g) (deficitHessian t (P + u • Y) Y) 0 :=
      hd.1.congr_deriv hd.1.deriv.symm
    rw [hg] at hfirst hsecond
    have hshift : deriv (fun y : ℝ => f (y + u)) = (fun y => deriv f (y + u)) :=
      funext (deriv_comp_add_const f u)
    rw [hshift] at hsecond
    have hf₁ := (show DifferentiableAt ℝ (fun y : ℝ => f (y + u)) (u + -u) by
      simpa only [add_neg_cancel] using hfirst).hasDerivAt.comp_add_const u (-u)
    rw [← show u + -u = 0 by ring] at hsecond
    have hf₂ := hsecond.comp_add_const u (-u)
    exact ⟨by simpa only [add_assoc, neg_add_cancel, add_zero] using hf₁.differentiableAt,
      by simpa only [add_assoc, neg_add_cancel, add_zero] using hf₂⟩
  have hzero : deriv f 0 = 0 := by
    have heven : (fun u : ℝ => f (-u)) = f := by
      funext u
      have h := conj_deficit t (P + u • Y) (hP.add (hY.smul (IsSelfAdjoint.all u)))
      rwa [map_add, pinch_fixed, conj_real_smul, conj_transverse, smul_neg, ← neg_smul] at h
    have h := deriv_comp_neg (f := f) (x := (0 : ℝ))
    rw [heven, neg_zero] at h
    linarith
  have hbase : (9 / 4 : ℝ) * weightedSq t Y ≤ deficitHessian t 0 Y := by
    simpa only [deficitHessian, deficit, zero_add] using
      transverse_base_deficit_hessian_lower_bound ht ht32 hY hT
  have hbound (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      (9 / 5 : ℝ) * weightedSq t Y ≤ deficitHessian t (P + u • Y) Y := by
    have hn' := hcenter u hu
    have hb := deficitHessian_variation ht ht32 (hP.add (hY.smul (IsSelfAdjoint.all u))) hY
      (hn'.trans (by norm_num : (1 : ℝ) / 4000000 ≤ 1 / 16))
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn' (by norm_num : (0 : ℝ) ≤ 1799952)) hW
    have he := (abs_le.mp hb).1
    linarith
  have h := convex_segment_gain f ((9 / 5 : ℝ) * weightedSq t Y)
    (fun u hu => (hregular u hu).1)
    (fun u hu => ⟨_, (hregular u hu).2, hbound u hu⟩) hzero
  dsimp only [f] at h
  rw [zero_smul, add_zero, one_smul, show P + Y = H by dsimp [Y]; abel] at h
  linarith

end WuColdPinchingLocalization
