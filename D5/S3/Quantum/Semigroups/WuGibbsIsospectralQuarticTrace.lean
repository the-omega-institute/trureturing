import D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
import D5.S3.Quantum.Semigroups.WuGibbsIsospectralTraceDistance
import D5.S3.Quantum.Semigroups.WuCubicRankTwoCut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Batteries.Tactic.OpenPrivate
import OmegaBuild.Commands

/-! Sharp ordinary-trace Wu coercivity in the fourth power of trace norm on the
whole two-mode Gibbs isospectral orbit. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open _root_.Matrix (unitaryGroup)
open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace D5.S3.Quantum.Semigroups.WuGibbsIsospectralQuarticTrace

open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm traceNorm_nonneg)
open WuCubicDirectedOccupationCap (Mat frameVector frameWeight frameWeight_eq_jumpWeight
  jumpWeight evenProbability oddProbability emptyProbability fullProbability)
open WuCubicGibbsIsospectral (gibbsRoots gibbsDensity deficit deficit_eq moment moment_eq
  secondModeRotation secondModeRotation_deficit_moment deficit_eq_normalizedCubicDeficit
  relativeEntropy_eq_moment)
open WuCubicBalancedRepeatedPairs (cubicEnergy sharpCoefficient normalizedCubicDeficit_eq)
open WuCubicOccupationEntropyObstruction (traceRelativeEntropy)
open WuCubicOccupationEnvelope (spectrumOf)
open WuGibbsIsospectralTraceDistance (Occupation sigma rho occupationDeficit productRotation
  productEffect productRotation_helstrom)

open private odd_eq_one_sub_even from D5.S3.Quantum.Semigroups.WuCubicDirectedOccupationCap
open private a b e u v p q A J extra even_eq middle_even empty_nonneg full_nonneg
  even_le_one weight_nonneg gibbs_partition rotationMatrix from
    D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
open private weights oddMass endpoint_traceNorm_le WuGibbsIsospectralTraceDistance.rotation from
  D5.S3.Quantum.Semigroups.WuGibbsIsospectralTraceDistance
open private evenMinor oddMinor jumpWeight_add_swap normSq_minor_add_inner from
  D5.S3.Quantum.Semigroups.WuCubicRankTwoCut

private abbrev basis : Occupation ≃ Fin 4 := finProdFinEquiv

private theorem basis_zero : basis.symm 0 = (0, 0) := rfl
private theorem basis_one : basis.symm 1 = (0, 1) := rfl
private theorem basis_two : basis.symm 2 = (1, 0) := rfl
private theorem basis_three : basis.symm 3 = (1, 1) := rfl

/-- The same physical frame in the row and column order used by the signed CAR jumps. -/
def occupationFrame (U : unitaryGroup Occupation ℂ) : unitary Mat := by
  refine ⟨U.val.submatrix basis.symm basis.symm, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, show U.valᴴ * U.val = 1 from
      Unitary.star_mul_self_of_mem U.prop, Matrix.submatrix_one_equiv]

/-- The cubic root of the ratio of the middle to the lowest Gibbs eigenvalue. -/
def thermalRoot (T : ℝ) : ℝ := Real.exp (Real.log T / 3)

private theorem root_cubed {T : ℝ} (hT : 1 < T) : thermalRoot T ^ 3 = T := by
  unfold thermalRoot
  calc
    _ = Real.exp ((↑(3 : ℕ) : ℝ) * (Real.log T / 3)) := (Real.exp_nat_mul _ 3).symm
    _ = Real.exp (Real.log T) := congrArg Real.exp (by push_cast; ring)
    _ = T := Real.exp_log (lt_trans zero_lt_one hT)

private theorem root_gt_one {T : ℝ} (hT : 1 < T) : 1 < thermalRoot T :=
  Real.one_lt_exp_iff.mpr (div_pos (Real.log_pos hT) (by norm_num))

private abbrev B (R : ℝ) := R + R ^ 2

def quarticCoefficient (T : ℝ) : ℝ :=
  9 * A (thermalRoot T) * B (thermalRoot T) * (1 + T) ^ 2 / (64 * (T - 1) ^ 4)

def ordinaryTraceGap (T : ℝ) (U : unitaryGroup Occupation ℂ) : ℝ :=
  let h := Real.log T / 2
  cubicEnergy h (gibbsRoots (thermalRoot T)) (frameWeight (occupationFrame U)) -
    sharpCoefficient h * traceRelativeEntropy (rho T U) (sigma T)

private theorem sigma_in_frame {T : ℝ} (hT : 1 < T) :
    (sigma T).submatrix basis.symm basis.symm = gibbsDensity (thermalRoot T) := by
  have htop : ((thermalRoot T) ^ 2) ^ 3 = T ^ 2 := by
    calc
      _ = ((thermalRoot T) ^ 3) ^ 2 := by ring
      _ = _ := by rw [root_cubed hT]
  rw [sigma, Matrix.submatrix_diagonal_equiv, gibbsDensity]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> norm_num [Function.comp_def, weights, basis, gibbsRoots, spectrumOf,
    root_cubed hT, htop]

/-- The trace-distance state is the Gibbs orbit of the same unitary used in the energy. -/
theorem rho_in_frame {T : ℝ} (hT : 1 < T) (U : unitaryGroup Occupation ℂ) :
    (rho T U).submatrix basis.symm basis.symm =
      Unitary.conjStarAlgAut ℂ Mat (occupationFrame U) (gibbsDensity (thermalRoot T)) := by
  rw [rho, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  change _ = U.val.submatrix basis.symm basis.symm * gibbsDensity (thermalRoot T) *
    (U.val.submatrix basis.symm basis.symm)ᴴ
  rw [Matrix.conjTranspose_submatrix, ← sigma_in_frame hT,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

private theorem moment_in_frame {T : ℝ} (hT : 1 < T) (U : unitaryGroup Occupation ℂ) :
    moment (thermalRoot T) (occupationFrame U) = occupationDeficit T U := by
  have hodd (i : Fin 4) :
      1 - e (occupationFrame U) i = oddMass U (basis.symm i) := by
    rw [← odd_eq_one_sub_even]
    simp [oddProbability, oddMass, frameVector, occupationFrame, Matrix.submatrix_apply,
      basis_one, basis_two, Complex.normSq_eq_norm_sq]
  rw [moment_eq, root_cubed hT]
  change (T - 1) * ((1 - e (occupationFrame U) 0) + 2 * p (occupationFrame U)) +
    T * (T - 1) * ((1 - e (occupationFrame U) 3) + 2 * q (occupationFrame U)) = _
  rw [hodd 0, hodd 3, basis_zero, basis_three]
  change (T - 1) * (oddMass U (0, 0) + 2 * Complex.normSq (U.val (1, 1) (0, 0))) +
    T * (T - 1) * (oddMass U (1, 1) + 2 * Complex.normSq (U.val (0, 0) (1, 1))) = _
  simp only [occupationDeficit, Complex.normSq_eq_norm_sq]
  ring

private theorem deficit_eq_gap {T : ℝ} (hT : 1 < T) (U : unitaryGroup Occupation ℂ) :
    deficit (thermalRoot T) (occupationFrame U) =
      (4 * (1 + T) ^ 3 / 9) * ordinaryTraceGap T U := by
  let h := Real.log T / 2
  have hh : 0 < h := div_pos (Real.log_pos hT) (by norm_num)
  have hR : thermalRoot T = Real.exp (2 * h / 3) := by
    unfold thermalRoot h
    congr 1
    ring
  have hlog : 2 * h = Real.log T := by dsimp only [h]; ring
  have hent := relativeEntropy_eq_moment hR (occupationFrame U)
  rw [root_cubed hT, moment_in_frame hT, hlog,
    ← WuGibbsIsospectralTraceDistance.relativeEntropy_eq hT U] at hent
  have hD := deficit_eq_normalizedCubicDeficit hh (occupationFrame U)
  dsimp only at hD
  rw [← hR, normalizedCubicDeficit_eq hh, hent, root_cubed hT] at hD
  have hZ := gibbs_partition hR
  rw [root_cubed hT] at hZ
  have hscale : 2 * Real.exp h * (1 + T) ^ 2 * (4 * Real.cosh h / 9) =
      4 * (1 + T) ^ 3 / 9 := calc
    _ = (2 * Real.exp h * Real.cosh h) * (4 * (1 + T) ^ 2 / 9) := by ring
    _ = _ := by rw [hZ]; ring
  simpa only [ordinaryTraceGap, ← mul_assoc, hscale] using hD

/-- The signed interference is bounded by the sum of the two within-column
even-odd mass products. -/
private theorem sym_weight_ge_even_diff_sq (U : unitary Mat) (i j : Fin 4) :
    (e U i - e U j) ^ 2 ≤ frameWeight U i j + frameWeight U j i := by
  let x := frameVector U i
  let y := frameVector U j
  let z := conj (evenMinor x y) * oddMinor x y
  let P := evenProbability x * oddProbability x
  let Q := evenProbability y * oddProbability y
  have he : Complex.normSq (evenMinor x y) ≤ evenProbability x * evenProbability y := by
    have h := normSq_minor_add_inner (x 0) (x 3) (y 0) (y 3)
    exact (le_add_of_nonneg_right (Complex.normSq_nonneg _)).trans_eq h
  have ho : Complex.normSq (oddMinor x y) ≤ oddProbability x * oddProbability y := by
    have h := normSq_minor_add_inner (x 1) (x 2) (y 1) (y 2)
    exact (le_add_of_nonneg_right (Complex.normSq_nonneg _)).trans_eq h
  have he0 : 0 ≤ evenProbability x * evenProbability y :=
    mul_nonneg (add_nonneg (empty_nonneg U i) (full_nonneg U i))
      (add_nonneg (empty_nonneg U j) (full_nonneg U j))
  have hPQ : 0 ≤ P + Q := add_nonneg
    (mul_nonneg (add_nonneg (empty_nonneg U i) (full_nonneg U i))
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
    (mul_nonneg (add_nonneg (empty_nonneg U j) (full_nonneg U j))
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
  have hz : z.re ^ 2 ≤ P * Q := calc
    _ ≤ Complex.normSq z := by simpa only [pow_two] using Complex.re_sq_le_normSq z
    _ ≤ _ := by
      rw [show Complex.normSq z = Complex.normSq (evenMinor x y) *
        Complex.normSq (oddMinor x y) by simp only [z, Complex.normSq_mul, Complex.normSq_conj]]
      exact (mul_le_mul he ho (Complex.normSq_nonneg _) he0).trans_eq (by dsimp [P, Q]; ring)
  have hsq : (2 * z.re) ^ 2 ≤ (P + Q) ^ 2 := by
    nlinarith only [hz, sq_nonneg (P - Q)]
  have hcross := (abs_le_of_sq_le_sq' hsq hPQ).1
  change -(evenProbability x * oddProbability x + evenProbability y * oddProbability y) ≤
    2 * z.re at hcross
  simp only [frameWeight_eq_jumpWeight]
  change (e U i - e U j) ^ 2 ≤ jumpWeight x y + jumpWeight y x
  rw [jumpWeight_add_swap]
  change (e U i - e U j) ^ 2 ≤ e U i * oddProbability y + oddProbability x * e U j + 2 * z.re
  have hx : oddProbability x = 1 - e U i := odd_eq_one_sub_even U i
  have hy : oddProbability y = 1 - e U j := odd_eq_one_sub_even U j
  rw [hx, hy] at hcross ⊢
  change -(e U i * (1 - e U i) + e U j * (1 - e U j)) ≤ 2 * z.re at hcross
  nlinarith only [hcross]

private theorem deficit_ge_endpoint_sq (R : ℝ) (hR : 1 < R) (U : unitary Mat) :
    A R * B R * ((u U + p U) ^ 2 + R ^ 3 * (v U + q U) ^ 2) ≤ deficit R U := by
  have hR0 : 0 < R := lt_trans zero_lt_one hR
  have hp := full_nonneg U 0
  have hq := empty_nonneg U 3
  have hlo : 0 ≤ 2 - 2 * u U - p U := by
    simp only [u, p, even_eq]
    linarith only [empty_nonneg U 0, hp]
  have hhi : 0 ≤ 2 - 2 * v U - q U := by
    simp only [v, q, even_eq]
    linarith only [full_nonneg U 3, hq]
  have hmid := sym_weight_ge_even_diff_sq U 1 2
  have hmid' : 0 ≤ frameWeight U 1 2 + frameWeight U 2 1 - (e U 1 - e U 2) ^ 2 / 2 := by
    linarith only [hmid, sq_nonneg (e U 1 - e U 2)]
  have hJ : J R - A R = A R * (R ^ 3 + B R) := by unfold J A B; ring
  have hJT : J R - A R * R ^ 3 = A R * (1 + B R) := by unfold J A B; ring
  have hsum : (u U + v U) ^ 2 = (e U 1 + e U 2) ^ 2 := by rw [middle_even U]
  suffices h :
      deficit R U - A R * B R * ((u U + p U) ^ 2 + R ^ 3 * (v U + q U) ^ 2) =
        A R * R ^ 3 * ((u U - v U) ^ 2 / 2 + frameWeight U 0 3 +
          (frameWeight U 1 2 + frameWeight U 2 1 - (e U 1 - e U 2) ^ 2 / 2)) +
        A R * B R * (p U * (2 - 2 * u U - p U) +
          R ^ 3 * (q U * (2 - 2 * v U - q U))) + extra R * frameWeight U 3 0 by
    apply sub_nonneg.mp
    rw [h]
    have h₁ := weight_nonneg U 0 3
    have h₂ := weight_nonneg U 3 0
    have h₃ := mul_nonneg hp hlo
    have h₄ := mul_nonneg hq hhi
    positivity
  rw [deficit_eq R hR, hJ, hJT]
  simp only [B]
  linear_combination (A R * R ^ 3 / 2) * hsum

private theorem weighted_sq_le {T : ℝ} (hT : 0 ≤ T) (x y : ℝ) :
    (x + T * y) ^ 2 ≤ (1 + T) * (x ^ 2 + T * y ^ 2) := by
  nlinarith only [mul_nonneg hT (sq_nonneg (x - y))]

private theorem endpoint_traceNorm_pow_four {T : ℝ} (hT : 1 < T)
    (U : unitaryGroup Occupation ℂ) :
    traceNorm (rho T U - sigma T) ^ 4 ≤
      (2 * (T - 1) / (1 + T) ^ 2) ^ 4 * ((1 + T) ^ 3 *
        ((u (occupationFrame U) + p (occupationFrame U)) ^ 2 +
          T * (v (occupationFrame U) + q (occupationFrame U)) ^ 2)) := by
  let V := occupationFrame U
  let low := u V + p V
  let high := v V + q V
  have hl : low = 1 - ‖U.val (0, 0) (0, 0)‖ ^ 2 := by
    change 1 - (a V 0 + b V 0) + b V 0 = _
    rw [show a V 0 = ‖U.val (0, 0) (0, 0)‖ ^ 2 by exact Complex.normSq_eq_norm_sq _]
    ring
  have hh : high = 1 - ‖U.val (1, 1) (1, 1)‖ ^ 2 := by
    change 1 - (a V 3 + b V 3) + a V 3 = _
    rw [show b V 3 = ‖U.val (1, 1) (1, 1)‖ ^ 2 by exact Complex.normSq_eq_norm_sq _]
    ring
  let x := Real.sqrt low
  let y := Real.sqrt high
  have hx : x ^ 2 = low := Real.sq_sqrt
    (add_nonneg (sub_nonneg.mpr (even_le_one V 0)) (full_nonneg V 0))
  have hy : y ^ 2 = high := Real.sq_sqrt
    (add_nonneg (sub_nonneg.mpr (even_le_one V 3)) (empty_nonneg V 3))
  have hT0 : 0 ≤ T := (lt_trans zero_lt_one hT).le
  have hxy : (x + T * y) ^ 4 ≤ (1 + T) ^ 3 * (low ^ 2 + T * high ^ 2) := calc
    _ = ((x + T * y) ^ 2) ^ 2 := by ring
    _ ≤ ((1 + T) * (x ^ 2 + T * y ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (weighted_sq_le hT0 x y) 2
    _ = (1 + T) ^ 2 * (x ^ 2 + T * y ^ 2) ^ 2 := by ring
    _ ≤ (1 + T) ^ 2 * ((1 + T) * ((x ^ 2) ^ 2 + T * (y ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (weighted_sq_le hT0 (x ^ 2) (y ^ 2)) (sq_nonneg _)
    _ = _ := by rw [hx, hy]; ring
  have hn := endpoint_traceNorm_le hT U
  rw [← hl, ← hh] at hn
  refine (pow_le_pow_left₀ (traceNorm_nonneg _) hn 4).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hxy (by positivity)

/-- The sharp fourth-power lower bound for every complex physical unitary. -/
theorem ordinaryTrace_ge_traceNorm_pow_four {T : ℝ} (hT : 1 < T)
    (U : unitaryGroup Occupation ℂ) :
    quarticCoefficient T * traceNorm (rho T U - sigma T) ^ 4 ≤ ordinaryTraceGap T U := by
  have hr := root_gt_one hT
  have hR0 : 0 < thermalRoot T := lt_trans zero_lt_one hr
  have hT0 : 0 < T := lt_trans zero_lt_one hT
  have hsum : 0 < 1 + T := by positivity
  have hdiff := sub_pos.mpr hT
  have hscale : 0 < 4 * (1 + T) ^ 3 / 9 := by positivity
  have hc : 0 ≤ quarticCoefficient T := by unfold quarticCoefficient A B; positivity
  let V := occupationFrame U
  let M := (u V + p V) ^ 2 + T * (v V + q V) ^ 2
  have h := deficit_ge_endpoint_sq (thermalRoot T) hr V
  rw [root_cubed hT] at h
  apply (mul_le_mul_iff_right₀ hscale).mp
  rw [← deficit_eq_gap hT U]
  calc
    _ ≤ (4 * (1 + T) ^ 3 / 9) *
        (quarticCoefficient T * ((2 * (T - 1) / (1 + T) ^ 2) ^ 4 * ((1 + T) ^ 3 * M))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (endpoint_traceNorm_pow_four hT U) hc)
        hscale.le
    _ = A (thermalRoot T) * B (thermalRoot T) * M := by
      unfold quarticCoefficient
      field_simp [hsum.ne', hdiff.ne']
      ring
    _ ≤ _ := h

private theorem rotation_in_frame (θ c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hc : Real.cos θ = c) (hs : Real.sin θ = s) :
    occupationFrame (productRotation c s hcs) = secondModeRotation θ := by
  apply Subtype.ext
  change ((1 : WuGibbsIsospectralTraceDistance.Qubit) ⊗ₖ
    WuGibbsIsospectralTraceDistance.rotation c s).submatrix basis.symm basis.symm =
    rotationMatrix (Real.cos θ) (Real.sin θ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      WuGibbsIsospectralTraceDistance.rotation, rotationMatrix, basis_zero, basis_one, basis_two,
      basis_three, hc, hs, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Equality and the maximizing binary effect hold for the same product rotations. -/
theorem productRotation_attains {T : ℝ} (hT : 1 < T) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 ≤ s) :
    let U := productRotation c s hcs
    let Δ := rho T U - sigma T
    let E := productEffect c s
    ordinaryTraceGap T U = quarticCoefficient T * traceNorm Δ ^ 4 ∧
      E.PosSemidef ∧ (1 - E).PosSemidef ∧
      IsGreatest {b : ℝ | ∃ F : WuGibbsIsospectralTraceDistance.Mat,
        F.PosSemidef ∧ (1 - F).PosSemidef ∧ b = (F * Δ).trace.re}
        ((T - 1) / (1 + T) * s) ∧
      (E * Δ).trace.re = (T - 1) / (1 + T) * s ∧
      traceNorm Δ = 2 * ((T - 1) / (1 + T) * s) := by
  let U := productRotation c s hcs
  let Δ := rho T U - sigma T
  have hhel := productRotation_helstrom hT c s hcs hs
  change ordinaryTraceGap T U = quarticCoefficient T * traceNorm Δ ^ 4 ∧ _
  refine ⟨?_, hhel⟩
  let θ := Real.arccos c
  have hc : -1 ≤ c ∧ c ≤ 1 :=
    abs_le_of_sq_le_sq' (by nlinarith only [hcs, sq_nonneg s]) (by norm_num)
  have hcos : Real.cos θ = c := Real.cos_arccos hc.1 hc.2
  have hsin : Real.sin θ = s := by
    rw [show θ = Real.arccos c from rfl, Real.sin_arccos,
      show 1 - c ^ 2 = s ^ 2 by linarith only [hcs], Real.sqrt_sq hs]
  have hrot := rotation_in_frame θ c s hcs hcos hsin
  have hD := deficit_eq_gap hT U
  change deficit (thermalRoot T) (occupationFrame (productRotation c s hcs)) = _ at hD
  rw [hrot, (secondModeRotation_deficit_moment _ (root_gt_one hT) θ).1, hsin, root_cubed hT] at hD
  have hn := hhel.2.2.2.2
  change traceNorm Δ = _ at hn
  rw [hn]
  have hsum : 0 < 1 + T := by linarith
  have hdiff := sub_pos.mpr hT
  have hscale : (4 * (1 + T) ^ 3 / 9 : ℝ) ≠ 0 := by positivity
  apply (mul_right_inj' hscale).mp
  rw [← hD]
  unfold quarticCoefficient B
  field_simp [hsum.ne', hdiff.ne']
  ring

/-- A nonzero product rotation forces the coefficient for the entire orbit. -/
theorem sharp_quartic_coefficient {T : ℝ} (hT : 1 < T) :
    IsGreatest {k : ℝ | ∀ U : unitaryGroup Occupation ℂ,
      k * traceNorm (rho T U - sigma T) ^ 4 ≤ ordinaryTraceGap T U}
      (quarticCoefficient T) := by
  refine ⟨ordinaryTrace_ge_traceNorm_pow_four hT, ?_⟩
  intro k hk
  have hcs : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 := by norm_num
  let U := productRotation 0 1 hcs
  have hatt := productRotation_attains hT 0 1 hcs (by norm_num)
  have he := hatt.1
  have hn := hatt.2.2.2.2.2
  change ordinaryTraceGap T U = quarticCoefficient T * traceNorm (rho T U - sigma T) ^ 4 at he
  change traceNorm (rho T U - sigma T) = 2 * ((T - 1) / (1 + T) * 1) at hn
  have hp : 0 < traceNorm (rho T U - sigma T) ^ 4 := by
    rw [hn]
    have hdiff := sub_pos.mpr hT
    have hsum : 0 < 1 + T := by linarith
    positivity
  have hb := hk U
  rw [he] at hb
  exact le_of_mul_le_mul_right hb hp

/-- info: 'D5.S3.Quantum.Semigroups.WuGibbsIsospectralQuarticTrace.rho_in_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rho_in_frame

/-- info: 'D5.S3.Quantum.Semigroups.WuGibbsIsospectralQuarticTrace.ordinaryTrace_ge_traceNorm_pow_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinaryTrace_ge_traceNorm_pow_four

/-- info: 'D5.S3.Quantum.Semigroups.WuGibbsIsospectralQuarticTrace.productRotation_attains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms productRotation_attains

/-- info: 'D5.S3.Quantum.Semigroups.WuGibbsIsospectralQuarticTrace.sharp_quartic_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_quartic_coefficient

end D5.S3.Quantum.Semigroups.WuGibbsIsospectralQuarticTrace
