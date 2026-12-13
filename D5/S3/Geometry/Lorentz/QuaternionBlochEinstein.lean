/- GID: D5/S3/Geometry/Lorentz/QuaternionBlochEinstein
   generality: I
   mirror-B: D5/B/S3/Geometry/Lorentz/QuaternionBlochEinstein
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive raw trace, the single-filter Einstein formula in fixed Pauli coordinates and transport of the fixed −k axis. -/

import D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral

open scoped Matrix Quaternion InnerProductSpace
open D5.S3.Geometry.Lorentz.QuaternionBlochCenter
open D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral
open D5.S3.Geometry.Lorentz.QuaternionBoostFactor (filter)
open D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum (blochMatrix)

namespace D5.S3.Geometry.Lorentz.QuaternionBlochEinstein

-- Vector equality and axis conjugation from R484 EinsteinProbe.lean.
theorem spinFilter_einstein (w : ℍ[ℝ]) (x : BlochVec)
    (hw : w.re = 0) (hs : Quaternion.normSq w < 1) (hx : ‖x‖ ≤ 1) :
    let u := (2 / (1 + Quaternion.normSq w) : ℝ) • xyz w
    let H := Real.sqrt (1 - ‖u‖ ^ 2)
    0 < (Matrix.trace (spinFilter w * blochMatrix 1 x * (spinFilter w)ᴴ)).re ∧
      blochFilter (spinFilter w) x =
        (1 + ⟪u, x⟫_ℝ)⁻¹ • (H • x + (1 + ⟪u, x⟫_ℝ / (1 + H)) • u) := by
  dsimp only
  have hspin : spinFilter 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [spinFilter, blochMatrix, xyz]
  have htr : 0 < (Matrix.trace (spinFilter w * blochMatrix 1 x * (spinFilter w)ᴴ)).re := by
    obtain ⟨hp, ht⟩ := outgoing_trace_gt_deficit_product_sq_div_sixteen w 0 x hw
      (by simp) hs (by simp) hx
    simpa only [hspin, mul_one] using hp.trans ht
  have hrot : rotate 1 x = x := by
    unfold rotate
    simp only [one_mul, inv_one, mul_one]
    ext i
    fin_cases i <;> rfl
  have hmap : blochFilter (spinFilter w) x = (denominator w x)⁻¹ • numerator w x := by
    have hout := outgoing_on_input w 0 x hw (by simp) (by simp) hx
      (by simpa only [hspin, mul_one] using htr)
    simpa only [mul_zero, sub_zero, add_zero, inv_one, mul_one, hspin, hrot] using hout
  refine ⟨htr, ?_⟩
  have hxyz : ‖xyz w‖ ^ 2 = Quaternion.normSq w := by
    rw [EuclideanSpace.real_norm_sq_eq, Quaternion.normSq_def', Fin.sum_univ_three]
    change w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2 =
      w.re ^ 2 + w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2
    rw [hw]
    ring
  let s := Quaternion.normSq w
  let d := ⟪xyz w, x⟫_ℝ
  let u := (2 / (1 + s) : ℝ) • xyz w
  have hS : 0 < 1 + s := by
    exact add_pos_of_pos_of_nonneg zero_lt_one Quaternion.normSq_nonneg
  have hH : 0 ≤ (1 - s) / (1 + s) := div_nonneg (sub_nonneg.mpr hs.le) hS.le
  have hroot : Real.sqrt (1 - ‖u‖ ^ 2) = (1 - s) / (1 + s) := by
    rw [← Real.sqrt_sq hH]
    congr 1
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hS.le), mul_pow, hxyz]
    change 1 - (2 / (1 + s)) ^ 2 * s = ((1 - s) / (1 + s)) ^ 2
    field_simp [hS.ne']
    ring
  have hinner : ⟪u, x⟫_ℝ = (2 / (1 + s)) * d := real_inner_smul_left ..
  have hden : denominator w x = (1 + s) * (1 + ⟪u, x⟫_ℝ) := by
    rw [denominator, hxyz, hinner]
    change 1 + s + 2 * d = (1 + s) * (1 + (2 / (1 + s)) * d)
    field_simp [hS.ne']
  have hdenPos : 0 < denominator w x := by
    have hcs := (abs_le.mp (abs_real_inner_le_norm (xyz w) x)).1
    have hl : -‖xyz w‖ ≤ d := by
      nlinarith only [hcs, mul_le_mul_of_nonneg_left hx (norm_nonneg (xyz w))]
    have hlt : ‖xyz w‖ < 1 :=
      (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [hxyz, one_pow] using hs)
    have hp : 0 < (1 - ‖xyz w‖) ^ 2 := pow_pos (sub_pos.mpr hlt) _
    unfold denominator
    change 0 < 1 + ‖xyz w‖ ^ 2 + 2 * d
    nlinarith only [hp, hl]
  have hEin : 1 + ⟪u, x⟫_ℝ ≠ 0 := by
    rw [hden] at hdenPos
    exact (pos_of_mul_pos_right hdenPos hS.le).ne'
  have h1H : 1 + (1 - s) / (1 + s) = 2 / (1 + s) := by
    field_simp [hS.ne']
    ring
  have hcoef : 1 + ⟪u, x⟫_ℝ / (1 + (1 - s) / (1 + s)) = 1 + d := by
    rw [h1H, hinner]
    have h2S : (2 / (1 + s) : ℝ) ≠ 0 := div_ne_zero (by norm_num) hS.ne'
    field_simp [h2S]
  change blochFilter (spinFilter w) x =
    (1 + ⟪u, x⟫_ℝ)⁻¹ •
      (Real.sqrt (1 - ‖u‖ ^ 2) • x +
        (1 + ⟪u, x⟫_ℝ / (1 + Real.sqrt (1 - ‖u‖ ^ 2))) • u)
  rw [hmap, hroot, hcoef, numerator, hxyz, hden]
  generalize 1 + ⟪u, x⟫_ℝ = b at hEin ⊢
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  change ((1 + s) * b)⁻¹ * ((1 - s) * x i + 2 * (1 + d) * xyz w i) =
    b⁻¹ * (((1 - s) / (1 + s)) * x i + (1 + d) * ((2 / (1 + s)) * xyz w i))
  field_simp [hS.ne', hEin]

theorem axis_bridge (w q : ℍ[ℝ]) :
    let p : ℍ[ℝ] := ⟨1, 0, -1, 0⟩
    let C := fun a : ℍ[ℝ] => p * a * p⁻¹
    let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    C q = ⟨q.re, -q.imK, q.imJ, q.imI⟩ ∧ C filterAxis = i ∧
      C (filter filterAxis w q) = filter i (C w) (C q) := by
  dsimp only
  let p : ℍ[ℝ] := ⟨1, 0, -1, 0⟩
  let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let C := fun a : ℍ[ℝ] => p * a * p⁻¹
  change C q = ⟨q.re, -q.imK, q.imJ, q.imI⟩ ∧ C filterAxis = i ∧
    C (filter filterAxis w q) = filter i (C w) (C q)
  have hp : p ≠ 0 := by
    intro h
    have hr := congrArg QuaternionAlgebra.re h
    norm_num [p] at hr
  have hp_inv : p⁻¹ = (⟨(1/2 : ℝ), 0, 1/2, 0⟩ : ℍ[ℝ]) := by
    rw [Quaternion.inv_def]
    ext <;> norm_num [p, Quaternion.normSq_def']
  have hcoord (a : ℍ[ℝ]) : C a = ⟨a.re, -a.imK, a.imJ, a.imI⟩ := by
    dsimp [C]
    rw [hp_inv]
    ext <;> simp [p] <;> ring
  have haxis : C filterAxis = i := by
    rw [hcoord]
    ext <;> norm_num [i, filterAxis]
  have hmul (a b : ℍ[ℝ]) : C (a * b) = C a * C b := by
    dsimp [C]
    calc
      _ = (p * a) * (p⁻¹ * p) * b * p⁻¹ := by
        rw [inv_mul_cancel₀ hp, mul_one]
        simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  refine ⟨hcoord q, haxis, ?_⟩
  unfold filter
  have hsub (a b : ℍ[ℝ]) : C (a - b) = C a - C b := by
    simp only [C, mul_sub, sub_mul]
  rw [hsub, hmul, hmul, haxis]

set_option maxHeartbeats 800000 in
/-- Request #2056, single strict filter, in the three Euclidean Pauli coordinates. -/
theorem spinFilter_einstein_coordinates (w : ℍ[ℝ]) (x : EuclideanSpace ℝ (Fin 3))
    (hw : w.re = 0) (hs : Quaternion.normSq w < 1) (hx : ‖x‖ ≤ 1) :
    let u : Fin 3 → ℝ := fun i => (2 / (1 + Quaternion.normSq w)) * xyz w i
    let d := u 0 * x 0 + u 1 * x 1 + u 2 * x 2
    let H := Real.sqrt (1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2))
    0 < (Matrix.trace (spinFilter w * blochMatrix 1 x * (spinFilter w)ᴴ)).re ∧
      ∀ i : Fin 3, blochFilter (spinFilter w) x i =
        (H * x i + (1 + d / (1 + H)) * u i) / (1 + d) := by
  let v : BlochVec := (2 / (1 + Quaternion.normSq w) : ℝ) • xyz w
  let d : ℝ := v 0 * x 0 + v 1 * x 1 + v 2 * x 2
  let H : ℝ := Real.sqrt (1 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2))
  change 0 < (Matrix.trace (spinFilter w * blochMatrix 1 x * (spinFilter w)ᴴ)).re ∧
    ∀ i : Fin 3, blochFilter (spinFilter w) x i =
      (H * x i + (1 + d / (1 + H)) * v i) / (1 + d)
  obtain ⟨htrace, hfilter⟩ := spinFilter_einstein w x hw hs hx
  refine ⟨htrace, ?_⟩
  change blochFilter (spinFilter w) x =
    (1 + ⟪v, x⟫_ℝ)⁻¹ •
      (Real.sqrt (1 - ‖v‖ ^ 2) • x +
        (1 + ⟪v, x⟫_ℝ / (1 + Real.sqrt (1 - ‖v‖ ^ 2))) • v) at hfilter
  have hdot : ⟪v, x⟫_ℝ = d := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    change x 0 * star (v 0) + x 1 * star (v 1) + x 2 * star (v 2) = d
    simp only [d, star_trivial, mul_comm]
  have hroot : Real.sqrt (1 - ‖v‖ ^ 2) = H := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rw [hdot, hroot] at hfilter
  intro i
  have hi := congrArg (fun y : BlochVec => y i) hfilter
  change blochFilter (spinFilter w) x i =
    ((1 + d)⁻¹ • (H • x + (1 + d / (1 + H)) • v) : BlochVec) i at hi
  rw [hi]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, div_eq_mul_inv]
  exact mul_comm _ _

#print axioms spinFilter_einstein
#print axioms axis_bridge
#print axioms spinFilter_einstein_coordinates
end D5.S3.Geometry.Lorentz.QuaternionBlochEinstein
