/- GID: D5/S3/Geometry/Clairaut/ConnectorAxis
   generality: G
   mirror-B: D5/B/S3/Geometry/Clairaut/ConnectorAxis
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The transverse transport axis of two coalescing angular marks. -/

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.Star
import D5.S3.Geometry.Clairaut.ParameterIntegration

/-! The transverse axis obtained from angular marks in the starting normal frame. -/

namespace D5.S3.Geometry.Clairaut

open Quaternion Filter
open scoped Quaternion Topology

/-- The real component of a differentiable unit spin lift is stationary at the
identity. Hence its scale derivative contributes no term to the divided skew jet. -/
private theorem unit_spin_real_derivative_zero {q : ℝ → ℍ[ℝ]}
    (h0 : q 0 = 1) (hDiff : DifferentiableAt ℝ q 0)
    (hUnit : ∀ᶠ l in 𝓝 (0:ℝ), normSq (q l) = 1) :
    HasDerivAt (fun l => (q l).re) 0 0 := by
  let r : ℍ[ℝ] →L[ℝ] ℝ := ⟨QuaternionAlgebra.reₗ _ _ _, Quaternion.continuous_re⟩
  let x : ℍ[ℝ] →L[ℝ] ℝ := ⟨QuaternionAlgebra.imIₗ _ _ _, Quaternion.continuous_imI⟩
  let y : ℍ[ℝ] →L[ℝ] ℝ := ⟨QuaternionAlgebra.imJₗ _ _ _, Quaternion.continuous_imJ⟩
  let z : ℍ[ℝ] →L[ℝ] ℝ := ⟨QuaternionAlgebra.imKₗ _ _ _, Quaternion.continuous_imK⟩
  have hQ := hDiff.hasDerivAt
  have hReal : HasDerivAt (fun l => (q l).re) (r (deriv q 0)) 0 :=
    r.hasFDerivAt.comp_hasDerivAt 0 hQ
  have hI : HasDerivAt (fun l => (q l).imI) (x (deriv q 0)) 0 :=
    x.hasFDerivAt.comp_hasDerivAt 0 hQ
  have hJ : HasDerivAt (fun l => (q l).imJ) (y (deriv q 0)) 0 :=
    y.hasFDerivAt.comp_hasDerivAt 0 hQ
  have hK : HasDerivAt (fun l => (q l).imK) (z (deriv q 0)) 0 :=
    z.hasFDerivAt.comp_hasDerivAt 0 hQ
  have hNorm : HasDerivAt
      (fun l => (q l).re^2 + (q l).imI^2 + (q l).imJ^2 + (q l).imK^2)
      (2 * r (deriv q 0)) 0 := by
    simpa only [h0, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
      Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one, mul_zero, zero_mul, add_zero] using
      HasDerivAt.fun_add (HasDerivAt.fun_add (HasDerivAt.fun_add (hReal.fun_pow 2) (hI.fun_pow 2))
        (hJ.fun_pow 2)) (hK.fun_pow 2)
  have hEq : (fun l => (q l).re^2 + (q l).imI^2 + (q l).imJ^2 + (q l).imK^2) =ᶠ[𝓝 0]
      fun _ => (1:ℝ) := by
    filter_upwards [hUnit] with l hl
    rwa [normSq_def'] at hl
  have hValue := hNorm.deriv.symm.trans hEq.deriv_eq
  have hZero : r (deriv q 0) = 0 := by simpa using hValue
  simpa only [hZero] using hReal

open Quaternion Filter
open scoped Quaternion Topology

/-- The normalized imaginary part of the relative quaternion extends through
zero separation when the divided displacement is nonzero in the base tangent. -/
private theorem smooth_positive_scale_connector_axis
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {N₀ N₁ W : P → ℍ[ℝ]} {scale : P → ℝ} {a : P} {n : ℕ}
    (hN₀ : ContDiffAt ℝ n N₀ a) (hW : ContDiffAt ℝ n W a)
    (hBase : (star (N₀ a) * W a).im ≠ 0)
    (hDiff : ∀ᶠ z in 𝓝 a, normSq (N₀ z) = 1 ∧ N₁ z - N₀ z = scale z • W z) :
    ∃ A : P → ℍ[ℝ], ContDiffAt ℝ n A a ∧
      A a = ‖(star (N₀ a) * W a).im‖⁻¹ • (star (N₀ a) * W a).im ∧
      ∀ᶠ z in 𝓝 a, 0 < scale z →
        (star (N₀ z) * N₁ z).im ≠ 0 ∧
        A z = ‖(star (N₀ z) * N₁ z).im‖⁻¹ • (star (N₀ z) * N₁ z).im := by
  let starLinear : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    {toFun := star, map_add' := star_add, map_smul' := Quaternion.star_smul}
  let starMap := starLinear.mkContinuous 1 (fun z => by simp [starLinear])
  let reMap : ℍ[ℝ] →L[ℝ] ℝ := ⟨QuaternionAlgebra.reₗ _ _ _, Quaternion.continuous_re⟩
  let imMap : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.id ℝ ℍ[ℝ] - reMap.smulRight 1
  have hImag (q : ℍ[ℝ]) : imMap q = q.im := by
    apply Quaternion.ext <;> simp [imMap,reMap]
    change q.re - q.re = 0
    exact sub_self _
  have hStar : ContDiffAt ℝ n (fun z => star (N₀ z)) a := starMap.contDiff.contDiffAt.comp a hN₀
  let I (z : P) := (star (N₀ z) * W z).im
  have hI : ContDiffAt ℝ n I a := by
    have h := imMap.contDiff.contDiffAt.comp a (hStar.mul hW)
    simpa only [Function.comp_def,hImag] using h
  have hI₀ : I a ≠ 0 := hBase
  have hNorm : ContDiffAt ℝ n (fun z => ‖I z‖) a := hI.norm ℝ hI₀
  have hInv := hNorm.inv (norm_ne_zero_iff.mpr hI₀)
  let A (z : P) := ‖I z‖⁻¹ • I z
  refine ⟨A,hInv.smul hI,rfl,?_⟩
  have hNear := hI.continuousAt.eventually_ne hI₀
  filter_upwards [hDiff,hNear] with z hz hNz hPos
  have hProduct : star (N₀ z) * N₁ z = 1 + scale z • (star (N₀ z) * W z) := by
    have hR : N₁ z = N₀ z + scale z • W z := by
      rw [← hz.2]
      abel
    rw [hR,mul_add,star_mul_self,hz.1,Quaternion.coe_one,Algebra.mul_smul_comm]
  have hProj : (star (N₀ z) * N₁ z).im = scale z • I z := by
    rw [hProduct,Quaternion.im_add,Quaternion.im_one,zero_add,Quaternion.im_smul]
  refine ⟨by rw [hProj]; exact smul_ne_zero hPos.ne' hNz, ?_⟩
  rw [hProj,norm_smul,Real.norm_eq_abs,abs_of_pos hPos,smul_smul]
  change ‖I z‖⁻¹ • I z = ((scale z * ‖I z‖)⁻¹ * scale z) • I z
  congr 1
  field_simp [hPos.ne',norm_ne_zero_iff.mpr hNz]


/-- The leading difference of two unit normal marks is tangent to the common
base normal, so the directed connector axis can be normalized across collapse. -/
private theorem tangent_axis_of_divided_unit_normals
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N₀ N₁ W : ℝ × E → ℍ[ℝ]} {a : E} {n : ℕ} (hn : 0 < n)
    (hN₀ : ContDiffAt ℝ n N₀ (0,a)) (hW : ContDiffAt ℝ n W (0,a))
    (hW₀ : W (0,a) ≠ 0)
    (hDiff : ∀ᶠ z in 𝓝 (0,a), normSq (N₀ z) = 1 ∧ normSq (N₁ z) = 1 ∧
      N₁ z - N₀ z = z.1 • W z) :
    (star (N₀ (0,a)) * W (0,a)).im ≠ 0 := by
  let part (l : ℝ) : ℝ × E := (l,a)
  have hPart : ContDiffAt ℝ n part 0 := contDiffAt_id.prodMk contDiffAt_const
  have hNear := hPart.continuousAt.tendsto.eventually hDiff
  let rel (l : ℝ) := star (N₀ (part l)) * N₁ (part l)
  let V (l : ℝ) := star (N₀ (part l)) * W (part l)
  let starLinear : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    {toFun := star, map_add' := star_add, map_smul' := Quaternion.star_smul}
  let starMap := starLinear.mkContinuous 1 (fun z => by simp [starLinear])
  have hStar : ContDiffAt ℝ n (fun l => star (N₀ (part l))) 0 :=
    starMap.contDiff.contDiffAt.comp 0 (hN₀.comp 0 hPart)
  have hV : ContDiffAt ℝ n V 0 := hStar.mul (hW.comp 0 hPart)
  have hForm : rel =ᶠ[𝓝 0] fun l => 1 + l • V l := hNear.mono fun l hl => by
    have hEq : N₁ (part l) = N₀ (part l) + l • W (part l) := by
      have h := hl.2.2
      change N₁ (part l) - N₀ (part l) = l • W (part l) at h
      rw [← h]
      abel
    simp only [rel,V,hEq,mul_add,star_mul_self,hl.1,Quaternion.coe_one,Algebra.mul_smul_comm]
  have hAt : rel 0 = 1 := by simpa using hForm.eq_of_nhds
  have hNorm : ∀ᶠ l in 𝓝 0, normSq (rel l) = 1 := hNear.mono fun l hl => by
    simp only [rel,map_mul,Quaternion.normSq_star,hl.1,hl.2.1,mul_one]
  have hD := (hasDerivAt_id (0:ℝ)).fun_smul
    ((hV.differentiableAt (by exact_mod_cast hn.ne')).hasDerivAt)
  have hDiffer : HasDerivAt rel (V 0) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ hForm
    simpa only [id_eq,zero_smul,one_smul,add_zero,zero_add] using hD.const_add 1
  have hRealZero := unit_spin_real_derivative_zero hAt hDiffer.differentiableAt hNorm
  let reMap : ℍ[ℝ] →L[ℝ] ℝ := ⟨QuaternionAlgebra.reₗ _ _ _, Quaternion.continuous_re⟩
  have hRe : HasDerivAt (fun l => (rel l).re) (V 0).re 0 :=
    reMap.hasFDerivAt.comp_hasDerivAt 0 hDiffer
  have hPure : (V 0).re = 0 := hRe.unique hRealZero
  have hN₀norm := hNear.self_of_nhds.1
  have hN₀ne : N₀ (part 0) ≠ 0 := by
    intro hZero
    simp [hZero] at hN₀norm
  have hVne : V 0 ≠ 0 := mul_ne_zero (star_ne_zero.mpr hN₀ne) hW₀
  change (V 0).im ≠ 0
  intro hIm
  apply hVne
  have hI := congrArg (fun z : ℍ[ℝ] => z.imI) hIm
  have hJ := congrArg (fun z : ℍ[ℝ] => z.imJ) hIm
  have hK := congrArg (fun z : ℍ[ℝ] => z.imK) hIm
  exact Quaternion.ext _ _ hPure (by simpa using hI) (by simpa using hJ) (by simpa using hK)

noncomputable def latitudeNormal (a : ℝ) (w : ℍ[ℝ]) : ℍ[ℝ] :=
  Real.sin a • (1 : ℍ[ℝ]) + Real.cos a • w

private theorem latitudeNormal_unit {a : ℝ} {w : ℍ[ℝ]}
    (hw : w.re = 0) (hUnit : normSq w = 1) : normSq (latitudeNormal a w) = 1 := by
  rw [normSq_def'] at hUnit ⊢
  simp only [latitudeNormal,re_add,imI_add,imJ_add,imK_add,re_smul,imI_smul,imJ_smul,imK_smul,
    re_one,imI_one,imJ_one,imK_one,hw,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero] at hUnit ⊢
  linear_combination Real.sin_sq_add_cos_sq a + (Real.cos a)^2*hUnit

private theorem meridian_in_left_frame (a : ℝ) {w : ℍ[ℝ]}
    (hPure : w.re = 0) (hUnit : normSq w = 1) :
    star (latitudeNormal a w) *
      (Real.cos a • (1 : ℍ[ℝ]) - Real.sin a • w) = -w := by
  have hStar := Quaternion.star_eq_neg.mpr hPure
  have hSquare : w * w = -(1 : ℍ[ℝ]) := by
    have h := Quaternion.self_mul_star w
    rw [hStar, mul_neg, hUnit, Quaternion.coe_one] at h
    exact neg_eq_iff_eq_neg.mp h
  rw [latitudeNormal,star_add,Quaternion.star_smul,Quaternion.star_smul,star_one,hStar]
  simp only [smul_neg,add_mul,mul_sub,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
    one_mul,mul_one,neg_mul,hSquare,smul_neg,neg_neg]
  have hSelf := Real.sin_sq_add_cos_sq a
  rw [pow_two,pow_two] at hSelf
  match_scalars <;> nlinarith

private theorem cross_sandwich {u v : ℍ[ℝ]} (hu : u.re = 0) (hv : v.re = 0)
    (hUnit : normSq u = 1) :
    u * (u*v).im * u = (u*v).im := by
  rw [normSq_def'] at hUnit
  rw [hu] at hUnit
  apply Quaternion.ext
  · simp only [re_mul,imI_mul,imJ_mul,imK_mul,Quaternion.re_im,Quaternion.imI_im,
      Quaternion.imJ_im,Quaternion.imK_im,hu,hv]
    ring
  · simp only [re_mul,imI_mul,imJ_mul,imK_mul,Quaternion.re_im,Quaternion.imI_im,
      Quaternion.imJ_im,Quaternion.imK_im,hu,hv]
    linear_combination (u.imJ*v.imK - u.imK*v.imJ) * hUnit
  · simp only [re_mul,imI_mul,imJ_mul,imK_mul,Quaternion.re_im,Quaternion.imI_im,
      Quaternion.imJ_im,Quaternion.imK_im,hu,hv]
    linear_combination (u.imK*v.imI - u.imI*v.imK) * hUnit
  · simp only [re_mul,imI_mul,imJ_mul,imK_mul,Quaternion.re_im,Quaternion.imI_im,
      Quaternion.imJ_im,Quaternion.imK_im,hu,hv]
    linear_combination (u.imI*v.imJ - u.imJ*v.imI) * hUnit

private theorem oriented_transverse_axis (a : ℝ) {u v : ℍ[ℝ]} (hu : u.re = 0)
    (hv : v.re = 0) (hUnit : normSq u = 1) {k : ℝ} :
    let N := latitudeNormal a u
    let d := k • (u * v).im
    (star N * (Real.cos a • (1 : ℍ[ℝ]) - Real.sin a • u)) *
      (star N * (d * u)) = -(star N * d) := by
  let N := latitudeNormal a u
  let d := k • (u * v).im
  change (star N * _) * (star N * (d * u)) = -(star N * d)
  rw [meridian_in_left_frame a hu hUnit,neg_mul]
  congr 1
  have hComm : u * star N = star N * u := by
    change u * star (latitudeNormal a u) = star (latitudeNormal a u) * u
    rw [latitudeNormal,star_add,Quaternion.star_smul,Quaternion.star_smul,star_one,
      Quaternion.star_eq_neg.mpr hu]
    simp only [mul_add,add_mul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
      mul_one,one_mul,mul_neg,neg_mul]
  have hSandwich : u * d * u = d := by
    change u * (k • (u * v).im) * u = k • (u * v).im
    rw [Algebra.mul_smul_comm,Algebra.smul_mul_assoc,cross_sandwich hu hv hUnit]
  calc
    u * (star N * (d * u)) = (u * star N) * (d * u) := by rw [mul_assoc]
    _ = star N * (u * d * u) := by rw [hComm]; simp only [mul_assoc]
    _ = star N * d := by rw [hSandwich]

/-- The normalized angular cross product of the two marks, left-translated
by the initial normal and oriented from meridian to azimuth, extends
smoothly as their angular separation vanishes. At positive scales it is a unit
imaginary quaternion in the starting frame. -/
theorem smooth_axis_of_prefix_normal_marks
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ × E → ℝ} {w₀ w₁ direction : ℝ × E → ℍ[ℝ]} {p : E} {n : ℕ}
    (hn : 0 < n) (ha : ContDiffAt ℝ n a (0,p))
    (hw₀ : ContDiffAt ℝ n w₀ (0,p)) (hDirection : ContDiffAt ℝ n direction (0,p))
    (hDirection₀ : direction (0,p) ≠ 0)
    (hMarks : ∀ᶠ z in 𝓝 (0,p),
      (w₀ z).re = 0 ∧ (w₁ z).re = 0 ∧ normSq (w₀ z) = 1 ∧ normSq (w₁ z) = 1 ∧
      w₁ z - w₀ z = z.1 • direction z) :
    ∃ A : ℝ × E → ℍ[ℝ], ContDiffAt ℝ n A (0,p) ∧
      ∀ᶠ z in 𝓝 (0,p), 0 < z.1 →
        let d := (w₀ z * w₁ z).im
        A z = -(star (latitudeNormal (a z) (w₀ z)) * (‖d‖⁻¹ • d)) ∧
        (A z).re = 0 ∧ ‖A z‖ = 1 ∧
        (star (latitudeNormal (a z) (w₀ z)) *
          (Real.cos (a z) • (1 : ℍ[ℝ]) - Real.sin (a z) • w₀ z)) *
          (star (latitudeNormal (a z) (w₀ z)) * ((‖d‖⁻¹ • d) * w₀ z)) = A z := by
  have hDiv : ∀ᶠ z in 𝓝 (0,p), normSq (w₀ z) = 1 ∧ normSq (w₁ z) = 1 ∧
      w₁ z - w₀ z = z.1 • direction z :=
    hMarks.mono fun _ h => ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  have hBase := tangent_axis_of_divided_unit_normals hn hw₀ hDirection hDirection₀ hDiv
  obtain ⟨B,hB,_,hBExact⟩ := smooth_positive_scale_connector_axis (scale := Prod.fst)
    hw₀ hDirection hBase (hDiv.mono fun _ h => ⟨h.1,h.2.2⟩)
  let N (z : ℝ × E) := latitudeNormal (a z) (w₀ z)
  have hN : ContDiffAt ℝ n N (0,p) :=
    ((Real.contDiff_sin.contDiffAt.comp _ ha).smul contDiffAt_const).add
      ((Real.contDiff_cos.contDiffAt.comp _ ha).smul hw₀)
  let starLinear : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    {toFun := star, map_add' := star_add, map_smul' := Quaternion.star_smul}
  let starMap := starLinear.mkContinuous 1 (fun z => by simp [starLinear])
  have hStar : ContDiffAt ℝ n (fun z => star (N z)) (0,p) :=
    starMap.contDiff.contDiffAt.comp _ hN
  refine ⟨fun z => -(star (N z) * -B z),(hStar.mul hB.neg).neg,?_⟩
  filter_upwards [hMarks,hBExact] with z hZ hBz hz
  obtain ⟨hPure₀,hPure₁,hUnit₀,_,_⟩ := hZ
  let d := (w₀ z * w₁ z).im
  have hCross : (star (w₀ z) * w₁ z).im = -d := by
    rw [Quaternion.star_eq_neg.mpr hPure₀,neg_mul,Quaternion.im_neg]
  obtain ⟨hNonzero,hExact⟩ := hBz hz
  rw [hCross,neg_ne_zero] at hNonzero
  have hAxis : -B z = ‖d‖⁻¹ • d := by
    rw [hExact,hCross,norm_neg,smul_neg,neg_neg]
  rw [hAxis]
  refine ⟨rfl,?_,?_,?_⟩
  · have hOrthogonal : (star (N z) * d).re = 0 := by
      simp only [N,latitudeNormal,d,re_mul,re_star,imI_star,imJ_star,imK_star,
        re_add,imI_add,imJ_add,imK_add,re_smul,imI_smul,imJ_smul,imK_smul,
        re_one,imI_one,imJ_one,imK_one,Quaternion.re_im,Quaternion.imI_im,
        Quaternion.imJ_im,Quaternion.imK_im,imI_mul,imJ_mul,imK_mul,
        hPure₀,hPure₁,smul_eq_mul]
      ring
    rw [Quaternion.re_neg,Algebra.mul_smul_comm,Quaternion.re_smul,hOrthogonal,smul_zero,neg_zero]
  · have hNorm := latitudeNormal_unit (a := a z) hPure₀ hUnit₀
    change normSq (N z) = 1 at hNorm
    rw [normSq_eq_norm_mul_self] at hNorm
    have hN₁ : ‖N z‖ = 1 := by
      have hFact : (‖N z‖ - 1) * (‖N z‖ + 1) = 0 := by nlinarith only [hNorm]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hFact).resolve_right (by positivity))
    rw [norm_neg,norm_mul,norm_star,hN₁,one_mul,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hNonzero)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hNonzero)]

  · exact oriented_transverse_axis _ hPure₀ hPure₁ hUnit₀

end D5.S3.Geometry.Clairaut
