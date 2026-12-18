/- GID: D5/S3/Geometry/Clairaut/ConnectorAxis
   generality: G
   mirror-B: D5/B/S3/Geometry/Clairaut/ConnectorAxis
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The directed axis of two coalescing unit normal marks. -/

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

/-! The directed axis obtained from unit normal marks. -/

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

/-- The directed minor-arc axis of two nearby normals extends smoothly through
zero separation when their divided displacement is nonzero in the base tangent. -/
private theorem smooth_positive_scale_connector_axis
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {N₀ N₁ W : P → ℍ[ℝ]} {scale : P → ℝ} {a : P} {n : ℕ}
    (hN₀ : ContDiffAt ℝ n N₀ a) (hW : ContDiffAt ℝ n W a)
    (hBase : (star (N₀ a) * W a).im ≠ 0)
    (hDiff : ∀ᶠ z in 𝓝 a, normSq (N₀ z) = 1 ∧ N₁ z - N₀ z = scale z • W z) :
    ∃ A : P → ℍ[ℝ], ContDiffAt ℝ n A a ∧
      A a = ‖(star (N₀ a) * W a).im‖⁻¹ • (star (N₀ a) * W a).im ∧
      ∀ᶠ z in 𝓝 a, 0 < scale z →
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

open Filter Quaternion
open scoped Quaternion Topology

/-- The latitude component alone certifies that the two divided unit normal
marks define a nonzero directed axis at a regular base. -/
theorem smooth_axis_of_prefix_normal_marks
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {N₀ N₁ : ℝ × E → ℍ[ℝ]} {a₀ a₁ span : ℝ × E → ℝ} {p : E} {n : ℕ}
    (hn : 0 < n) (hN₀ : ContDiffAt ℝ (n+1 : ℕ) N₀ (0,p))
    (hN₁ : ContDiffAt ℝ (n+1 : ℕ) N₁ (0,p))
    (ha₀ : ContDiffAt ℝ 1 a₀ (0,p)) (ha₁ : ContDiffAt ℝ 1 a₁ (0,p))
    (hSpan : ContDiffAt ℝ 1 span (0,p))
    (hFace : ∀ᶠ q in 𝓝 p, N₁ (0,q) = N₀ (0,q))
    (hCos : Real.cos (a₀ (0,p)) ≠ 0) (hSep : span (0,p) ≠ 0)
    (hMarks : ∀ᶠ z in 𝓝 (0,p),
      normSq (N₀ z) = 1 ∧ normSq (N₁ z) = 1 ∧
      (N₀ z).re = Real.sin (a₀ z) ∧ (N₁ z).re = Real.sin (a₁ z) ∧
      a₁ z-a₀ z = z.1*span z) :
    ∃ A : ℝ × E → ℍ[ℝ], ContDiffAt ℝ n A (0,p) ∧
      ∀ᶠ z in 𝓝 (0,p), 0 < z.1 →
        A z = ‖(star (N₀ z) * N₁ z).im‖⁻¹ • (star (N₀ z) * N₁ z).im := by
  obtain ⟨W,hW,hW₀,hExact⟩ := exists_divided_germ (hN₁.sub hN₀)
    (hFace.mono fun _ h => sub_eq_zero.mpr h)
  let slice (l : ℝ) : ℝ × E := (l,p)
  have hSlice : ContDiffAt ℝ 1 slice 0 := contDiffAt_id.prodMk contDiffAt_const
  have hSliceT := hSlice.continuousAt.tendsto
  have hE := hSliceT.eventually hMarks
  have h0 : a₁ (0,p) = a₀ (0,p) := by
    have h := hMarks.self_of_nhds.2.2.2.2
    simp only [zero_mul,sub_eq_zero] at h
    exact h
  have ha0d := ((ha₀.comp 0 hSlice).differentiableAt (by norm_num)).hasDerivAt
  have ha1d := ((ha₁.comp 0 hSlice).differentiableAt (by norm_num)).hasDerivAt
  have hSpanD := ((hSpan.comp 0 hSlice).differentiableAt (by norm_num)).hasDerivAt
  have hSpanSub : HasDerivAt (fun l => a₁ (slice l)-a₀ (slice l)) (span (0,p)) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _
      (hE.mono fun l hl => hl.2.2.2.2)
    simpa [slice] using (hasDerivAt_id (0:ℝ)).fun_mul hSpanD
  have hVar := (ha1d.fun_sub ha0d).unique hSpanSub
  let reMap : ℍ[ℝ] →L[ℝ] ℝ := ⟨QuaternionAlgebra.reₗ _ _ _, Quaternion.continuous_re⟩
  let normalDiff (l : ℝ) := N₁ (slice l)-N₀ (slice l)
  have hNormD : HasDerivAt normalDiff (W (0,p)) 0 := by
    rw [hW₀]
    exact (((hN₁.sub hN₀).comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by exact_mod_cast Nat.succ_ne_zero n)).hasDerivAt
  have hRealD : HasDerivAt (fun l => (normalDiff l).re) (W (0,p)).re 0 :=
    reMap.hasFDerivAt.comp_hasDerivAt 0 hNormD
  have hs1 := (Real.hasDerivAt_sin (a₁ (0,p))).scomp 0 ha1d
  have hs0 := (Real.hasDerivAt_sin (a₀ (0,p))).scomp 0 ha0d
  have hDer := hs1.fun_sub hs0
  have hSined : HasDerivAt (fun l => Real.sin (a₁ (slice l)) - Real.sin (a₀ (slice l)))
      (Real.cos (a₀ (0,p))*span (0,p)) 0 := by
    convert hDer using 1
    · rfl
    · rw [h0,← hVar]
      simp [smul_eq_mul]
      ring
  have hProj : (fun l => Real.sin (a₁ (slice l))-Real.sin (a₀ (slice l))) =ᶠ[𝓝 0]
      fun l => (normalDiff l).re := hE.mono fun l hl => by
    simp only [normalDiff,re_sub,hl.2.2.1,hl.2.2.2.1]
  have hWre := hRealD.unique (hSined.congr_of_eventuallyEq hProj.symm)
  have hNZ : W (0,p) ≠ 0 := by
    intro h
    rw [h] at hWre
    apply mul_ne_zero hCos hSep
    simpa using hWre.symm
  have hData := hMarks.and (hExact)
  have hOne : ∀ᶠ z in 𝓝 (0,p), normSq (N₀ z) = 1 ∧ normSq (N₁ z) = 1 ∧
      N₁ z - N₀ z = z.1 • W z := hData.mono fun _ hz => ⟨hz.1.1,hz.1.2.1,hz.2⟩
  have hBase := tangent_axis_of_divided_unit_normals hn (hN₀.of_le (by exact_mod_cast Nat.le_succ n))
    hW hNZ hOne
  obtain ⟨A,hA,_,he⟩ := smooth_positive_scale_connector_axis (scale := Prod.fst)
    (hN₀.of_le (by exact_mod_cast Nat.le_succ n)) hW hBase (hOne.mono fun _ hz => ⟨hz.1,hz.2.2⟩)
  exact ⟨A,hA,he⟩

end D5.S3.Geometry.Clairaut
