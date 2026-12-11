import D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source registration of the ordered, normalized Bloch action on an input state. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec spinFilter xyz)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral
open _root_.D5.S3.Quantum.Information.ActualPureQubitCostInfimum (bloch blochMatrix)
open LeanInformationAudit
open scoped Matrix Quaternion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral

noncomputable section

private abbrev Parameters := Sigma (fun _ : ℍ[ℝ] => ℍ[ℝ])

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters (fun _ => BlochVec)
    (fun _ => BlochVec)

private def actual : Realization signature :=
  realize signature (fun _ p x => blochFilter (spinFilter p.1 * spinFilter p.2) x)
    (fun e => nomatch e)

private def reversed : Realization signature :=
  realize signature (fun _ p x => blochFilter (spinFilter p.2 * spinFilter p.1) x)
    (fun e => nomatch e)

private def law (R : Realization signature) : Prop :=
  ∀ (w₁ w₂ : ℍ[ℝ]) (x : BlochVec),
    w₁.re = 0 → w₂.re = 0 → 1 - w₁ * w₂ ≠ 0 → ‖x‖ ≤ 1 →
    0 < (Matrix.trace ((spinFilter w₁ * spinFilter w₂) * blochMatrix 1 x *
      (spinFilter w₁ * spinFilter w₂)ᴴ)).re →
    let c := 1 - w₁ * w₂
    let m := (w₁ + w₂) * c⁻¹
    let z := rotate c x
    R.readout () ⟨w₁, w₂⟩ x = (denominator m z)⁻¹ • numerator m z

private abbrev arena : Arena := ⟨signature, law⟩

private def halfI : ℍ[ℝ] := ⟨0, 1 / 2, 0, 0⟩
private def halfJ : ℍ[ℝ] := ⟨0, 0, 1 / 2, 0⟩
private def xPlus : BlochVec := WithLp.toLp 2 ![1 / 2, 0, 1 / 3]
private def xMinus : BlochVec := WithLp.toLp 2 ![1 / 2, 0, -(1 / 3)]

private theorem coefficient_ne : 1 - halfI * halfJ ≠ 0 := by
  intro he
  have hr := congrArg (fun q : ℍ[ℝ] => q.re) he
  norm_num [halfI, halfJ, Quaternion.re_mul] at hr

private theorem ball_plus : ‖xPlus‖ ≤ 1 := by
  have hn : ‖xPlus‖ ^ 2 = 13 / 36 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [xPlus, Fin.sum_univ_three]
  nlinarith [norm_nonneg xPlus]

private theorem trace_plus : 0 < (Matrix.trace ((spinFilter halfI * spinFilter halfJ) *
    blochMatrix 1 xPlus * (spinFilter halfI * spinFilter halfJ)ᴴ)).re := by
  norm_num [Matrix.trace, spinFilter, blochMatrix, xyz, halfI, halfJ, xPlus,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.div_re,
    Complex.div_im, Complex.normSq]

private theorem actual_z : (actual.readout () ⟨halfI, halfJ⟩ xPlus) 2 = 3 / 31 := by
  change (blochFilter (spinFilter halfI * spinFilter halfJ) xPlus) 2 = _
  norm_num [blochFilter, bloch, Matrix.trace, spinFilter, blochMatrix, xyz, halfI, halfJ,
    xPlus, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Complex.div_re, Complex.div_im, Complex.normSq]

private theorem reversed_z : (reversed.readout () ⟨halfI, halfJ⟩ xPlus) 2 = 3 / 35 := by
  change (blochFilter (spinFilter halfJ * spinFilter halfI) xPlus) 2 = _
  norm_num [blochFilter, bloch, Matrix.trace, spinFilter, blochMatrix, xyz, halfI, halfJ,
    xPlus, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Complex.div_re, Complex.div_im, Complex.normSq]

private theorem minus_z : (actual.readout () ⟨halfI, halfJ⟩ xMinus) 2 = -(3 / 31) := by
  change (blochFilter (spinFilter halfI * spinFilter halfJ) xMinus) 2 = _
  norm_num [blochFilter, bloch, Matrix.trace, spinFilter, blochMatrix, xyz, halfI, halfJ,
    xMinus, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Complex.div_re, Complex.div_im, Complex.normSq]

private theorem reversed_fails : ¬ arena.Law reversed := by
  intro hlaw
  have ht := hlaw halfI halfJ xPlus rfl rfl coefficient_ne ball_plus trace_plus
  have hactual : arena.Law actual := outgoing_on_input
  have ha := hactual halfI halfJ xPlus rfl rfl coefficient_ne ball_plus trace_plus
  have hz := congrArg (fun v : BlochVec => v 2) (ht.trans ha.symm)
  rw [reversed_z, actual_z] at hz
  norm_num at hz

private theorem dependence : ObservationalDependence signature actual := by
  intro r
  cases r
  refine ⟨⟨halfI, halfJ⟩, xPlus, xMinus, ?_⟩
  intro he
  have hz := congrArg (fun v : BlochVec => v 2) he
  rw [actual_z, minus_z] at hz
  norm_num at hz

def noncentralSource : Registration arena (type_of% outgoing_on_input) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨outgoing_on_input, reversed, reversed_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity law actual reversed
    reversed_fails
  dependence := dependence

def noncentralRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    outgoing_on_input (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.outgoing_on_input.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.noncentralSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨noncentralSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p x => blochFilter (spinFilter p.1 * spinFilter p.2) x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral

/- Append to Reg/D5/S3/Geometry/Lorentz/QuaternionBlochNoncentral.lean. -/
namespace Reg.D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral
noncomputable section

private abbrev TraceParameters := Sigma (fun _ : ℍ[ℝ] => ℍ[ℝ])

private abbrev traceSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature TraceParameters
    (fun _ => BlochVec) (fun _ => ℝ)

private def rawTrace (w₁ w₂ : ℍ[ℝ]) (x : BlochVec) : ℝ :=
  let g := spinFilter w₁ * spinFilter w₂
  (Matrix.trace (g * blochMatrix 1 x * gᴴ)).re

private def traceActual : Realization traceSignature :=
  realize traceSignature (fun _ p x => rawTrace p.1 p.2 x) (fun e => nomatch e)

private def traceLaw (R : Realization traceSignature) : Prop :=
  ∀ (w₁ w₂ : ℍ[ℝ]) (x : BlochVec),
    w₁.re = 0 → w₂.re = 0 → Quaternion.normSq w₁ < 1 → Quaternion.normSq w₂ < 1 →
    ‖x‖ ≤ 1 →
    let _g := spinFilter w₁ * spinFilter w₂
    0 < ((1 - Quaternion.normSq w₁) * (1 - Quaternion.normSq w₂)) ^ 2 / 16 ∧
      ((1 - Quaternion.normSq w₁) * (1 - Quaternion.normSq w₂)) ^ 2 / 16 <
        R.readout () ⟨w₁, w₂⟩ x

private abbrev traceArena : Arena := ⟨traceSignature, traceLaw⟩

private def alongK (a : ℝ) : ℍ[ℝ] := ⟨0, 0, 0, a⟩
private def alongZ (z : ℝ) : BlochVec := WithLp.toLp 2 ![0, 0, z]

private theorem alongK_normSq (a : ℝ) : Quaternion.normSq (alongK a) = a ^ 2 := by
  simp [alongK, Quaternion.normSq_def', pow_two]

private theorem alongZ_ball (z : ℝ) (hz : z ^ 2 ≤ 1) : ‖alongZ z‖ ≤ 1 := by
  have h : ‖alongZ z‖ ^ 2 = z ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [alongZ, Fin.sum_univ_three]
  nlinarith [norm_nonneg (alongZ z)]

private theorem alongK_trace (a b z : ℝ) :
    rawTrace (alongK a) (alongK b) (alongZ z) =
      (1 + a)^2 * (1 + b)^2 * (1 + z) / 2 +
      (1 - a)^2 * (1 - b)^2 * (1 - z) / 2 := by
  norm_num [rawTrace, Matrix.trace, spinFilter, blochMatrix, xyz, alongK, alongZ,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Complex.div_re, Complex.div_im, Complex.normSq]
  ring

private def freezeFirst : Realization traceSignature :=
  realize traceSignature (fun _ p x => rawTrace (alongK (15 / 16)) p.2 x)
    (fun e => nomatch e)

private def freezeSecond : Realization traceSignature :=
  realize traceSignature (fun _ p x => rawTrace p.1 (alongK (15 / 16)) x)
    (fun e => nomatch e)

private theorem traceCountermodel (R : Realization traceSignature)
    (h : R.readout () ⟨alongK (1 / 2), alongK (1 / 2)⟩ (alongZ (-1)) = 1 / 1024) :
    ¬ traceArena.Law R := by
  intro law
  have hhalf : Quaternion.normSq (alongK (1 / 2)) < 1 := by
    rw [alongK_normSq]
    norm_num
  have bad := (law (alongK (1 / 2)) (alongK (1 / 2)) (alongZ (-1)) rfl rfl
    hhalf hhalf (alongZ_ball (-1) (by norm_num))).2
  rw [h, alongK_normSq] at bad
  norm_num at bad

private theorem freezeFirst_fails : ¬ traceArena.Law freezeFirst := by
  apply traceCountermodel
  change rawTrace (alongK (15 / 16)) (alongK (1 / 2)) (alongZ (-1)) = _
  rw [alongK_trace]
  norm_num

private theorem freezeSecond_fails : ¬ traceArena.Law freezeSecond := by
  apply traceCountermodel
  change rawTrace (alongK (1 / 2)) (alongK (15 / 16)) (alongZ (-1)) = _
  rw [alongK_trace]
  norm_num

private theorem traceDependence : ObservationalDependence traceSignature traceActual := by
  intro role
  cases role
  refine ⟨⟨alongK (1 / 2), alongK (1 / 2)⟩, alongZ (-1), alongZ 1, ?_⟩
  change rawTrace (alongK (1 / 2)) (alongK (1 / 2)) (alongZ (-1)) ≠
    rawTrace (alongK (1 / 2)) (alongK (1 / 2)) (alongZ 1)
  rw [alongK_trace, alongK_trace]
  norm_num

def traceMarginSource : Registration traceArena
    (type_of% outgoing_trace_gt_deficit_product_sq_div_sixteen) where
  actual := traceActual
  bridge := Iff.rfl
  variation := ⟨outgoing_trace_gt_deficit_product_sq_div_sixteen, freezeFirst,
    freezeFirst_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    traceLaw traceActual freezeSecond freezeSecond_fails
  dependence := traceDependence

def traceMarginRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      outgoing_trace_gt_deficit_product_sq_div_sixteen (Realization traceSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.outgoing_trace_gt_deficit_product_sq_div_sixteen.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.traceMarginSource
  realizationSource := none
  generated := false
  arena := .source ⟨traceArena⟩
  objectArena := .source ⟨traceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source traceArena ⟨traceMarginSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize traceSignature (fun _ p x => rawTrace p.1 p.2 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral

namespace Reg.D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral
noncomputable section

private def pairLaw (R : Realization traceSignature) : Prop :=
  ∀ (w₁ w₂ : ℍ[ℝ]), w₁.re = 0 → w₂.re = 0 →
    Quaternion.normSq w₁ < 1 → Quaternion.normSq w₂ < 1 →
    let c := 1 - w₁ * w₂
    let s := w₁ + w₂
    let m := s * c⁻¹
    let _g := spinFilter w₁ * spinFilter w₂
    let T := fun x : BlochVec => R.readout () ⟨w₁, w₂⟩ x
    let L := (‖c‖ - ‖s‖) ^ 2
    IsLeast (T '' {x : BlochVec | ‖x‖ ≤ 1}) L ∧
      ∀ x : BlochVec, ‖x‖ ≤ 1 → (T x = L ↔
        s = 0 ∨ (‖x‖ = 1 ∧ xyz m = (-‖m‖) • rotate c x))

private abbrev pairArena : Arena := ⟨traceSignature, pairLaw⟩

private def centerTrace : Realization traceSignature :=
  realize traceSignature (fun _ p _ => rawTrace p.1 p.2 (alongZ 0))
    (fun e => nomatch e)

private theorem centerTrace_fails : ¬ pairArena.Law centerTrace := by
  intro law
  let half := alongK (1 / 2)
  have hhalf : Quaternion.normSq half < 1 := by
    dsimp [half]
    rw [alongK_normSq]
    norm_num
  obtain ⟨x, _, hx⟩ := (law half half rfl rfl hhalf hhalf).1.1
  have hxcenter : rawTrace half half (alongZ 0) = (‖1 - half * half‖ - ‖half + half‖) ^ 2 :=
    hx
  have hfloor : (‖1 - half * half‖ - ‖half + half‖) ^ 2 ≤ rawTrace half half (alongZ (-1)) :=
    (fixed_pair_trace_isLeast_and_eq half half rfl rfl hhalf hhalf).1.2
      ⟨alongZ (-1), alongZ_ball (-1) (by norm_num), rfl⟩
  rw [← hxcenter] at hfloor
  dsimp [half] at hfloor
  rw [alongK_trace, alongK_trace] at hfloor
  norm_num at hfloor

def fixedPairSource : Registration pairArena (type_of% fixed_pair_trace_isLeast_and_eq) where
  actual := traceActual
  bridge := Iff.rfl
  variation := ⟨fixed_pair_trace_isLeast_and_eq, centerTrace, centerTrace_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    pairLaw traceActual centerTrace centerTrace_fails
  dependence := traceDependence

def fixedPairRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      fixed_pair_trace_isLeast_and_eq (Realization traceSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.fixed_pair_trace_isLeast_and_eq.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.fixedPairSource
  realizationSource := none
  generated := false
  arena := .source ⟨pairArena⟩
  objectArena := .source ⟨pairArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairArena ⟨fixedPairSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize traceSignature (fun _ p x => rawTrace p.1 p.2 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "value", "body"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.Aligned
open private blochFilter_one from D5.S3.Geometry.Hyperbolic.BlochBallKleinModel

private abbrev AlignedParameters := Sigma (fun _ : BlochVec => Sigma (fun _ : ℝ => ℝ))

private abbrev secantSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature AlignedParameters (fun _ => BlochVec)
    (fun _ => BlochVec)

private def secantActual : Realization secantSignature :=
  realize secantSignature (fun _ p x => blochFilter (ordered p.1 p.2.1 p.2.2) x)
    (fun e => nomatch e)

private def secantLaw (R : Realization secantSignature) : Prop :=
  ∀ (e : BlochVec), ‖e‖ = 1 →
    ∀ (a b A : ℝ), 0 ≤ a → a < 1 → 0 ≤ b → b < 1 → 0 ≤ A → A ≤ 1 →
    let f := fun x : BlochVec => R.readout () ⟨e, a, b⟩ x
    let C := transverse (gain a b) / (1 - axial (gain a b) * A)
    IsLeast {L : ℝ | IsSecantBound f A L} (if A = 0 then 0 else C) ∧
      (0 < axial (gain a b) → ∀ x y : BlochVec, ‖x‖ = A → ‖y‖ = A → x ≠ y →
        ‖f x - f y‖ < C * ‖x - y‖)

private abbrev secantArena : Arena := ⟨secantSignature, secantLaw⟩

private def erasedSecant : Realization secantSignature :=
  realize secantSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem alongZ_one_norm : ‖alongZ 1‖ = 1 := by
  have h : ‖alongZ 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num [alongZ]
  nlinarith only [h, norm_nonneg (alongZ 1)]

private theorem erasedSecant_fails : ¬ secantArena.Law erasedSecant := by
  intro hlaw
  have hz := (hlaw (alongZ 1) alongZ_one_norm 0 0 1 le_rfl zero_lt_one le_rfl
    zero_lt_one zero_le_one le_rfl).1.2
  have hzero : IsSecantBound (fun _ : BlochVec => 0) 1 0 := by simp [IsSecantBound]
  have hcontra := hz hzero
  norm_num [transverse, gain, axial] at hcontra

private theorem zero_ordered (e : BlochVec) : ordered e 0 0 = 1 := by
  have hq : aligned e 0 = 0 := by ext <;> simp [aligned]
  have hs : (spinFilter 0) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinFilter, blochMatrix, xyz]
  simp [ordered, hq, hs]

private theorem secantDependence : ObservationalDependence secantSignature secantActual := by
  intro role
  cases role
  -- The points are on the same meridian at zero axial coordinate.
  let axis : BlochVec := EuclideanSpace.single 0 1
  refine ⟨⟨axis, 0, 0⟩, alongZ 1, alongZ (-1), ?_⟩
  change blochFilter (ordered axis 0 0) (alongZ 1) ≠
    blochFilter (ordered axis 0 0) (alongZ (-1))
  rw [zero_ordered, blochFilter_one, blochFilter_one]
  intro he
  have h := congrArg (fun x : BlochVec => x 2) he
  norm_num [alongZ] at h

def equalRadiusSecantSource : Registration secantArena
    (type_of% aligned_equal_radius_secant) where
  actual := secantActual
  bridge := Iff.rfl
  variation := ⟨aligned_equal_radius_secant, erasedSecant, erasedSecant_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    secantLaw secantActual erasedSecant erasedSecant_fails
  dependence := secantDependence

def equalRadiusSecantRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      aligned_equal_radius_secant (Realization secantSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.aligned_equal_radius_secant.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.equalRadiusSecantSource
  realizationSource := none
  generated := false
  arena := .source ⟨secantArena⟩
  objectArena := .source ⟨secantArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source secantArena ⟨equalRadiusSecantSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize secantSignature (fun _ p x =>
    blochFilter (ordered p.1 p.2.1 p.2.2) x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "value", "body"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral
