import D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open scoped Matrix Quaternion
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec spinFilter xyz)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral (rotate)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochMobius (mobius pure)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction
  (einstein klein ordered_normalized_einstein)
open _root_.D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)
open _root_.D5.S3.Quantum.Information.ActualPureQubitCostInfimum (blochMatrix)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open private pureInput from D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral

namespace Reg.D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev Parameters := Σ _ : ℍ[ℝ], ℍ[ℝ]

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters (fun _ => BlochVec) (fun _ => BlochVec)

private def actual : Realization signature :=
  realize signature (fun _ w x => blochFilter (spinFilter w.1 * spinFilter w.2) x)
    (fun e => nomatch e)

private def reversed : Realization signature :=
  realize signature (fun _ w x => blochFilter (spinFilter w.2 * spinFilter w.1) x)
    (fun e => nomatch e)

private abbrev actionArena : Arena where
  signature := signature
  Law O := ∀ (w₁ w₂ : ℍ[ℝ]) (x : BlochVec)
      (_h₁ : w₁.re = 0) (_h₂ : w₂.re = 0)
      (_hn₁ : Quaternion.normSq w₁ < 1) (_hn₂ : Quaternion.normSq w₂ < 1)
      (_hx : ‖x‖ ≤ 1),
    let c := 1 - w₁ * w₂
    let s := w₁ + w₂
    let g := spinFilter w₁ * spinFilter w₂
    c⁻¹ * s = pure (mobius (xyz w₂) (xyz w₁)) ∧
    s * c⁻¹ = pure (mobius (xyz w₁) (xyz w₂)) ∧
    0 < (Matrix.trace (g * blochMatrix 1 x * gᴴ)).re ∧
    O.readout () ⟨w₁, w₂⟩ x = rotate c (einstein (klein (c⁻¹ * s)) x) ∧
    blochFilter g x = einstein (klein (s * c⁻¹)) (rotate c x)

private def halfI : ℍ[ℝ] := ⟨0, 1 / 2, 0, 0⟩
private def halfJ : ℍ[ℝ] := ⟨0, 0, 1 / 2, 0⟩

private theorem halfIStrict : Quaternion.normSq halfI < 1 := by
  norm_num [halfI, Quaternion.normSq_def']

private theorem halfJStrict : Quaternion.normSq halfJ < 1 := by
  norm_num [halfJ, Quaternion.normSq_def']

private theorem rotateZero (c : ℍ[ℝ]) : rotate c 0 = 0 := by
  rw [rotate, show pureInput (0 : BlochVec) = 0 by ext <;> simp [pureInput], mul_zero, zero_mul]
  ext i
  fin_cases i <;> simp [xyz]

private theorem orderedAtZero (w₁ w₂ : ℍ[ℝ]) (h₁ : w₁.re = 0) (h₂ : w₂.re = 0)
    (hn₁ : Quaternion.normSq w₁ < 1) (hn₂ : Quaternion.normSq w₂ < 1) :
    blochFilter (spinFilter w₁ * spinFilter w₂) 0 =
      klein ((w₁ + w₂) * (1 - w₁ * w₂)⁻¹) := by
  rw [(ordered_normalized_einstein w₁ w₂ 0 h₁ h₂ hn₁ hn₂ (by simp)).2.2.2.2, rotateZero]
  simp [einstein]

private theorem orderedWitness : (blochFilter (spinFilter halfI * spinFilter halfJ) 0) 0 = 4 / 5 := by
  rw [orderedAtZero halfI halfJ rfl rfl halfIStrict halfJStrict]
  norm_num [klein, halfI, halfJ, xyz, Quaternion.inv_def, Quaternion.normSq_def', PiLp.smul_apply]

private theorem reversedWitness : (blochFilter (spinFilter halfJ * spinFilter halfI) 0) 0 = 12 / 25 := by
  rw [orderedAtZero halfJ halfI rfl rfl halfJStrict halfIStrict]
  norm_num [klein, halfI, halfJ, xyz, Quaternion.inv_def, Quaternion.normSq_def', PiLp.smul_apply]

private theorem reversedRejected : ¬ actionArena.Law reversed := by
  intro law
  have expected :=
    (ordered_normalized_einstein halfI halfJ 0 rfl rfl halfIStrict halfJStrict (by simp)).2.2.2.1
  have interpreted := (law halfI halfJ 0 rfl rfl halfIStrict halfJStrict (by simp)).2.2.2.1
  have h := congrArg (fun x : BlochVec => x 0) (expected.trans interpreted.symm)
  change (blochFilter (spinFilter halfI * spinFilter halfJ) 0) 0 =
    (blochFilter (spinFilter halfJ * spinFilter halfI) 0) 0 at h
  rw [orderedWitness, reversedWitness] at h
  norm_num at h

private theorem zeroBoostsAct (x : BlochVec) (hx : ‖x‖ ≤ 1) :
    actual.readout () ⟨0, 0⟩ x = x := by
  have h := (ordered_normalized_einstein 0 0 x rfl rfl (by simp) (by simp) hx).2.2.2.2
  change blochFilter (spinFilter 0 * spinFilter 0) x =
    einstein (klein (((0 : ℍ[ℝ]) + 0) * (1 - 0 * 0)⁻¹)) (rotate (1 - 0 * 0) x) at h
  have hklein : klein 0 = 0 := by
    have hxyz : xyz (0 : ℍ[ℝ]) = 0 := by
      ext i
      fin_cases i <;> simp [xyz]
    simp [klein, hxyz]
  have hrotate : rotate 1 x = x := by
    simp only [rotate, one_mul, inv_one, mul_one]
    ext i
    fin_cases i <;> simp [xyz, pureInput]
  change blochFilter (spinFilter 0 * spinFilter 0) x = x
  rw [h]
  simp [hklein, hrotate, einstein]

private def firstAxis : BlochVec := WithLp.toLp 2 ![1, 0, 0]

private theorem firstAxisNorm : ‖firstAxis‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 ≤ 1 ^ 2
  norm_num

private theorem actionDepends : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨0, 0⟩, 0, firstAxis, ?_⟩
  rw [zeroBoostsAct 0 (by simp), zeroBoostsAct firstAxis firstAxisNorm]
  intro h
  have h₀ := congrArg (fun x : BlochVec => x 0) h
  change (0 : ℝ) = 1 at h₀
  norm_num at h₀

def actionSource : Registration actionArena (type_of% (@ordered_normalized_einstein)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ordered_normalized_einstein, reversed, reversedRejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    actionArena.Law actual reversed reversedRejected
  dependence := actionDepends

def actionRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ordered_normalized_einstein) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction.ordered_normalized_einstein.__information_unit
  realizationName := ``actionSource
  realizationSource := none
  generated := false
  arena := .source ⟨actionArena⟩
  objectArena := .source ⟨actionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source actionArena ⟨actionSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ w x => blochFilter (spinFilter w.1 * spinFilter w.2) x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "arg", "arg", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction

open scoped Matrix Quaternion InnerProductSpace

namespace Reg.D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec xyz spinFilter)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochMobius (mobius mobiusDen)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction (klein ordered_einstein_center)

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev centerSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (ℍ[ℝ])
    (fun _ => ℍ[ℝ]) (fun _ => BlochVec)

private def centerActual : Realization centerSignature :=
  realize centerSignature (fun _ w₁ w₂ => blochFilter (spinFilter w₁ * spinFilter w₂) 0)
    (fun e => nomatch e)

private def centerReversed : Realization centerSignature :=
  realize centerSignature (fun _ w₁ w₂ => blochFilter (spinFilter w₂ * spinFilter w₁) 0)
    (fun e => nomatch e)

private abbrev centerArena : Arena where
  signature := centerSignature
  Law obs := ∀ (w₁ w₂ : ℍ[ℝ]) (_h₁ : w₁.re = 0) (_h₂ : w₂.re = 0)
      (_hn₁ : Quaternion.normSq w₁ < 1) (_hn₂ : Quaternion.normSq w₂ < 1),
    obs.readout () w₁ w₂ =
      klein (_root_.D5.S3.Geometry.Lorentz.QuaternionBlochMobius.pure (mobius (xyz w₁) (xyz w₂)))

private abbrev first : ℍ[ℝ] := ⟨0, 1 / 2, 0, 0⟩
private abbrev second : ℍ[ℝ] := ⟨0, 0, 1 / 2, 0⟩

private theorem firstStrict : Quaternion.normSq first < 1 := by
  norm_num [Quaternion.normSq_def']

private theorem secondStrict : Quaternion.normSq second < 1 := by
  norm_num [Quaternion.normSq_def']

private theorem centerActualFirstCoordinate : centerActual.readout () first second 0 = 4 / 5 := by
  change blochFilter (spinFilter first * spinFilter second) 0 0 = _
  rw [ordered_einstein_center first second rfl rfl firstStrict secondStrict]
  norm_num [klein, _root_.D5.S3.Geometry.Lorentz.QuaternionBlochMobius.pure, mobius, mobiusDen,
    xyz, PiLp.smul_apply, EuclideanSpace.real_norm_sq_eq, Quaternion.normSq_def',
    PiLp.inner_apply, Fin.sum_univ_three]

private theorem centerReversedFirstCoordinate :
    centerReversed.readout () first second 0 = 12 / 25 := by
  change blochFilter (spinFilter second * spinFilter first) 0 0 = _
  rw [ordered_einstein_center second first rfl rfl secondStrict firstStrict]
  norm_num [klein, _root_.D5.S3.Geometry.Lorentz.QuaternionBlochMobius.pure, mobius, mobiusDen,
    xyz, PiLp.smul_apply, EuclideanSpace.real_norm_sq_eq, Quaternion.normSq_def',
    PiLp.inner_apply, Fin.sum_univ_three]

private theorem centerReversedRejected : ¬ centerArena.Law centerReversed := by
  intro law
  have ordered : centerArena.Law centerActual := @ordered_einstein_center
  have same := (ordered first second rfl rfl firstStrict secondStrict).trans
    (law first second rfl rfl firstStrict secondStrict).symm
  have firstCoordinate := congrArg (fun v : BlochVec => v 0) same
  rw [centerActualFirstCoordinate, centerReversedFirstCoordinate] at firstCoordinate
  norm_num at firstCoordinate

private theorem centerDepends : ObservationalDependence centerSignature centerActual := by
  intro role
  cases role
  refine ⟨first, first, second, ?_⟩
  intro same
  have firstCoordinate := congrArg (fun v : BlochVec => v 0) same
  change blochFilter (spinFilter first * spinFilter first) 0 0 =
    centerActual.readout () first second 0 at firstCoordinate
  rw [centerActualFirstCoordinate, ordered_einstein_center first first rfl rfl firstStrict firstStrict]
    at firstCoordinate
  norm_num [klein, _root_.D5.S3.Geometry.Lorentz.QuaternionBlochMobius.pure, mobius, mobiusDen,
    xyz, PiLp.smul_apply, EuclideanSpace.real_norm_sq_eq, Quaternion.normSq_def',
    PiLp.inner_apply, Fin.sum_univ_three] at firstCoordinate

def centerSource : Registration centerArena (type_of% (@ordered_einstein_center)) where
  actual := centerActual
  bridge := Iff.rfl
  variation := ⟨@ordered_einstein_center, centerReversed, centerReversedRejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    centerArena.Law centerActual centerReversed centerReversedRejected
  dependence := centerDepends

def centerRegistration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ordered_einstein_center) (Realization centerSignature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction.ordered_einstein_center.__information_unit
  realizationName := ``centerSource
  realizationSource := none
  generated := false
  arena := .source ⟨centerArena⟩
  objectArena := .source ⟨centerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source centerArena ⟨centerSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize centerSignature
    (fun _ w₁ w₂ => blochFilter (spinFilter w₁ * spinFilter w₂) 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction

open scoped Quaternion InnerProductSpace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec xyz)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral (rotate)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction (ordered_signed_half_angle)
open LeanInformationAudit

namespace Reg.D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev signedSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (ℍ[ℝ]) (fun _ => ℍ[ℝ]) (fun _ => BlochVec)

private def signedTangent (w₁ w₂ : ℍ[ℝ]) : BlochVec :=
  let c := 1 - w₁ * w₂
  let q := ‖c‖⁻¹ • c
  (q.re)⁻¹ • xyz q

private def signedActual : Realization signedSignature :=
  realize signedSignature (fun _ => signedTangent) (fun e => nomatch e)

private def signedReversed : Realization signedSignature :=
  realize signedSignature (fun _ w₁ w₂ => signedTangent w₂ w₁) (fun e => nomatch e)

private abbrev signedArena : Arena where
  signature := signedSignature
  Law O := ∀ (w₁ w₂ : ℍ[ℝ]) (_h₁ : w₁.re = 0) (_h₂ : w₂.re = 0)
      (_hn₁ : Quaternion.normSq w₁ < 1) (_hn₂ : Quaternion.normSq w₂ < 1),
    let c := 1 - w₁ * w₂
    let q := ‖c‖⁻¹ • c
    let α := Real.arctan (‖xyz c‖ / c.re)
    let axis := ‖xyz c‖⁻¹ • xyz c
    let cross : BlochVec := WithLp.toLp 2 (crossProduct (xyz w₁) (xyz w₂))
    ‖q‖ = 1 ∧ 0 < q.re ∧ rotate q = rotate c ∧
    0 ≤ α ∧ α < Real.pi / 2 ∧ (xyz c ≠ 0 → ‖axis‖ = 1) ∧
    q.re = Real.cos α ∧ xyz q = Real.sin α • axis ∧
    Real.tan α • axis = (q.re)⁻¹ • xyz q ∧
    O.readout () w₁ w₂ = -(1 + ⟪xyz w₁, xyz w₂⟫_ℝ)⁻¹ • cross

private theorem signedTangent_eq (w₁ w₂ : ℍ[ℝ]) (h₁ : w₁.re = 0) (h₂ : w₂.re = 0)
    (hn₁ : Quaternion.normSq w₁ < 1) (hn₂ : Quaternion.normSq w₂ < 1) :
    signedTangent w₁ w₂ = -(1 + ⟪xyz w₁, xyz w₂⟫_ℝ)⁻¹ •
      (WithLp.toLp 2 (crossProduct (xyz w₁) (xyz w₂)) : BlochVec) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ :=
    ordered_signed_half_angle w₁ w₂ h₁ h₂ hn₁ hn₂
  exact h

private abbrev angleHalfI : ℍ[ℝ] := ⟨0, 1 / 2, 0, 0⟩
private abbrev angleHalfJ : ℍ[ℝ] := ⟨0, 0, 1 / 2, 0⟩

private theorem angleHalfIStrict : Quaternion.normSq angleHalfI < 1 := by
  norm_num [Quaternion.normSq_def']

private theorem angleHalfJStrict : Quaternion.normSq angleHalfJ < 1 := by
  norm_num [Quaternion.normSq_def']

private theorem forwardComponent : signedTangent angleHalfI angleHalfJ 2 = -(1 / 4 : ℝ) := by
  rw [signedTangent_eq _ _ rfl rfl angleHalfIStrict angleHalfJStrict]
  norm_num [xyz, PiLp.inner_apply, Fin.sum_univ_three, PiLp.smul_apply, cross_apply]

private theorem reversedComponent : signedTangent angleHalfJ angleHalfI 2 = (1 / 4 : ℝ) := by
  rw [signedTangent_eq _ _ rfl rfl angleHalfJStrict angleHalfIStrict]
  norm_num [xyz, PiLp.inner_apply, Fin.sum_univ_three, PiLp.smul_apply, cross_apply]

private theorem signedReversedRejected : ¬ signedArena.Law signedReversed := by
  intro law
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := law angleHalfI angleHalfJ rfl rfl angleHalfIStrict angleHalfJStrict
  have same : signedTangent angleHalfJ angleHalfI = signedTangent angleHalfI angleHalfJ :=
    h.trans (signedTangent_eq _ _ rfl rfl angleHalfIStrict angleHalfJStrict).symm
  have component := congrArg (fun x : BlochVec => x 2) same
  rw [reversedComponent, forwardComponent] at component
  norm_num at component

private theorem signedDepends : ObservationalDependence signedSignature signedActual := by
  intro role
  cases role
  refine ⟨angleHalfI, angleHalfJ, 0, ?_⟩
  intro same
  have component := congrArg (fun x : BlochVec => x 2) same
  change signedTangent angleHalfI angleHalfJ 2 = signedTangent angleHalfI 0 2 at component
  rw [forwardComponent, signedTangent_eq _ _ rfl (by simp) angleHalfIStrict (by simp)] at component
  norm_num [xyz, PiLp.inner_apply, Fin.sum_univ_three, PiLp.smul_apply, cross_apply] at component

def signedHalfAngleSource : Registration signedArena (type_of% (@ordered_signed_half_angle)) where
  actual := signedActual
  bridge := Iff.rfl
  variation := ⟨@ordered_signed_half_angle, signedReversed, signedReversedRejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    signedArena.Law signedActual signedReversed signedReversedRejected
  dependence := signedDepends

def signedHalfAngleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ordered_signed_half_angle) (Realization signedSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction.ordered_signed_half_angle.__information_unit
  realizationName := ``signedHalfAngleSource
  realizationSource := none
  generated := false
  arena := .source ⟨signedArena⟩
  objectArena := .source ⟨signedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source signedArena ⟨signedHalfAngleSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signedSignature (fun _ => signedTangent) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction
