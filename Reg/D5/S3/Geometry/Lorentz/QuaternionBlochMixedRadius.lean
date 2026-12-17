import D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadius
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Typed source registration for the physically attained mixed-radius maximum. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadius
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.Aligned (ordered gain axial transverse aligned_normalized alignedMap axialDen)
open LeanInformationAudit
open scoped InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadius

noncomputable section

private abbrev Parameters := Sigma (fun _ : BlochVec => Sigma (fun _ : ℝ => ℝ))

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters
    (fun _ => BlochVec) (fun _ => BlochVec)

private def actual : Realization signature :=
  realize signature (fun _ p x => blochFilter (ordered p.1 p.2.1 p.2.2) x)
    (fun e => nomatch e)

private def law (R : Realization signature) : Prop :=
  ∀ (e j : BlochVec), ‖e‖ = 1 → ‖j‖ = 1 → ⟪e, j⟫_ℝ = 0 →
    ∀ (a b A B : ℝ), 0 ≤ a → a < 1 → 0 ≤ b → b < 1 →
      0 ≤ B → B < A → A ≤ 1 →
    let f := fun x : BlochVec => R.readout () ⟨e, a, b⟩ x
    let k := axial (gain a b)
    let h := transverse (gain a b)
    ∃ p ∈ circle A, ∃ q ∈ circle B,
      (∀ r ∈ circle A, ∀ s ∈ circle B, quotient k h r s ≤ quotient k h p q) ∧
      IsGreatest {L : ℝ | ∃ x y : BlochVec, ‖x‖ = A ∧ ‖y‖ = B ∧
        L = ‖f x - f y‖ / ‖x - y‖}
        (Real.sqrt (quotient k h p q))

private abbrev arena : Arena := ⟨signature, law⟩

/-- The physical input is replaced by the maximally mixed state before the
same ordered, normalized congruence. -/
private def centerReplacement : Realization signature :=
  realize signature (fun _ p _ => blochFilter (ordered p.1 p.2.1 p.2.2) 0)
    (fun e => nomatch e)

private def axis : BlochVec := EuclideanSpace.single 2 1
private def meridianAxis : BlochVec := EuclideanSpace.single 0 1

private theorem axes_orthonormal :
    ‖axis‖ = 1 ∧ ‖meridianAxis‖ = 1 ∧ ⟪axis, meridianAxis⟫_ℝ = 0 := by
  let ho : Orthonormal ℝ (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  exact ⟨ho.norm_eq_one 2, ho.norm_eq_one 0,
    ho.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0)⟩

private theorem identity_on_ball (x : BlochVec) (hx : ‖x‖ ≤ 1) :
    blochFilter (ordered axis 0 0) x = x := by
  have h := (aligned_normalized axis axes_orthonormal.1 0 0 le_rfl zero_lt_one
    le_rfl zero_lt_one x hx).2
  simpa [gain, axial, transverse, alignedMap, axialDen] using h

private def witnessX : BlochVec := (1 / 2 : ℝ) • axis
private def witnessY : BlochVec := (1 / 4 : ℝ) • axis

private theorem witness_radii :
    ‖witnessX‖ = 1 / 2 ∧ ‖witnessY‖ = 1 / 4 := by
  constructor <;> norm_num [witnessX, witnessY, norm_smul, axes_orthonormal.1]

/-- Both states have strictly positive, unequal, admissible radii. -/
theorem physicalVariation_distinguishes :
    let f := fun x : BlochVec => actual.readout () ⟨axis, 0, 0⟩ x
    let g := fun x : BlochVec => centerReplacement.readout () ⟨axis, 0, 0⟩ x
    ‖f witnessX - f witnessY‖ / ‖witnessX - witnessY‖ = 1 ∧
    ‖g witnessX - g witnessY‖ / ‖witnessX - witnessY‖ = 0 := by
  dsimp only
  have hg : 0 < ‖witnessX - witnessY‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hnorm := congrArg norm (sub_eq_zero.mp h)
    rw [witness_radii.1, witness_radii.2] at hnorm
    norm_num at hnorm
  constructor
  · change ‖blochFilter (ordered axis 0 0) witnessX -
      blochFilter (ordered axis 0 0) witnessY‖ / ‖witnessX - witnessY‖ = 1
    rw [identity_on_ball witnessX (by rw [witness_radii.1]; norm_num),
      identity_on_ball witnessY (by rw [witness_radii.2]; norm_num)]
    exact div_self hg.ne'
  · change ‖blochFilter (ordered axis 0 0) 0 -
      blochFilter (ordered axis 0 0) 0‖ / ‖witnessX - witnessY‖ = 0
    simp

private theorem centerReplacement_fails : ¬ arena.Law centerReplacement := by
  intro hlaw
  obtain ⟨p, hp, q, hq, hmax, hgreat⟩ :=
    hlaw axis meridianAxis axes_orthonormal.1 axes_orthonormal.2.1 axes_orthonormal.2.2
      0 0 (1 / 2) (1 / 4) le_rfl zero_lt_one le_rfl zero_lt_one
      (by norm_num) (by norm_num) (by norm_num)
  have hscalar :
      quotient (axial (gain 0 0)) (transverse (gain 0 0))
        (1 / 2, 0) (1 / 4, 0) = 1 := by
    have hk : axial (gain 0 0) = 0 := by norm_num [gain, axial]
    have hh : transverse (gain 0 0) = 1 := by norm_num [gain, transverse]
    rw [hk, hh]
    let d : ℝ := 1 + 0 * (1 / 2)
    let d' : ℝ := 1 + 0 * (1 / 4)
    change 1 ^ 2 * ((d' * 0 - d * 0) ^ 2 + 1 ^ 2 * (1 / 2 - 1 / 4) ^ 2) /
      ((d * d') ^ 2 * ((1 / 2 - 1 / 4) ^ 2 + (0 - 0) ^ 2)) = (1 : ℝ)
    norm_num [d, d']
  have hone := hmax (1 / 2, 0) (by norm_num [circle]) (1 / 4, 0) (by norm_num [circle])
  rw [hscalar] at hone
  obtain ⟨x, y, _, _, hL⟩ := hgreat.1
  change Real.sqrt (quotient (axial (gain 0 0)) (transverse (gain 0 0)) p q) =
    ‖blochFilter (ordered axis 0 0) 0 - blochFilter (ordered axis 0 0) 0‖ / ‖x - y‖ at hL
  simp only [sub_self, norm_zero, zero_div] at hL
  have hs := Real.sq_sqrt (le_trans zero_le_one hone)
  rw [hL] at hs
  linarith only [hs, hone]

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨axis, 0, 0⟩, witnessX, witnessY, ?_⟩
  change blochFilter (ordered axis 0 0) witnessX ≠ blochFilter (ordered axis 0 0) witnessY
  rw [identity_on_ball witnessX (by rw [witness_radii.1]; norm_num),
    identity_on_ball witnessY (by rw [witness_radii.2]; norm_num)]
  intro heq
  have h := congrArg norm heq
  rw [witness_radii.1, witness_radii.2] at h
  norm_num at h

def mixedRadiusSource : Registration arena (type_of% aligned_mixed_radius_secant) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨aligned_mixed_radius_secant, centerReplacement, centerReplacement_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity law actual
    centerReplacement centerReplacement_fails
  dependence := dependence

def mixedRadiusRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      aligned_mixed_radius_secant (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadius.aligned_mixed_radius_secant.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadius.mixedRadiusSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨mixedRadiusSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p x => blochFilter (ordered p.1 p.2.1 p.2.2) x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadius
    definition := none
    coordinates := #[0, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "value", "body"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadius
