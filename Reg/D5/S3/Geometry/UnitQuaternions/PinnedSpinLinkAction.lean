import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
import Reg.Support.SingleDependentReadout

/-! Observe the actual weighted action of the three free path lifts. -/

set_option autoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction

open _root_.D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open scoped Quaternion InnerProductSpace

noncomputable section

private abbrev actionSignature := signature Unit (fun _ => PathLifts) (fun _ => ℝ)

private def actionActual : Realization actionSignature :=
  realize actionSignature (fun _ _ s => fixedAction3432 s) (fun e => nomatch e)

private def actionBad : Realization actionSignature :=
  realize actionSignature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev actionArena : Arena where
  signature := actionSignature
  Law R := ∀ s : PathLifts,
    let value := R.readout () () s
    (10603 / 15600 : ℝ) ≤ value ∧
      (value = 10603 / 15600 ↔
        sameRotation s.u witnessU ∧ sameRotation s.v witnessV ∧ sameRotation s.w witnessW)

private theorem actionBad_fails : ¬ actionArena.Law actionBad := by
  intro law
  have h : (10603 / 15600 : ℝ) ≤ -1 := (law ⟨pinA, pinA, pinA⟩).1
  norm_num at h

private theorem actionChanges :
    fixedAction3432 ⟨witnessU, witnessV, witnessW⟩ ≠ fixedAction3432 ⟨pinA, pinA, pinA⟩ := by
  simpa only [fixedAction3432, fixedAction3432_witness_value, fixedAction3432_coincident_value]
    using (by norm_num : (10603 / 15600 : ℝ) ≠ 576 / 625)

def actionEvidence : Registration actionArena (type_of% @fixedAction3432_global_minimum) where
  actual := actionActual
  bridge := Iff.rfl
  variation := ⟨fixedAction3432_global_minimum, actionBad, actionBad_fails⟩
  sensitivity := sensitivity actionArena.Law actionActual actionBad actionBad_fails
  dependence := fun _ => ⟨(), ⟨witnessU, witnessV, witnessW⟩, ⟨pinA, pinA, pinA⟩, actionChanges⟩

def actionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixedAction3432_global_minimum) (Realization actionSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction.fixedAction3432_global_minimum.__information_unit
  realizationName := ``actionEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨actionArena⟩
  objectArena := .source ⟨actionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source actionArena ⟨actionEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize actionSignature (fun _ _ s => fixedAction3432 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev acuteActionArena : Arena where
  signature := actionSignature
  Law R := ∀ (s : PathLifts) (_ : middleSeparation s ≤ pinSeparation),
    let value := R.readout () () s
    (10603 / 15600 : ℝ) ≤ value ∧
      (value = 10603 / 15600 ↔
        sameRotation s.u witnessU ∧ sameRotation s.v witnessV ∧ sameRotation s.w witnessW)

private theorem coincident_is_acute :
    middleSeparation ⟨pinA, pinA, pinA⟩ ≤ pinSeparation := by
  open scoped Quaternion InnerProductSpace in
  have h : middleSeparation ⟨pinA, pinA, pinA⟩ = 0 := by
    unfold middleSeparation PositiveWeightComparison.projectiveAngle
    rw [real_inner_self_eq_norm_sq, Omega.Geometry.UnitQuaternion.norm_coe]
    norm_num
  rw [h]
  exact optimalSeparation_pos.le.trans optimalSeparation_lt_pinSeparation.le

private theorem acuteActionBad_fails : ¬ acuteActionArena.Law actionBad := by
  intro law
  have h : (10603 / 15600 : ℝ) ≤ -1 :=
    (law ⟨pinA, pinA, pinA⟩ coincident_is_acute).1
  norm_num at h

def acuteActionEvidence :
    Registration acuteActionArena (type_of% @fixedAction3432_acute_minimum) where
  actual := actionActual
  bridge := Iff.rfl
  variation := ⟨fixedAction3432_acute_minimum, actionBad, acuteActionBad_fails⟩
  sensitivity := sensitivity acuteActionArena.Law actionActual actionBad acuteActionBad_fails
  dependence := actionEvidence.dependence

def acuteActionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixedAction3432_acute_minimum) (Realization actionSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction.fixedAction3432_acute_minimum.__information_unit
  realizationName := ``acuteActionEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨acuteActionArena⟩
  objectArena := .source ⟨acuteActionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source acuteActionArena ⟨acuteActionEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize actionSignature (fun _ _ s => fixedAction3432 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev reducedActionSignature := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def reducedActionActual : Realization reducedActionSignature :=
  realize reducedActionSignature (fun _ _ d => reducedAction d) (fun e => nomatch e)

private def reducedActionRejected : Realization reducedActionSignature :=
  realize reducedActionSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev reducedActionArena : Arena where
  signature := reducedActionSignature
  Law R := R.readout () () optimalSeparation = 10603 / 15600

private theorem reducedActionRejected_fails : ¬ reducedActionArena.Law reducedActionRejected := by
  change ¬ ((0 : ℝ) = 10603 / 15600)
  norm_num

private theorem reducedAction_at_zero : reducedAction 0 = 32 / 39 := by
  have hsin : Real.sin pinSeparation = 24 / 25 := by
    rw [pinSeparation, Real.sin_arccos, ← Real.sqrt_sq (show (0 : ℝ) ≤ 24 / 25 by norm_num)]
    congr 1
    norm_num
  have hamp : PositiveWeightComparison.splitAmplitude (625 / 429) 1 pinSeparation =
      350 / 429 := by
    rw [PositiveWeightComparison.splitAmplitude, hsin,
      ← Real.sqrt_sq (show (0 : ℝ) ≤ 350 / 429 by norm_num)]
    congr 1
    norm_num
  have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hzero : PositiveWeightComparison.splitAmplitude 1 1 0 = 2 := by
    norm_num [PositiveWeightComparison.splitAmplitude, hsqrt]
  unfold reducedAction
  rw [sub_zero]
  unfold PositiveWeightComparison.splitMinimum
  rw [hamp, hzero]
  norm_num [PositiveWeightComparison.defect]

private def reducedActionOptimumEvidence :
    Registration reducedActionArena (type_of% @reducedAction_optimum) where
  actual := reducedActionActual
  bridge := Iff.rfl
  variation := ⟨reducedAction_optimum, reducedActionRejected, reducedActionRejected_fails⟩
  sensitivity := sensitivity reducedActionArena.Law reducedActionActual reducedActionRejected
    reducedActionRejected_fails
  dependence := by
    intro _
    refine ⟨(), optimalSeparation, 0, ?_⟩
    change reducedAction optimalSeparation ≠ reducedAction 0
    rw [reducedAction_optimum, reducedAction_at_zero]
    norm_num

private def reducedActionOptimumAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reducedAction_optimum) (Realization reducedActionSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction.reducedAction_optimum.__information_unit
  realizationName := ``reducedActionOptimumEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨reducedActionArena⟩
  objectArena := .source ⟨reducedActionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source reducedActionArena ⟨reducedActionOptimumEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reducedActionSignature (fun _ _ d => reducedAction d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open scoped Quaternion in
private abbrev witnessValueSignature :=
  signature Unit (fun _ => unitary ℍ[ℝ]) (fun _ => ℝ)

private def witnessValueActual : Realization witnessValueSignature :=
  realize witnessValueSignature (fun _ _ w => fixedAction pinA pinB witnessU witnessV w)
    (fun e => nomatch e)

private def witnessValueRejected : Realization witnessValueSignature :=
  realize witnessValueSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev witnessValueArena : Arena where
  signature := witnessValueSignature
  Law R := R.readout () () witnessW = 10603 / 15600

private theorem witnessValueRejected_fails : ¬ witnessValueArena.Law witnessValueRejected := by
  change ¬ ((0 : ℝ) = 10603 / 15600)
  norm_num

private theorem witnessValue_at_pinB :
    fixedAction pinA pinB witnessU witnessV pinB = 10306 / 6825 := by
  obtain ⟨h01, _, _, h13, _⟩ := fixedAction3432_witness_faceDefects
  have h02 : faceDefect witnessU pinB = 1 / 2 := by
    unfold witnessU pinB
    rw [faceDefect_planeUnit]
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 50 by norm_num)
    ring_nf at h ⊢
    linarith
  have h12 : faceDefect witnessV pinB = 16 / 25 := by
    norm_num [witnessV, pinB, faceDefect_planeUnit]
  have h24 : faceDefect pinB pinB = 0 := by
    norm_num [pinB, faceDefect_planeUnit]
  norm_num [fixedAction, h01, h02, h12, h13, h24]

private def witnessValueEvidence :
    Registration witnessValueArena (type_of% @fixedAction3432_witness_value) where
  actual := witnessValueActual
  bridge := Iff.rfl
  variation := ⟨fixedAction3432_witness_value, witnessValueRejected, witnessValueRejected_fails⟩
  sensitivity := sensitivity witnessValueArena.Law witnessValueActual witnessValueRejected
    witnessValueRejected_fails
  dependence := by
    intro _
    refine ⟨(), witnessW, pinB, ?_⟩
    change fixedAction pinA pinB witnessU witnessV witnessW ≠
      fixedAction pinA pinB witnessU witnessV pinB
    rw [fixedAction3432_witness_value, witnessValue_at_pinB]
    norm_num

private def witnessValueAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixedAction3432_witness_value) (Realization witnessValueSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction.fixedAction3432_witness_value.__information_unit
  realizationName := ``witnessValueEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨witnessValueArena⟩
  objectArena := .source ⟨witnessValueArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source witnessValueArena ⟨witnessValueEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize witnessValueSignature
    (fun _ _ w => fixedAction pinA pinB witnessU witnessV w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



open scoped Quaternion in
private abbrev coincidentSignature := signature Unit (fun _ => unitary ℍ[ℝ]) (fun _ => ℝ)

private def coincidentActual : Realization coincidentSignature :=
  realize coincidentSignature (fun _ _ w => fixedAction pinA pinB pinA pinA w)
    (fun e => nomatch e)

private def coincidentRejected : Realization coincidentSignature :=
  realize coincidentSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev coincidentArena : Arena where
  signature := coincidentSignature
  Law R := R.readout () () pinA = 576 / 625

private theorem coincidentRejected_fails :
    ¬ coincidentArena.Law coincidentRejected := by
  change ¬ ((0 : ℝ) = 576 / 625)
  norm_num

private theorem coincident_at_pinB :
    fixedAction pinA pinB pinA pinA pinB = 9132 / 4375 := by
  unfold fixedAction pinA pinB
  norm_num [faceDefect_planeUnit]

private def coincidentEvidence :
    Registration coincidentArena (type_of% @fixedAction3432_coincident_value) where
  actual := coincidentActual
  bridge := Iff.rfl
  variation :=
    ⟨fixedAction3432_coincident_value, coincidentRejected, coincidentRejected_fails⟩
  sensitivity := sensitivity coincidentArena.Law coincidentActual coincidentRejected
    coincidentRejected_fails
  dependence := by
    intro _
    refine ⟨(), pinA, pinB, ?_⟩
    change fixedAction pinA pinB pinA pinA pinA ≠ fixedAction pinA pinB pinA pinA pinB
    rw [fixedAction3432_coincident_value, coincident_at_pinB]
    norm_num

private def coincidentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixedAction3432_coincident_value) (Realization coincidentSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction.fixedAction3432_coincident_value.__information_unit
  realizationName := ``coincidentEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨coincidentArena⟩
  objectArena := .source ⟨coincidentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coincidentArena ⟨coincidentEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coincidentSignature
    (fun _ _ w => fixedAction pinA pinB pinA pinA w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open scoped Quaternion

private abbrev SpinLink := unitary ℍ[ℝ]

private abbrev fixedActionParams := Σ _ : SpinLink, Σ _ : SpinLink, Σ _ : SpinLink, SpinLink

private abbrev fixedActionSignature :=
  signature fixedActionParams (fun _ => SpinLink) (fun _ => ℝ)

private def fixedActionActual : Realization fixedActionSignature :=
  realize fixedActionSignature
    (fun _ p w => fixedAction p.1 p.2.1 p.2.2.1 p.2.2.2 w) (fun e => nomatch e)

private def fixedActionFrozenLink : Realization fixedActionSignature :=
  realize fixedActionSignature
    (fun _ p _ => fixedAction p.1 p.2.1 p.2.2.1 p.2.2.2 pinA) (fun e => nomatch e)

private abbrev fixedActionArena : Arena where
  signature := fixedActionSignature
  Law R := ∀ A B u v w : SpinLink,
    R.readout () ⟨A, B, u, v⟩ w =
      PositiveWeightComparison.action 1 1 (425 / 336) (625 / 429) 1
        (A : ℍ[ℝ]) (B : ℍ[ℝ]) (u : ℍ[ℝ]) (v : ℍ[ℝ]) (w : ℍ[ℝ])

private theorem fixedAction_changes_at_fifth_link :
    fixedAction pinA pinB pinA pinA pinA ≠ fixedAction pinA pinB pinA pinA pinB := by
  rw [fixedAction3432_coincident_value, coincident_at_pinB]
  norm_num

private theorem fixedActionFrozenLink_fails :
    ¬ fixedActionArena.Law fixedActionFrozenLink := by
  intro law
  have frozen := law pinA pinB pinA pinA pinB
  have actual := fixedAction_eq_action pinA pinB pinA pinA pinB
  exact fixedAction_changes_at_fifth_link (frozen.trans actual.symm)

private def fixedActionEquivalenceEvidence :
    Registration fixedActionArena (type_of% @fixedAction_eq_action) where
  actual := fixedActionActual
  bridge := Iff.rfl
  variation := ⟨fixedAction_eq_action, fixedActionFrozenLink, fixedActionFrozenLink_fails⟩
  sensitivity :=
    sensitivity fixedActionArena.Law fixedActionActual fixedActionFrozenLink fixedActionFrozenLink_fails
  dependence := fun _ =>
    ⟨⟨pinA, pinB, pinA, pinA⟩, pinA, pinB, fixedAction_changes_at_fifth_link⟩

private def fixedActionEquivalenceAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@fixedAction_eq_action) (Realization fixedActionSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction.fixedAction_eq_action.__information_unit
  realizationName := ``fixedActionEquivalenceEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨fixedActionArena⟩
  objectArena := .source ⟨fixedActionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fixedActionArena ⟨fixedActionEquivalenceEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  -- Discovery reads the enrolled realize application directly.
  readout := some (realize fixedActionSignature
    (fun _ p w => fixedAction p.1 p.2.1 p.2.2.1 p.2.2.2 w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  -- Select the left side of the equality under the five quantified links.
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

local notation "U" => unitary ℍ[ℝ]

private def observeOrderedLoop (p q : U) : ℝ :=
  (((q⁻¹ * p : U) : ℍ[ℝ]).re)

private abbrev loopSignature := signature U (fun _ => U) (fun _ => ℝ)

private def loopActual : Realization loopSignature :=
  realize loopSignature (fun _ => observeOrderedLoop) (fun e => nomatch e)

private def loopZero : Realization loopSignature :=
  realize loopSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev loopArena : Arena where
  signature := loopSignature
  Law R := ∀ p q : U, R.readout () p q = ⟪(p : ℍ[ℝ]), (q : ℍ[ℝ])⟫_ℝ

private def positiveLift : U := planeUnit 1 0 (by norm_num)
private def negativeLift : U := planeUnit (-1) 0 (by norm_num)

private theorem signedLoopWitness :
    observeOrderedLoop positiveLift positiveLift = 1 ∧
    observeOrderedLoop positiveLift negativeLift = -1 := by
  constructor
  · rw [observeOrderedLoop, orderedLoop_re, real_inner_self_eq_norm_sq,
      Omega.Geometry.UnitQuaternion.norm_coe]
    norm_num
  · rw [observeOrderedLoop, orderedLoop_re]
    norm_num [positiveLift, negativeLift, planeUnit, Quaternion.inner_def]

private theorem loopZeroFails : ¬ loopArena.Law loopZero := by
  intro law
  have h := (orderedLoop_re positiveLift positiveLift).trans (law positiveLift positiveLift).symm
  change observeOrderedLoop positiveLift positiveLift = 0 at h
  rw [signedLoopWitness.1] at h
  norm_num at h

private theorem loopDepends : ObservationalDependence loopSignature loopActual := by
  intro _
  refine ⟨positiveLift, positiveLift, negativeLift, ?_⟩
  change observeOrderedLoop positiveLift positiveLift ≠ observeOrderedLoop positiveLift negativeLift
  rw [signedLoopWitness.1, signedLoopWitness.2]
  norm_num

private def orderedLoopEvidence : Registration loopArena (type_of% @orderedLoop_re) where
  actual := loopActual
  bridge := Iff.rfl
  variation := ⟨orderedLoop_re, loopZero, loopZeroFails⟩
  sensitivity := sensitivity loopArena.Law loopActual loopZero loopZeroFails
  dependence := loopDepends

private def orderedLoopAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@orderedLoop_re) (Realization loopSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction.orderedLoop_re.__information_unit
  realizationName := ``orderedLoopEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨loopArena⟩
  objectArena := .source ⟨loopArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source loopArena ⟨orderedLoopEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize loopSignature (fun _ => observeOrderedLoop) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
