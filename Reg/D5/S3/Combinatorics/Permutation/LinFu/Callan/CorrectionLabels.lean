import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.LinFu.Callan

noncomputable section

private def zeroWord : Word := ⟨0, []⟩
private def singleLeaf : Word := ⟨1, [F]⟩
private def unaryLeaf : Word := ⟨1, [B, F]⟩
private def twoLeaves : Word := ⟨2, [F, F]⟩

private theorem legalZero : Legal zeroWord := by
  simp [zeroWord, Legal, Trace, width]

private theorem legalSingle : Legal singleLeaf := by
  simp [singleLeaf, Legal, Trace, Fits, width, next, F]

private theorem legalUnary : Legal unaryLeaf := by
  simp [unaryLeaf, Legal, Trace, Fits, width, next, B, F]

private theorem legalTwo : Legal twoLeaves := by
  simp [twoLeaves, Legal, Trace, Fits, width, next, F]

private abbrev wordNatSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Word) (fun _ => Nat)

private def parentActual : Realization wordNatSignature :=
  realize wordNatSignature (fun _ _ x => parentPlusOne x) (fun e => nomatch e)

private def wordNatZero : Realization wordNatSignature :=
  realize wordNatSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev parentArena : Arena where
  signature := wordNatSignature
  Law r := ∀ {x : Word}, Legal x → x.ops ≠ [] →
    r.readout () () x = lastRight 0 1 x.root x.ops + 1

private theorem parentRejects : ¬ parentArena.Law wordNatZero := by
  intro h
  have he := h legalSingle (by simp [singleLeaf])
  change (0 : Nat) = 1 at he
  cases he

def parentFamily : Registration parentArena (type_of% @parentPlusOne_eq) where
  actual := parentActual
  bridge := Iff.rfl
  variation := ⟨parentPlusOne_eq, wordNatZero, parentRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    parentArena.Law parentActual wordNatZero parentRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), singleLeaf, unaryLeaf, by decide⟩

private abbrev lastSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => List Op) (fun _ => Option Op)

private def lastActual : Realization lastSignature :=
  realize lastSignature (fun _ _ xs => xs.getLast?) (fun e => nomatch e)

private def lastRejected : Realization lastSignature :=
  realize lastSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev lastArena : Arena where
  signature := lastSignature
  Law r := ∀ {w : Int} {xs : List Op}, xs ≠ [] → Trace w xs → width w xs = 0 →
    r.readout () () xs = some F

private theorem lastRejects : ¬ lastArena.Law lastRejected := by
  intro h
  have he := h (w := 1) (xs := [F]) (by simp) legalSingle.1 legalSingle.2
  change none = some F at he
  cases he

def lastFamily : Registration lastArena (type_of% @trace_last_leaf) where
  actual := lastActual
  bridge := Iff.rfl
  variation := ⟨trace_last_leaf, lastRejected, lastRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    lastArena.Law lastActual lastRejected lastRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [F], by decide⟩

private def firstActual : Realization wordNatSignature :=
  realize wordNatSignature (fun _ _ x => firstLeaf x) (fun e => nomatch e)

private theorem firstDependence :
    ObservationalDependence wordNatSignature firstActual := by
  intro role
  cases role
  exact ⟨(), singleLeaf, unaryLeaf, by decide⟩

private abbrev firstBoundsArena : Arena where
  signature := wordNatSignature
  Law r := ∀ {x : Word}, Legal x → x.ops ≠ [] →
    0 < r.readout () () x ∧ firstLeaf x ≤ x.ops.length

private theorem firstBoundsRejects : ¬ firstBoundsArena.Law wordNatZero := by
  intro h
  have hpos := (h legalSingle (by simp [singleLeaf])).1
  exact (Nat.lt_irrefl 0) hpos

def firstBoundsFamily : Registration firstBoundsArena (type_of% @firstLeaf_bounds) where
  actual := firstActual
  bridge := Iff.rfl
  variation := ⟨firstLeaf_bounds, wordNatZero, firstBoundsRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    firstBoundsArena.Law firstActual wordNatZero firstBoundsRejects
  dependence := firstDependence

private abbrev ThresholdParams := Σ _ : Nat, Nat

private abbrev ThresholdStates (p : ThresholdParams) :=
  {x : Word // ThresholdSource p.1 p.2 x}

private def thresholdUnary : ThresholdStates ⟨2, 0⟩ :=
  ⟨unaryLeaf, legalUnary, rfl, Nat.zero_le _, Nat.zero_lt_succ _⟩

private def thresholdTwo : ThresholdStates ⟨2, 0⟩ :=
  ⟨twoLeaves, legalTwo, rfl, Nat.zero_le _, Nat.zero_lt_succ _⟩

private abbrev correctionSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ThresholdParams ThresholdStates
    (fun _ => Word)

private def correctionActual : Realization correctionSignature :=
  realize correctionSignature (fun _ p x => correction p.2 x.val) (fun e => nomatch e)

private def correctionRejected : Realization correctionSignature :=
  realize correctionSignature (fun _ _ _ => zeroWord) (fun e => nomatch e)

private abbrev correctionArena : Arena where
  signature := correctionSignature
  Law r := ∀ {m s : Nat} (hs : s < m) (x : {x : Word // ThresholdSource m s x}),
    (thresholdEquiv m s hs x).val = r.readout () ⟨m, s⟩ x

private theorem correctionRejects : ¬ correctionArena.Law correctionRejected := by
  intro h
  have he := congrArg Word.root (h (by decide : 0 < 2) thresholdUnary)
  change (1 : Nat) = 0 at he
  cases he

def correctionFamily : Registration correctionArena (type_of% @thresholdEquiv_apply) where
  actual := correctionActual
  bridge := Iff.rfl
  variation := ⟨thresholdEquiv_apply, correctionRejected, correctionRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    correctionArena.Law correctionActual correctionRejected correctionRejects
  dependence := by
    intro role
    cases role
    refine ⟨⟨2, 0⟩, thresholdUnary, thresholdTwo, ?_⟩
    intro h
    have he := congrArg Word.root h
    change (1 : Nat) = 2 at he
    cases he

private abbrev thresholdNatSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ThresholdParams ThresholdStates
    (fun _ => Nat)

private def thresholdNatZero : Realization thresholdNatSignature :=
  realize thresholdNatSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def statisticActual : Realization thresholdNatSignature :=
  realize thresholdNatSignature (fun _ p x => C p.2 x.val) (fun e => nomatch e)

private abbrev statisticArena : Arena where
  signature := thresholdNatSignature
  Law r := ∀ {m s : Nat} (hs : s < m) (x : {x : Word // ThresholdSource m s x}),
    D s (thresholdEquiv m s hs x).val = r.readout () ⟨m, s⟩ x

private theorem statisticRejects : ¬ statisticArena.Law thresholdNatZero := by
  intro h
  have he := h (by decide : 0 < 2) thresholdUnary
  change (2 : Nat) = 0 at he
  cases he

def statisticFamily : Registration statisticArena (type_of% @threshold_stat) where
  actual := statisticActual
  bridge := Iff.rfl
  variation := ⟨threshold_stat, thresholdNatZero, statisticRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    statisticArena.Law statisticActual thresholdNatZero statisticRejects
  dependence := by
    intro role
    cases role
    exact ⟨⟨2, 0⟩, thresholdUnary, thresholdTwo, by decide⟩

private def leavesActual : Realization thresholdNatSignature :=
  realize thresholdNatSignature (fun _ _ x => leaves x.val.ops) (fun e => nomatch e)

private abbrev leavesArena : Arena where
  signature := thresholdNatSignature
  Law r := ∀ {m s : Nat} (hs : s < m) (x : {x : Word // ThresholdSource m s x}),
    leaves (thresholdEquiv m s hs x).val.ops = r.readout () ⟨m, s⟩ x

private theorem leavesRejects : ¬ leavesArena.Law thresholdNatZero := by
  intro h
  have he := h (by decide : 0 < 2) thresholdUnary
  change (1 : Nat) = 0 at he
  cases he

def leavesFamily : Registration leavesArena (type_of% @threshold_leaves) where
  actual := leavesActual
  bridge := Iff.rfl
  variation := ⟨threshold_leaves, thresholdNatZero, leavesRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    leavesArena.Law leavesActual thresholdNatZero leavesRejects
  dependence := by
    intro role
    cases role
    exact ⟨⟨2, 0⟩, thresholdUnary, thresholdTwo, by decide⟩

private def firstRejected : Realization wordNatSignature :=
  realize wordNatSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev emptyArena : Arena where
  signature := wordNatSignature
  Law r := ∀ {x : Word}, Legal x → x.ops.length = 0 →
    x = ⟨0, []⟩ ∧ r.readout () () x = 0 ∧ C 0 x = 0

private theorem emptyRejects : ¬ emptyArena.Law firstRejected := by
  intro h
  have he := (h legalZero rfl).2.1
  change (1 : Nat) = 0 at he
  cases he

def emptyFamily : Registration emptyArena (type_of% @empty_word) where
  actual := firstActual
  bridge := Iff.rfl
  variation := ⟨empty_word, firstRejected, emptyRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    emptyArena.Law firstActual firstRejected emptyRejects
  dependence := firstDependence

def parentRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@parentPlusOne_eq) (Realization wordNatSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.parentPlusOne_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels.parentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨parentArena⟩
  objectArena := .source ⟨parentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source parentArena ⟨parentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordNatSignature (fun _ _ x => parentPlusOne x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def lastRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@trace_last_leaf) (Realization lastSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.trace_last_leaf.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels.lastFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lastArena⟩
  objectArena := .source ⟨lastArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lastArena ⟨lastFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lastSignature (fun _ _ xs => xs.getLast?) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def firstBoundsRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@firstLeaf_bounds) (Realization wordNatSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.firstLeaf_bounds.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels.firstBoundsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨firstBoundsArena⟩
  objectArena := .source ⟨firstBoundsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source firstBoundsArena ⟨firstBoundsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordNatSignature (fun _ _ x => firstLeaf x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def correctionRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@thresholdEquiv_apply) (Realization correctionSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.thresholdEquiv_apply.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels.correctionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨correctionArena⟩
  objectArena := .source ⟨correctionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source correctionArena ⟨correctionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize correctionSignature (fun _ p x => correction p.2 x.val) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def statisticRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@threshold_stat) (Realization thresholdNatSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.threshold_stat.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels.statisticFamily
  realizationSource := none
  generated := false
  arena := .source ⟨statisticArena⟩
  objectArena := .source ⟨statisticArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source statisticArena ⟨statisticFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdNatSignature (fun _ p x => C p.2 x.val) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def leavesRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@threshold_leaves) (Realization thresholdNatSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.threshold_leaves.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels.leavesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leavesArena⟩
  objectArena := .source ⟨leavesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source leavesArena ⟨leavesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdNatSignature (fun _ _ x => leaves x.val.ops) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def emptyRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@empty_word) (Realization wordNatSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.empty_word.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels.emptyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨emptyArena⟩
  objectArena := .source ⟨emptyArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source emptyArena ⟨emptyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordNatSignature (fun _ _ x => firstLeaf x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.CorrectionLabels
