import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.LinFu

noncomputable section


private abbrev recordSubsetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat → Nat → Bool)
    (fun _ => List Nat) (fun _ => List Nat)

private def recordSubsetActual : Realization recordSubsetSignature :=
  realize recordSubsetSignature (fun _ cmp w => rightRecords cmp w) (fun e => nomatch e)

private def recordSubsetRejected : Realization recordSubsetSignature :=
  realize recordSubsetSignature (fun _ _ _ => [0]) (fun e => nomatch e)

private abbrev recordSubsetArena : Arena where
  signature := recordSubsetSignature
  Law r := ∀ (cmp : Nat → Nat → Bool) (w : List Nat), r.readout () cmp w ⊆ w

private theorem recordSubsetRejects : ¬ recordSubsetArena.Law recordSubsetRejected := by
  intro h
  have he : ([0] : List Nat) ⊆ [] := h (fun _ _ => true) []
  have hm : 0 ∈ ([] : List Nat) := he (by simp)
  simp at hm

def recordSubsetFamily : Registration recordSubsetArena (type_of% @rightRecords_subset) where
  actual := recordSubsetActual
  bridge := Iff.rfl
  variation := ⟨@rightRecords_subset, recordSubsetRejected, recordSubsetRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    recordSubsetArena.Law recordSubsetActual recordSubsetRejected recordSubsetRejects
  dependence := by
    intro role
    cases role
    exact ⟨fun _ _ => true, [], [2], by decide⟩

private abbrev mappedRecordsSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat → Nat → Bool)
    (fun _ => List Nat) (fun _ => List Nat)

private def mappedRecordsActual : Realization mappedRecordsSignature :=
  realize mappedRecordsSignature (fun _ cmp w => rightRecords cmp w) (fun e => nomatch e)

private def mappedRecordsRejected : Realization mappedRecordsSignature :=
  realize mappedRecordsSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev mappedRecordsArena : Arena where
  signature := mappedRecordsSignature
  Law r := ∀ (cmp : Nat → Nat → Bool) {f : Nat → Nat} {w : List Nat},
          (∀ x ∈ w, ∀ y ∈ w, cmp (f x) (f y) = cmp x y) →
          r.readout () cmp (w.map f) = (rightRecords cmp w).map f

private theorem mappedRecordsRejects : ¬ mappedRecordsArena.Law mappedRecordsRejected := by
  intro h
  have he : ([] : List Nat) = [2] :=
    h (fun _ _ => true) (f := id) (w := [2]) (by simp)
  cases he

def mappedRecordsFamily : Registration mappedRecordsArena (type_of% @rightRecords_map) where
  actual := mappedRecordsActual
  bridge := Iff.rfl
  variation := ⟨@rightRecords_map, mappedRecordsRejected, mappedRecordsRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    mappedRecordsArena.Law mappedRecordsActual mappedRecordsRejected mappedRecordsRejects
  dependence := by
    intro role
    cases role
    exact ⟨fun _ _ => true, [], [2], by decide⟩

private abbrev rightMinimaSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => Nat)

private def rightMinimaActual : Realization rightMinimaSignature :=
  realize rightMinimaSignature (fun _ _ w => rmin w) (fun e => nomatch e)

private def rightMinimaRejected : Realization rightMinimaSignature :=
  realize rightMinimaSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev rightMinimaArena : Arena where
  signature := rightMinimaSignature
  Law r := ∀ {L R : List Nat}, (∀ x ∈ L, 1 < x) → (∀ x ∈ R, 1 < x) →
          r.readout () () (Splice L R) = rmin R + 1

private theorem rightMinimaRejects : ¬ rightMinimaArena.Law rightMinimaRejected := by
  intro h
  have he : 0 = 1 := h (L := []) (R := []) (by simp) (by simp)
  cases he

def rightMinimaFamily : Registration rightMinimaArena (type_of% @plain_rmin_splice) where
  actual := rightMinimaActual
  bridge := Iff.rfl
  variation := ⟨@plain_rmin_splice, rightMinimaRejected, rightMinimaRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    rightMinimaArena.Law rightMinimaActual rightMinimaRejected rightMinimaRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [2], by decide⟩

private abbrev leftMinimaSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => Nat)

private def leftMinimaActual : Realization leftMinimaSignature :=
  realize leftMinimaSignature (fun _ _ w => lmin w) (fun e => nomatch e)

private def leftMinimaRejected : Realization leftMinimaSignature :=
  realize leftMinimaSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev leftMinimaArena : Arena where
  signature := leftMinimaSignature
  Law r := ∀ {L R : List Nat}, (∀ x ∈ L, 1 < x) → (∀ x ∈ R, 1 < x) →
          r.readout () () (Splice L R) = lmin L + 1

private theorem leftMinimaRejects : ¬ leftMinimaArena.Law leftMinimaRejected := by
  intro h
  have he : 0 = 1 := h (L := []) (R := []) (by simp) (by simp)
  cases he

def leftMinimaFamily : Registration leftMinimaArena (type_of% @plain_lmin_splice) where
  actual := leftMinimaActual
  bridge := Iff.rfl
  variation := ⟨@plain_lmin_splice, leftMinimaRejected, leftMinimaRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    leftMinimaArena.Law leftMinimaActual leftMinimaRejected leftMinimaRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [2], by decide⟩

private abbrev spliceAscentsSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => Nat)

private def spliceAscentsActual : Realization spliceAscentsSignature :=
  realize spliceAscentsSignature (fun _ _ w => asc w) (fun e => nomatch e)

private def spliceAscentsRejected : Realization spliceAscentsSignature :=
  realize spliceAscentsSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev spliceAscentsArena : Arena where
  signature := spliceAscentsSignature
  Law r := ∀ {L R : List Nat}, (∀ x ∈ L, 1 < x) → (∀ x ∈ R, 1 < x) →
          r.readout () () (Splice L R) = asc L + asc R + (if R = [] then 0 else 1)

private theorem spliceAscentsRejects : ¬ spliceAscentsArena.Law spliceAscentsRejected := by
  intro h
  have he : 0 = 1 := h (L := []) (R := [2]) (by simp) (by simp)
  cases he

def spliceAscentsFamily : Registration spliceAscentsArena (type_of% @plain_asc_splice) where
  actual := spliceAscentsActual
  bridge := Iff.rfl
  variation := ⟨@plain_asc_splice, spliceAscentsRejected, spliceAscentsRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    spliceAscentsArena.Law spliceAscentsActual spliceAscentsRejected spliceAscentsRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [2, 3], by decide⟩

private abbrev upperLabelSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => Nat)

private def upperLabelActual : Realization upperLabelSignature :=
  realize upperLabelSignature (fun _ _ w => maxLabel w) (fun e => nomatch e)

private def upperLabelRejected : Realization upperLabelSignature :=
  realize upperLabelSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev upperLabelArena : Arena where
  signature := upperLabelSignature
  Law r := ∀ (w : List Nat) {x : Nat}, x ∈ w → x ≤ r.readout () () w

private theorem upperLabelRejects : ¬ upperLabelArena.Law upperLabelRejected := by
  intro h
  have he : 2 ≤ 0 := h [2] (x := 2) (by simp)
  omega

def upperLabelFamily : Registration upperLabelArena (type_of% @le_maxLabel) where
  actual := upperLabelActual
  bridge := Iff.rfl
  variation := ⟨@le_maxLabel, upperLabelRejected, upperLabelRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    upperLabelArena.Law upperLabelActual upperLabelRejected upperLabelRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [2], [4], by decide⟩

private abbrev maximumMemberSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => Nat)

private def maximumMemberActual : Realization maximumMemberSignature :=
  realize maximumMemberSignature (fun _ _ w => maxLabel w) (fun e => nomatch e)

private def maximumMemberRejected : Realization maximumMemberSignature :=
  realize maximumMemberSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev maximumMemberArena : Arena where
  signature := maximumMemberSignature
  Law r := ∀ {w : List Nat}, w ≠ [] → r.readout () () w ∈ w

private theorem maximumMemberRejects : ¬ maximumMemberArena.Law maximumMemberRejected := by
  intro h
  have he : 0 ∈ ([2] : List Nat) := h (w := [2]) (by simp)
  simp at he

def maximumMemberFamily : Registration maximumMemberArena (type_of% @maxLabel_mem) where
  actual := maximumMemberActual
  bridge := Iff.rfl
  variation := ⟨@maxLabel_mem, maximumMemberRejected, maximumMemberRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    maximumMemberArena.Law maximumMemberActual maximumMemberRejected maximumMemberRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [2], [4], by decide⟩

private abbrev shuffleThresholdSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => Nat)

private def shuffleThresholdActual : Realization shuffleThresholdSignature :=
  realize shuffleThresholdSignature (fun _ _ R => maxLabel R) (fun e => nomatch e)

private def shuffleThresholdRejected : Realization shuffleThresholdSignature :=
  realize shuffleThresholdSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev shuffleThresholdArena : Arena where
  signature := shuffleThresholdSignature
  Law r := ∀ {L R : List Nat}, R ≠ [] →
          (ShuffleBound L R ↔ AscentsAbove (r.readout () () R) L)

private theorem shuffleThresholdRejects : ¬ shuffleThresholdArena.Law shuffleThresholdRejected := by
  intro h
  have ha : AscentsAbove 0 [2, 3] := by
    intro i hi _
    change i + 1 < 2 at hi
    have he : i = 0 := by omega
    subst i
    decide
  have he : ShuffleBound [2, 3] [4] :=
    (h (L := [2, 3]) (R := [4]) (by simp)).mpr ha
  have hf : 4 < 3 := he 4 (by simp) 0 (by decide) (by decide)
  omega

def shuffleThresholdFamily : Registration shuffleThresholdArena (type_of% @shuffleBound_iff_maxLabel) where
  actual := shuffleThresholdActual
  bridge := Iff.rfl
  variation := ⟨@shuffleBound_iff_maxLabel, shuffleThresholdRejected, shuffleThresholdRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    shuffleThresholdArena.Law shuffleThresholdActual shuffleThresholdRejected shuffleThresholdRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [2], [4], by decide⟩

private abbrev thresholdMaximaSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat)
    (fun _ => List Nat) (fun _ => Nat)

private def thresholdMaximaActual : Realization thresholdMaximaSignature :=
  realize thresholdMaximaSignature (fun _ t w => rmaxAbove t w) (fun e => nomatch e)

private def thresholdMaximaRejected : Realization thresholdMaximaSignature :=
  realize thresholdMaximaSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev thresholdMaximaArena : Arena where
  signature := thresholdMaximaSignature
  Law r := ∀ {L R : List Nat} (t : Nat), (∀ x ∈ L, 1 < x) → (∀ x ∈ R, 1 < x) →
          r.readout () t (Splice L R) =
            rmaxAbove (max t (maxLabel R)) L + rmaxAbove t R + (if R = [] ∧ t = 0 then 1 else 0)

private theorem thresholdMaximaRejects : ¬ thresholdMaximaArena.Law thresholdMaximaRejected := by
  intro h
  have he : 0 = 1 := h (L := []) (R := []) 0 (by simp) (by simp)
  cases he

def thresholdMaximaFamily : Registration thresholdMaximaArena (type_of% @plain_rmaxAbove_splice) where
  actual := thresholdMaximaActual
  bridge := Iff.rfl
  variation := ⟨@plain_rmaxAbove_splice, thresholdMaximaRejected, thresholdMaximaRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    thresholdMaximaArena.Law thresholdMaximaActual thresholdMaximaRejected thresholdMaximaRejects
  dependence := by
    intro role
    cases role
    exact ⟨0, [], [2], by decide⟩

def recordSubsetRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@rightRecords_subset) (Realization recordSubsetSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.rightRecords_subset.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics.recordSubsetFamily
  realizationSource := none
  generated := false
  arena := .source ⟨recordSubsetArena⟩
  objectArena := .source ⟨recordSubsetArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source recordSubsetArena ⟨recordSubsetFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize recordSubsetSignature (fun _ cmp w => rightRecords cmp w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics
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

def mappedRecordsRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@rightRecords_map) (Realization mappedRecordsSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.rightRecords_map.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics.mappedRecordsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨mappedRecordsArena⟩
  objectArena := .source ⟨mappedRecordsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source mappedRecordsArena ⟨mappedRecordsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize mappedRecordsSignature (fun _ cmp w => rightRecords cmp w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rightMinimaRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@plain_rmin_splice) (Realization rightMinimaSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.plain_rmin_splice.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics.rightMinimaFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rightMinimaArena⟩
  objectArena := .source ⟨rightMinimaArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rightMinimaArena ⟨rightMinimaFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rightMinimaSignature (fun _ _ w => rmin w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def leftMinimaRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@plain_lmin_splice) (Realization leftMinimaSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.plain_lmin_splice.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics.leftMinimaFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leftMinimaArena⟩
  objectArena := .source ⟨leftMinimaArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source leftMinimaArena ⟨leftMinimaFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize leftMinimaSignature (fun _ _ w => lmin w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def spliceAscentsRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@plain_asc_splice) (Realization spliceAscentsSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.plain_asc_splice.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics.spliceAscentsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨spliceAscentsArena⟩
  objectArena := .source ⟨spliceAscentsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spliceAscentsArena ⟨spliceAscentsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spliceAscentsSignature (fun _ _ w => asc w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def upperLabelRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@le_maxLabel) (Realization upperLabelSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.le_maxLabel.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics.upperLabelFamily
  realizationSource := none
  generated := false
  arena := .source ⟨upperLabelArena⟩
  objectArena := .source ⟨upperLabelArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source upperLabelArena ⟨upperLabelFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize upperLabelSignature (fun _ _ w => maxLabel w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def maximumMemberRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@maxLabel_mem) (Realization maximumMemberSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.maxLabel_mem.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics.maximumMemberFamily
  realizationSource := none
  generated := false
  arena := .source ⟨maximumMemberArena⟩
  objectArena := .source ⟨maximumMemberArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source maximumMemberArena ⟨maximumMemberFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize maximumMemberSignature (fun _ _ w => maxLabel w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def shuffleThresholdRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@shuffleBound_iff_maxLabel) (Realization shuffleThresholdSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.shuffleBound_iff_maxLabel.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics.shuffleThresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨shuffleThresholdArena⟩
  objectArena := .source ⟨shuffleThresholdArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source shuffleThresholdArena ⟨shuffleThresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shuffleThresholdSignature (fun _ _ R => maxLabel R) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def thresholdMaximaRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@plain_rmaxAbove_splice) (Realization thresholdMaximaSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.plain_rmaxAbove_splice.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics.thresholdMaximaFamily
  realizationSource := none
  generated := false
  arena := .source ⟨thresholdMaximaArena⟩
  objectArena := .source ⟨thresholdMaximaArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source thresholdMaximaArena ⟨thresholdMaximaFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdMaximaSignature (fun _ t w => rmaxAbove t w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.RecordStatistics
