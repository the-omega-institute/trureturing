import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.LinFu

noncomputable section

private def leFlag : Nat → Nat → Bool
  | .zero, _ => true
  | .succ _, .zero => false
  | .succ i, .succ j => leFlag i j

private theorem leFlag_eq (i j : Nat) : leFlag i j = Nat.ble i j := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    cases j with
    | zero => rfl
    | succ j => simpa only [leFlag, Nat.ble] using ih j

private def ltFlag (i j : Nat) : Bool := leFlag (i + 1) j

private theorem ltFlag_reflects (i j : Nat) : ltFlag i j = true ↔ i < j := by
  rw [ltFlag, leFlag_eq]
  exact ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private def allBelow : Nat → (Nat → Bool) → Bool
  | .zero, _ => true
  | .succ n, test => allBelow n test && test n

private theorem allBelow_reflects (n : Nat) (test : Nat → Bool) :
    allBelow n test = true ↔ ∀ i < n, test i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hn⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hs | rfl
      · exact h i hs
      · exact hn
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)), h n (Nat.lt_succ_self n)⟩

private def forbidden (w : List Nat) (i j k : Nat) : Bool :=
  ltFlag (i + 1) j && (ltFlag j k &&
    (ltFlag (read w j) (read w i) &&
      (ltFlag (read w i) (read w (i + 1)) && ltFlag (read w (i + 1)) (read w k))))

private theorem forbidden_reflects (w : List Nat) (i j k : Nat) :
    forbidden w i j k = true ↔
      i + 1 < j ∧ j < k ∧
        (read w j < read w i ∧ read w i < read w (i + 1) ∧ read w (i + 1) < read w k) := by
  simp only [forbidden, Bool.and_eq_true, ltFlag_reflects]

private def avoidanceFlag (w : List Nat) : Bool :=
  allBelow w.length fun i =>
    allBelow w.length fun j =>
      allBelow w.length fun k => !(forbidden w i j k)

private theorem avoidanceFlag_reflects (w : List Nat) :
    avoidanceFlag w = true ↔ Avoid2314 w := by
  simp only [avoidanceFlag, allBelow_reflects]
  constructor
  · intro h i j k hij hjk hk hvalues
    have hn := h i (by omega) j (by omega) k hk
    have hy := (forbidden_reflects w i j k).mpr ⟨hij, hjk, hvalues⟩
    rw [hy] at hn
    contradiction
  · intro h i _ j _ k hk
    cases hf : forbidden w i j k with
    | false => rfl
    | true =>
      obtain ⟨hij, hjk, hvalues⟩ := (forbidden_reflects w i j k).mp hf
      exact (h i j k hij hjk hk hvalues).elim

/-- Constructive decision for the exact adjacent-23 avoidance predicate. -/
def avoidanceDecision (w : List Nat) : Decidable (Avoid2314 w) :=
  ⟨avoidanceFlag w, by
    cases h : avoidanceFlag w with
    | false =>
      intro ha
      exact Bool.noConfusion (h.symm.trans ((avoidanceFlag_reflects w).mpr ha))
    | true => exact (avoidanceFlag_reflects w).mp h⟩

private theorem avoidsEmpty : Avoid2314 [] := by
  intro i j k hij hjk hk
  simp at hk

private theorem forbiddenOccurrence : ¬ Avoid2314 [2, 3, 1, 4] := by
  intro h
  exact h 0 2 3 (by decide) (by decide) (by decide) (by decide)

private theorem avoidanceDecisionsDiffer :
    @decide (Avoid2314 []) (avoidanceDecision _) ≠
      @decide (Avoid2314 [2, 3, 1, 4]) (avoidanceDecision _) := by
  simp [avoidsEmpty, forbiddenOccurrence]

private abbrev spliceLengthSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (List Nat)
    (fun _ => List Nat) (fun _ => Nat)

private def spliceLengthActual : Realization spliceLengthSignature :=
  realize spliceLengthSignature (fun _ L R => (Splice L R).length) (fun e => nomatch e)

private def spliceLengthRejected : Realization spliceLengthSignature :=
  realize spliceLengthSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev spliceLengthArena : Arena where
  signature := spliceLengthSignature
  Law r := ∀ (L R : List Nat), r.readout () L R = L.length + 1 + R.length

private theorem spliceLengthRejects : ¬ spliceLengthArena.Law spliceLengthRejected := by
  intro h
  have he : 0 = 1 := h [] []
  cases he

def spliceLengthFamily : Registration spliceLengthArena (type_of% @length_splice) where
  actual := spliceLengthActual
  bridge := Iff.rfl
  variation := ⟨@length_splice, spliceLengthRejected, spliceLengthRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    spliceLengthArena.Law spliceLengthActual spliceLengthRejected spliceLengthRejects
  dependence := by
    intro role
    cases role
    exact ⟨[], [], [2], by decide⟩

private abbrev readMemberSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (List Nat)
    (fun _ => Nat) (fun _ => Nat)

private def readMemberActual : Realization readMemberSignature :=
  realize readMemberSignature (fun _ w i => read w i) (fun e => nomatch e)

private def readMemberRejected : Realization readMemberSignature :=
  realize readMemberSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev readMemberArena : Arena where
  signature := readMemberSignature
  Law r := ∀ {w : List Nat} {i : Nat}, i < w.length → r.readout () w i ∈ w

private theorem readMemberRejects : ¬ readMemberArena.Law readMemberRejected := by
  intro h
  have he : 0 ∈ ([2] : List Nat) := h (w := [2]) (i := 0) (by decide)
  simp at he

def readMemberFamily : Registration readMemberArena (type_of% @read_mem) where
  actual := readMemberActual
  bridge := Iff.rfl
  variation := ⟨@read_mem, readMemberRejected, readMemberRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    readMemberArena.Law readMemberActual readMemberRejected readMemberRejects
  dependence := by
    intro role
    cases role
    exact ⟨[2, 3], 0, 1, by decide⟩

private abbrev mappedReadSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Sigma (fun _ : Nat → Nat => List Nat))
    (fun _ => Nat) (fun _ => Nat)

private def mappedReadActual : Realization mappedReadSignature :=
  realize mappedReadSignature (fun _ p i => read (p.2.map p.1) i) (fun e => nomatch e)

private def mappedReadRejected : Realization mappedReadSignature :=
  realize mappedReadSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev mappedReadArena : Arena where
  signature := mappedReadSignature
  Law r := ∀ (f : Nat → Nat) {w : List Nat} {i : Nat}, i < w.length →
          r.readout () ⟨f, w⟩ i = f (read w i)

private theorem mappedReadRejects : ¬ mappedReadArena.Law mappedReadRejected := by
  intro h
  have he : 0 = 2 := h id (w := [2]) (i := 0) (by decide)
  cases he

def mappedReadFamily : Registration mappedReadArena (type_of% @read_map) where
  actual := mappedReadActual
  bridge := Iff.rfl
  variation := ⟨@read_map, mappedReadRejected, mappedReadRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    mappedReadArena.Law mappedReadActual mappedReadRejected mappedReadRejects
  dependence := by
    intro role
    cases role
    exact ⟨⟨id, [2, 3]⟩, 0, 1, by decide⟩

private abbrev spliceLeftSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Sigma (fun _ : List Nat => List Nat))
    (fun _ => Nat) (fun _ => Nat)

private def spliceLeftActual : Realization spliceLeftSignature :=
  realize spliceLeftSignature (fun _ p i => read (Splice p.1 p.2) i) (fun e => nomatch e)

private def spliceLeftRejected : Realization spliceLeftSignature :=
  realize spliceLeftSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev spliceLeftArena : Arena where
  signature := spliceLeftSignature
  Law r := ∀ {L R : List Nat} {i : Nat}, i < L.length →
          r.readout () ⟨L, R⟩ i = read L i

private theorem spliceLeftRejects : ¬ spliceLeftArena.Law spliceLeftRejected := by
  intro h
  have he : 0 = 2 := h (L := [2]) (R := []) (i := 0) (by decide)
  cases he

def spliceLeftFamily : Registration spliceLeftArena (type_of% @read_splice_left) where
  actual := spliceLeftActual
  bridge := Iff.rfl
  variation := ⟨@read_splice_left, spliceLeftRejected, spliceLeftRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    spliceLeftArena.Law spliceLeftActual spliceLeftRejected spliceLeftRejects
  dependence := by
    intro role
    cases role
    exact ⟨⟨[2, 3], []⟩, 0, 1, by decide⟩

private abbrev spliceMinimumSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (List Nat)
    (fun _ => List Nat) (fun _ => Nat)

private def spliceMinimumActual : Realization spliceMinimumSignature :=
  realize spliceMinimumSignature (fun _ L w => read w L.length) (fun e => nomatch e)

private def spliceMinimumRejected : Realization spliceMinimumSignature :=
  realize spliceMinimumSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev spliceMinimumArena : Arena where
  signature := spliceMinimumSignature
  Law r := ∀ (L R : List Nat), r.readout () L (Splice L R) = 1

private theorem spliceMinimumRejects : ¬ spliceMinimumArena.Law spliceMinimumRejected := by
  intro h
  have he : 0 = 1 := h [] []
  cases he

def spliceMinimumFamily : Registration spliceMinimumArena (type_of% @read_splice_min) where
  actual := spliceMinimumActual
  bridge := Iff.rfl
  variation := ⟨@read_splice_min, spliceMinimumRejected, spliceMinimumRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    spliceMinimumArena.Law spliceMinimumActual spliceMinimumRejected spliceMinimumRejects
  dependence := by
    intro role
    cases role
    exact ⟨[], [1], [2], by decide⟩

private abbrev spliceRightSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Sigma (fun _ : List Nat => List Nat))
    (fun _ => Nat) (fun _ => Nat)

private def spliceRightActual : Realization spliceRightSignature :=
  realize spliceRightSignature (fun _ p i => read (Splice p.1 p.2) (p.1.length + 1 + i)) (fun e => nomatch e)

private def spliceRightRejected : Realization spliceRightSignature :=
  realize spliceRightSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev spliceRightArena : Arena where
  signature := spliceRightSignature
  Law r := ∀ (L R : List Nat) (i : Nat), r.readout () ⟨L, R⟩ i = read R i

private theorem spliceRightRejects : ¬ spliceRightArena.Law spliceRightRejected := by
  intro h
  have he : 0 = 2 := h [] [2] 0
  cases he

def spliceRightFamily : Registration spliceRightArena (type_of% @read_splice_right) where
  actual := spliceRightActual
  bridge := Iff.rfl
  variation := ⟨@read_splice_right, spliceRightRejected, spliceRightRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    spliceRightArena.Law spliceRightActual spliceRightRejected spliceRightRejects
  dependence := by
    intro role
    cases role
    exact ⟨⟨[], [2, 3]⟩, 0, 1, by decide⟩

private abbrev spliceRightOffsetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Sigma (fun _ : List Nat => List Nat))
    (fun _ => Nat) (fun _ => Nat)

private def spliceRightOffsetActual : Realization spliceRightOffsetSignature :=
  realize spliceRightOffsetSignature (fun _ p i => read (Splice p.1 p.2) i) (fun e => nomatch e)

private def spliceRightOffsetRejected : Realization spliceRightOffsetSignature :=
  realize spliceRightOffsetSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev spliceRightOffsetArena : Arena where
  signature := spliceRightOffsetSignature
  Law r := ∀ {L R : List Nat} {i : Nat}, L.length < i →
          r.readout () ⟨L, R⟩ i = read R (i - (L.length + 1))

private theorem spliceRightOffsetRejects : ¬ spliceRightOffsetArena.Law spliceRightOffsetRejected := by
  intro h
  have he : 0 = 2 := h (L := []) (R := [2]) (i := 1) (by decide)
  cases he

def spliceRightOffsetFamily : Registration spliceRightOffsetArena (type_of% @read_splice_right') where
  actual := spliceRightOffsetActual
  bridge := Iff.rfl
  variation := ⟨@read_splice_right', spliceRightOffsetRejected, spliceRightOffsetRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    spliceRightOffsetArena.Law spliceRightOffsetActual spliceRightOffsetRejected spliceRightOffsetRejects
  dependence := by
    intro role
    cases role
    exact ⟨⟨[], [2, 3]⟩, 1, 2, by decide⟩

private abbrev spliceAvoidanceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => Bool)

private def spliceAvoidanceActual : Realization spliceAvoidanceSignature :=
  realize spliceAvoidanceSignature (fun _ _ w => @decide (Avoid2314 w) (avoidanceDecision w)) (fun e => nomatch e)

private def spliceAvoidanceRejected : Realization spliceAvoidanceSignature :=
  realize spliceAvoidanceSignature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev spliceAvoidanceArena : Arena where
  signature := spliceAvoidanceSignature
  Law r := ∀ {L R : List Nat}, (∀ x ∈ L, 1 < x) → (∀ x ∈ R, 1 < x) → L.Disjoint R →
          (r.readout () () (Splice L R) = true ↔ Avoid2314 L ∧ Avoid2314 R ∧ ShuffleBound L R)

private theorem spliceAvoidanceRejects : ¬ spliceAvoidanceArena.Law spliceAvoidanceRejected := by
  intro h
  have hbad := h (L := []) (R := []) (by simp) (by simp) (by simp)
  have he : false = true :=
    hbad.mpr ⟨avoidsEmpty, avoidsEmpty, by simp [ShuffleBound]⟩
  cases he

private theorem spliceAvoidanceBridge :
    (type_of% @avoid_splice_iff) ↔ spliceAvoidanceArena.Law spliceAvoidanceActual := by
  simp only [spliceAvoidanceActual, realize, decide_eq_true_eq]

def spliceAvoidanceFamily : Registration spliceAvoidanceArena (type_of% @avoid_splice_iff) where
  actual := spliceAvoidanceActual
  bridge := spliceAvoidanceBridge
  variation := ⟨spliceAvoidanceBridge.mp (@avoid_splice_iff), spliceAvoidanceRejected, spliceAvoidanceRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    spliceAvoidanceArena.Law spliceAvoidanceActual spliceAvoidanceRejected spliceAvoidanceRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [2, 3, 1, 4], avoidanceDecisionsDiffer⟩

private abbrev mappedAvoidanceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => Bool)

private def mappedAvoidanceActual : Realization mappedAvoidanceSignature :=
  realize mappedAvoidanceSignature (fun _ _ w => @decide (Avoid2314 w) (avoidanceDecision w)) (fun e => nomatch e)

private def mappedAvoidanceRejected : Realization mappedAvoidanceSignature :=
  realize mappedAvoidanceSignature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev mappedAvoidanceArena : Arena where
  signature := mappedAvoidanceSignature
  Law r := ∀ {f : Nat → Nat} {w : List Nat}, (∀ x ∈ w, ∀ y ∈ w, f x < f y ↔ x < y) →
          (r.readout () () (w.map f) = true ↔ Avoid2314 w)

private theorem mappedAvoidanceRejects : ¬ mappedAvoidanceArena.Law mappedAvoidanceRejected := by
  intro h
  have hbad := h (f := id) (w := []) (by simp)
  have he : false = true := hbad.mpr avoidsEmpty
  cases he

private theorem mappedAvoidanceBridge :
    (type_of% @avoid_map_iff) ↔ mappedAvoidanceArena.Law mappedAvoidanceActual := by
  simp only [mappedAvoidanceActual, realize, decide_eq_true_eq]

def mappedAvoidanceFamily : Registration mappedAvoidanceArena (type_of% @avoid_map_iff) where
  actual := mappedAvoidanceActual
  bridge := mappedAvoidanceBridge
  variation := ⟨mappedAvoidanceBridge.mp (@avoid_map_iff), mappedAvoidanceRejected, mappedAvoidanceRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    mappedAvoidanceArena.Law mappedAvoidanceActual mappedAvoidanceRejected mappedAvoidanceRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [2, 3, 1, 4], avoidanceDecisionsDiffer⟩

def spliceLengthRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@length_splice) (Realization spliceLengthSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.length_splice.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance.spliceLengthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨spliceLengthArena⟩
  objectArena := .source ⟨spliceLengthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spliceLengthArena ⟨spliceLengthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spliceLengthSignature (fun _ L R => (Splice L R).length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance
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

def readMemberRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@read_mem) (Realization readMemberSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.read_mem.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance.readMemberFamily
  realizationSource := none
  generated := false
  arena := .source ⟨readMemberArena⟩
  objectArena := .source ⟨readMemberArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source readMemberArena ⟨readMemberFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readMemberSignature (fun _ w i => read w i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def mappedReadRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@read_map) (Realization mappedReadSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.read_map.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance.mappedReadFamily
  realizationSource := none
  generated := false
  arena := .source ⟨mappedReadArena⟩
  objectArena := .source ⟨mappedReadArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source mappedReadArena ⟨mappedReadFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize mappedReadSignature (fun _ p i => read (p.2.map p.1) i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def spliceLeftRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@read_splice_left) (Realization spliceLeftSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.read_splice_left.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance.spliceLeftFamily
  realizationSource := none
  generated := false
  arena := .source ⟨spliceLeftArena⟩
  objectArena := .source ⟨spliceLeftArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spliceLeftArena ⟨spliceLeftFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spliceLeftSignature (fun _ p i => read (Splice p.1 p.2) i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def spliceMinimumRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@read_splice_min) (Realization spliceMinimumSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.read_splice_min.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance.spliceMinimumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨spliceMinimumArena⟩
  objectArena := .source ⟨spliceMinimumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spliceMinimumArena ⟨spliceMinimumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spliceMinimumSignature (fun _ L w => read w L.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def spliceRightRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@read_splice_right) (Realization spliceRightSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.read_splice_right.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance.spliceRightFamily
  realizationSource := none
  generated := false
  arena := .source ⟨spliceRightArena⟩
  objectArena := .source ⟨spliceRightArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spliceRightArena ⟨spliceRightFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spliceRightSignature (fun _ p i => read (Splice p.1 p.2) (p.1.length + 1 + i)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def spliceRightOffsetRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@read_splice_right') (Realization spliceRightOffsetSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.read_splice_right'.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance.spliceRightOffsetFamily
  realizationSource := none
  generated := false
  arena := .source ⟨spliceRightOffsetArena⟩
  objectArena := .source ⟨spliceRightOffsetArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spliceRightOffsetArena ⟨spliceRightOffsetFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spliceRightOffsetSignature (fun _ p i => read (Splice p.1 p.2) i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def spliceAvoidanceRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@avoid_splice_iff) (Realization spliceAvoidanceSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.avoid_splice_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance.spliceAvoidanceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨spliceAvoidanceArena⟩
  objectArena := .source ⟨spliceAvoidanceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spliceAvoidanceArena ⟨spliceAvoidanceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spliceAvoidanceSignature (fun _ _ w => @decide (Avoid2314 w) (avoidanceDecision w)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def mappedAvoidanceRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@avoid_map_iff) (Realization mappedAvoidanceSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.avoid_map_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance.mappedAvoidanceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨mappedAvoidanceArena⟩
  objectArena := .source ⟨mappedAvoidanceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source mappedAvoidanceArena ⟨mappedAvoidanceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize mappedAvoidanceSignature (fun _ _ w => @decide (Avoid2314 w) (avoidanceDecision w)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance
