import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.LinFu.Callan.CanonicalCut

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.CanonicalCut

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.LinFu.Callan

noncomputable section

private abbrev sortedSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Tree) (fun _ => List Nat)

private def sortedActual : Realization sortedSignature :=
  realize sortedSignature (fun _ _ t => t.sortedLabels) (fun e => nomatch e)

private def sortedRejected : Realization sortedSignature :=
  realize sortedSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev sortedArena : Arena where
  signature := sortedSignature
  Law r := ∀ (t : Tree) {ls : List Nat}, t.labels.Perm ls → ls.Pairwise (· < ·) →
    r.readout () () t = ls

private theorem sortedRejects : ¬ sortedArena.Law sortedRejected := by
  intro h
  have hbad := h (.node 0 []) (ls := [0]) (by simp [Tree.labels]) (by simp)
  change ([] : List Nat) = [0] at hbad
  cases hbad

def sortedFamily : Registration sortedArena (type_of% @Tree.sortedLabels_unique) where
  actual := sortedActual
  bridge := Iff.rfl
  variation := ⟨Tree.sortedLabels_unique, sortedRejected, sortedRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    sortedArena.Law sortedActual sortedRejected sortedRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), .node 0 [], .node 1 [], ?_⟩
    simp [sortedActual, realize, Tree.sortedLabels, Tree.labels]

private abbrev detachSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Tree) (fun _ => Option (Tree × Tree))

private def detachActual : Realization detachSignature :=
  realize detachSignature (fun _ _ t => detachRight t) (fun e => nomatch e)

private def detachRejected : Realization detachSignature :=
  realize detachSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev detachArena : Arena where
  signature := detachSignature
  Law r := ∀ {n : Nat} {t : Tree}, IsCallanTree n t → 0 < n →
    ∃ u v rlabels l, r.readout () () t = some (u, v) ∧
      u.sortedLabels = 0 :: rlabels ∧ v.sortedLabels = l ∧
      (0 :: rlabels).Pairwise (· < ·) ∧ l.Pairwise (· < ·) ∧
      ((0 :: rlabels) ++ l).Perm (List.range (n + 1)) ∧ l.getLast? = some n ∧
      ProductTree n rlabels l t

private def edge : Tree := .node 0 [.node 1 []]

private theorem edgeIsCallan : IsCallanTree 1 edge := by
  refine ⟨?_, ?_, ?_⟩
  · simp [edge, Tree.labels, List.range_succ]
  · simp [edge, Tree.Heap, Tree.label]
  · simp [edge, Tree.leafLabels]

private theorem detachRejects : ¬ detachArena.Law detachRejected := by
  intro h
  obtain ⟨u, v, _, _, he, _⟩ := h edgeIsCallan (by decide)
  change none = some (u, v) at he
  cases he

def detachFamily : Registration detachArena (type_of% @IsCallanTree.canonical_cut) where
  actual := detachActual
  bridge := Iff.rfl
  variation := ⟨IsCallanTree.canonical_cut, detachRejected, detachRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    detachArena.Law detachActual detachRejected detachRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), .node 0 [], edge, ?_⟩
    intro h
    change none = some (Tree.node 0 [], Tree.node 1 []) at h
    cases h

private abbrev appendSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (List Nat)
    (fun _ => List Nat) (fun _ => List Nat)

private def appendActual : Realization appendSignature :=
  realize appendSignature (fun _ low high => low ++ high) (fun e => nomatch e)

private def appendRejected : Realization appendSignature :=
  realize appendSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev appendArena : Arena where
  signature := appendSignature
  Law r := ∀ {ls : List Nat}, ls.Pairwise (· < ·) → ∀ h : Nat,
    ∃ low high, ls = r.readout () low high ∧
      (∀ b ∈ low, b < h) ∧ (∀ b ∈ high, h ≤ b)

private theorem appendRejects : ¬ appendArena.Law appendRejected := by
  intro h
  obtain ⟨_, _, he, _⟩ := h (ls := [0]) (by simp) 1
  change [0] = ([] : List Nat) at he
  cases he

def appendFamily : Registration appendArena (type_of% @exists_label_cut) where
  actual := appendActual
  bridge := Iff.rfl
  variation := ⟨exists_label_cut, appendRejected, appendRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    appendArena.Law appendActual appendRejected appendRejects
  dependence := by
    intro role
    cases role
    exact ⟨[0], [], [1], by decide⟩

private def recursiveLE : Nat → Nat → Bool
  | .zero, _ => true
  | .succ _, .zero => false
  | .succ n, .succ m => recursiveLE n m

private theorem recursiveLE_eq (n m : Nat) : recursiveLE n m = Nat.ble n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero => rfl
    | succ m => simpa only [recursiveLE, Nat.ble] using ih m

private theorem recursiveLE_reflects_lt (b h : Nat) :
    (recursiveLE b.succ h).Reflects (b < h) := by
  rw [recursiveLE_eq]
  exact (Nat.decLt b h).reflects_decide

private def cutoffDecision (h b : Nat) : Decidable (b < h) :=
  ⟨recursiveLE b.succ h, recursiveLE_reflects_lt b h⟩

private theorem filterDecision_eq (h : Nat) (xs : List Nat) :
    xs.filter (fun b => @decide (b < h) (cutoffDecision h b)) =
      xs.filter (fun b => b < h) :=
  congrArg (fun keep : Nat → Bool => xs.filter keep)
    (funext fun _ => decide_eq_decide.mpr Iff.rfl)

private abbrev filterSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Nat
    (fun _ => List Nat) (fun _ => List Nat)

private def filterActual : Realization filterSignature :=
  realize filterSignature (fun _ h xs => xs.filter (fun b => @decide (b < h) (cutoffDecision h b)))
    (fun e => nomatch e)

private def filterRejected : Realization filterSignature :=
  realize filterSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev filterArena : Arena where
  signature := filterSignature
  Law r := ∀ {low high : List Nat} (h : Nat),
    (∀ b ∈ low, b < h) → (∀ b ∈ high, h ≤ b) →
    r.readout () h (low ++ high) = low

private theorem filterRejects : ¬ filterArena.Law filterRejected := by
  intro h
  have he := h (low := [0]) (high := []) 1 (by simp) (by simp)
  change ([] : List Nat) = [0] at he
  cases he

private theorem filterBridge :
    (type_of% @label_cut_low) ↔ filterArena.Law filterActual := by
  change _ ↔ ∀ {low high : List Nat} (h : Nat),
    (∀ b ∈ low, b < h) → (∀ b ∈ high, h ≤ b) →
    (low ++ high).filter (fun b => @decide (b < h) (cutoffDecision h b)) = low
  simp only [filterDecision_eq]

def filterFamily : Registration filterArena (type_of% @label_cut_low) where
  actual := filterActual
  bridge := filterBridge
  variation := ⟨filterBridge.mp (@label_cut_low), filterRejected, filterRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    filterArena.Law filterActual filterRejected filterRejects
  dependence := by
    intro role
    cases role
    exact ⟨2, [0, 2], [1, 2], by decide⟩

def sortedRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Tree.sortedLabels_unique) (Realization sortedSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Tree.sortedLabels_unique.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.CanonicalCut.sortedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sortedArena⟩
  objectArena := .source ⟨sortedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sortedArena ⟨sortedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sortedSignature (fun _ _ t => t.sortedLabels) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.CanonicalCut
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def detachRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@IsCallanTree.canonical_cut) (Realization detachSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.IsCallanTree.canonical_cut.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.CanonicalCut.detachFamily
  realizationSource := none
  generated := false
  arena := .source ⟨detachArena⟩
  objectArena := .source ⟨detachArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source detachArena ⟨detachFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize detachSignature (fun _ _ t => detachRight t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.CanonicalCut
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def appendRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@exists_label_cut) (Realization appendSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.exists_label_cut.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.CanonicalCut.appendFamily
  realizationSource := none
  generated := false
  arena := .source ⟨appendArena⟩
  objectArena := .source ⟨appendArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source appendArena ⟨appendFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize appendSignature (fun _ low high => low ++ high) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.CanonicalCut
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def filterRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@label_cut_low) (Realization filterSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.label_cut_low.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.CanonicalCut.filterFamily
  realizationSource := none
  generated := false
  arena := .source ⟨filterArena⟩
  objectArena := .source ⟨filterArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source filterArena ⟨filterFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize filterSignature (fun _ h xs => xs.filter (fun b => @decide (b < h) (cutoffDecision h b))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.CanonicalCut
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

end Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.CanonicalCut
