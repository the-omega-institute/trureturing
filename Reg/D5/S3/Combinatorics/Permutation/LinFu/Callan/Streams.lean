import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.LinFu.Callan

noncomputable section


private def oneLeaf : Word := ⟨1, [F]⟩
private def twoLeaves : Word := ⟨2, [F, F]⟩

private theorem oneLeafLegal : Legal oneLeaf := by
  simp [oneLeaf, Legal, Trace, Fits, F, width, next]

private def recursiveNatEq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | n + 1, m + 1 => recursiveNatEq n m

private theorem recursiveNatEq_iff (n m : Nat) : recursiveNatEq n m = true ↔ n = m := by
  induction n generalizing m with
  | zero => cases m <;> simp [recursiveNatEq]
  | succ n ih => cases m <;> simp [recursiveNatEq, ih]

private theorem opEq_iff (a b : Op) :
    (recursiveNatEq a.slot b.slot && recursiveNatEq a.degree b.degree) = true ↔ a = b := by
  cases a
  cases b
  simp [Bool.and_eq_true, recursiveNatEq_iff]

private def opDecision (a b : Op) : Decidable (a = b) :=
  ⟨recursiveNatEq a.slot b.slot && recursiveNatEq a.degree b.degree, by
    cases h : (recursiveNatEq a.slot b.slot && recursiveNatEq a.degree b.degree)
    · intro he
      have ht := (opEq_iff a b).mpr he
      rw [h] at ht
      cases ht
    · exact (opEq_iff a b).mp h⟩

private def memberDecision (xs : List Op) (a : Op) : Decidable (a ∈ xs) :=
  letI : DecidableEq Op := opDecision
  inferInstance

private abbrev appendWidthSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Sigma (fun _ : Int => List Op))
    (fun _ => List Op) (fun _ => Int)

private def appendWidthActual : Realization appendWidthSignature :=
  realize appendWidthSignature (fun _ p ys => width p.1 (p.2 ++ ys)) (fun e => nomatch e)

private def appendWidthRejected : Realization appendWidthSignature :=
  realize appendWidthSignature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev appendWidthArena : Arena where
  signature := appendWidthSignature
  Law r := ∀ (w : Int) (xs ys : List Op), r.readout () ⟨w, xs⟩ ys = width (width w xs) ys

private theorem appendWidthRejects : ¬ appendWidthArena.Law appendWidthRejected := by
  intro h
  have hbad := h 1 [] [F]
  change (-1 : Int) = 0 at hbad
  omega

def appendWidthFamily : Registration appendWidthArena (type_of% @width_append) where
  actual := appendWidthActual
  bridge := Iff.rfl
  variation := ⟨@width_append, appendWidthRejected, appendWidthRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    appendWidthArena.Law appendWidthActual appendWidthRejected appendWidthRejects
  dependence := by
    intro role
    cases role
    refine ⟨⟨2, [B]⟩, [F], [F, F], ?_⟩
    change (1 : Int) ≠ 0
    decide

private abbrev appendTraceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Int)
    (fun _ => List Op) (fun _ => Int)

private def appendTraceActual : Realization appendTraceSignature :=
  realize appendTraceSignature (fun _ w xs => width w xs) (fun e => nomatch e)

private def appendTraceRejected : Realization appendTraceSignature :=
  realize appendTraceSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev appendTraceArena : Arena where
  signature := appendTraceSignature
  Law r := ∀ (w : Int) (xs ys : List Op), Trace w (xs ++ ys) ↔ Trace w xs ∧ Trace (r.readout () w xs) ys

private theorem appendTraceRejects : ¬ appendTraceArena.Law appendTraceRejected := by
  intro h
  have hbad := ((h 1 [] [F]).mp oneLeafLegal.1).2
  change Fits 0 F ∧ True at hbad
  have hslot := hbad.1.2.1
  change (1 : Int) ≤ 0 at hslot
  omega

def appendTraceFamily : Registration appendTraceArena (type_of% @trace_append) where
  actual := appendTraceActual
  bridge := Iff.rfl
  variation := ⟨@trace_append, appendTraceRejected, appendTraceRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    appendTraceArena.Law appendTraceActual appendTraceRejected appendTraceRejects
  dependence := by
    intro role
    cases role
    refine ⟨2, [F], [F, F], ?_⟩
    change (1 : Int) ≠ 0
    decide

private abbrev shiftWidthSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Sigma (fun _ : Int => Int))
    (fun _ => List Op) (fun _ => Int)

private def shiftWidthActual : Realization shiftWidthSignature :=
  realize shiftWidthSignature (fun _ p xs => width (p.1 + p.2) xs) (fun e => nomatch e)

private def shiftWidthRejected : Realization shiftWidthSignature :=
  realize shiftWidthSignature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev shiftWidthArena : Arena where
  signature := shiftWidthSignature
  Law r := ∀ (w rShift : Int) (xs : List Op), r.readout () ⟨w, rShift⟩ xs = width w xs + rShift

private theorem shiftWidthRejects : ¬ shiftWidthArena.Law shiftWidthRejected := by
  intro h
  have hbad := h 1 1 [F]
  change (-1 : Int) = 1 at hbad
  omega

def shiftWidthFamily : Registration shiftWidthArena (type_of% @width_shift) where
  actual := shiftWidthActual
  bridge := Iff.rfl
  variation := ⟨@width_shift, shiftWidthRejected, shiftWidthRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    shiftWidthArena.Law shiftWidthActual shiftWidthRejected shiftWidthRejects
  dependence := by
    intro role
    cases role
    refine ⟨⟨1, 1⟩, [F], [F, F], ?_⟩
    change (1 : Int) ≠ 0
    decide

private abbrev widenTraceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Int)
    (fun _ => Int) (fun _ => Int)

private def widenTraceActual : Realization widenTraceSignature :=
  realize widenTraceSignature (fun _ w extension => w + extension) (fun e => nomatch e)

private def widenTraceRejected : Realization widenTraceSignature :=
  realize widenTraceSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev widenTraceArena : Arena where
  signature := widenTraceSignature
  Law r := ∀ {w extension : Int} {xs : List Op}, 0 ≤ extension → Trace w xs → Trace (r.readout () w extension) xs

private theorem widenTraceRejects : ¬ widenTraceArena.Law widenTraceRejected := by
  intro h
  have hbad := h (w := 1) (extension := 1) (xs := [F]) (by decide) oneLeafLegal.1
  change Fits 0 F ∧ True at hbad
  have hslot := hbad.1.2.1
  change (1 : Int) ≤ 0 at hslot
  omega

def widenTraceFamily : Registration widenTraceArena (type_of% @trace_widen) where
  actual := widenTraceActual
  bridge := Iff.rfl
  variation := ⟨@trace_widen, widenTraceRejected, widenTraceRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    widenTraceArena.Law widenTraceActual widenTraceRejected widenTraceRejects
  dependence := by
    intro role
    cases role
    refine ⟨1, 1, 2, ?_⟩
    change (2 : Int) ≠ 3
    decide

private abbrev leafWidthSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Int)
    (fun _ => Nat) (fun _ => Int)

private def leafWidthActual : Realization leafWidthSignature :=
  realize leafWidthSignature (fun _ w n => width w (List.replicate n F)) (fun e => nomatch e)

private def leafWidthRejected : Realization leafWidthSignature :=
  realize leafWidthSignature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev leafWidthArena : Arena where
  signature := leafWidthSignature
  Law r := ∀ (w : Int) (n : Nat), r.readout () w n = w - (n : Int)

private theorem leafWidthRejects : ¬ leafWidthArena.Law leafWidthRejected := by
  intro h
  have hbad := h 1 1
  change (-1 : Int) = 0 at hbad
  omega

def leafWidthFamily : Registration leafWidthArena (type_of% @width_leaves) where
  actual := leafWidthActual
  bridge := Iff.rfl
  variation := ⟨@width_leaves, leafWidthRejected, leafWidthRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    leafWidthArena.Law leafWidthActual leafWidthRejected leafWidthRejects
  dependence := by
    intro role
    cases role
    refine ⟨2, 1, 2, ?_⟩
    change (1 : Int) ≠ 0
    decide

private abbrev leafTraceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => Nat) (fun _ => List Op)

private def leafTraceActual : Realization leafTraceSignature :=
  realize leafTraceSignature (fun _ _ n => List.replicate n F) (fun e => nomatch e)

private def leafTraceRejected : Realization leafTraceSignature :=
  realize leafTraceSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev leafTraceArena : Arena where
  signature := leafTraceSignature
  Law r := ∀ (w : Int) (n : Nat), Trace w (r.readout () () n) ↔ n = 0 ∨ (n : Int) ≤ w

private theorem leafTraceRejects : ¬ leafTraceArena.Law leafTraceRejected := by
  intro h
  have hbad := (h 0 1).mp trivial
  exact (by decide : ¬ ((1 : Nat) = 0 ∨ (1 : Int) ≤ 0)) hbad

def leafTraceFamily : Registration leafTraceArena (type_of% @trace_leaves) where
  actual := leafTraceActual
  bridge := Iff.rfl
  variation := ⟨@trace_leaves, leafTraceRejected, leafTraceRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    leafTraceArena.Law leafTraceActual leafTraceRejected leafTraceRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), 1, 2, ?_⟩
    change [F] ≠ [F, F]
    decide

private abbrev appendSlacksSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Sigma (fun _ : Int => List Op))
    (fun _ => List Op) (fun _ => List Int)

private def appendSlacksActual : Realization appendSlacksSignature :=
  realize appendSlacksSignature (fun _ p ys => slacks p.1 (p.2 ++ ys)) (fun e => nomatch e)

private def appendSlacksRejected : Realization appendSlacksSignature :=
  realize appendSlacksSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev appendSlacksArena : Arena where
  signature := appendSlacksSignature
  Law r := ∀ (w : Int) (xs ys : List Op), r.readout () ⟨w, xs⟩ ys = slacks w xs ++ slacks (width w xs) ys

private theorem appendSlacksRejects : ¬ appendSlacksArena.Law appendSlacksRejected := by
  intro h
  have hbad := h 1 [] [B]
  change ([] : List Int) = [0] at hbad
  cases hbad

def appendSlacksFamily : Registration appendSlacksArena (type_of% @slacks_append) where
  actual := appendSlacksActual
  bridge := Iff.rfl
  variation := ⟨@slacks_append, appendSlacksRejected, appendSlacksRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    appendSlacksArena.Law appendSlacksActual appendSlacksRejected appendSlacksRejects
  dependence := by
    intro role
    cases role
    refine ⟨⟨2, []⟩, [B], [F], ?_⟩
    change ([1] : List Int) ≠ []
    decide

private abbrev leafSlacksSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => Nat) (fun _ => List Op)

private def leafSlacksActual : Realization leafSlacksSignature :=
  realize leafSlacksSignature (fun _ _ n => List.replicate n F) (fun e => nomatch e)

private def leafSlacksRejected : Realization leafSlacksSignature :=
  realize leafSlacksSignature (fun _ _ _ => [B]) (fun e => nomatch e)

private abbrev leafSlacksArena : Arena where
  signature := leafSlacksSignature
  Law r := ∀ (w : Int) (n : Nat), slacks w (r.readout () () n) = []

private theorem leafSlacksRejects : ¬ leafSlacksArena.Law leafSlacksRejected := by
  intro h
  have hbad := h 1 1
  change ([0] : List Int) = [] at hbad
  cases hbad

def leafSlacksFamily : Registration leafSlacksArena (type_of% @slacks_leaves) where
  actual := leafSlacksActual
  bridge := Iff.rfl
  variation := ⟨@slacks_leaves, leafSlacksRejected, leafSlacksRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    leafSlacksArena.Law leafSlacksActual leafSlacksRejected leafSlacksRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), 1, 2, ?_⟩
    change [F] ≠ [F, F]
    decide

private abbrev shiftSlacksSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Sigma (fun _ : Int => Int))
    (fun _ => List Op) (fun _ => List Int)

private def shiftSlacksActual : Realization shiftSlacksSignature :=
  realize shiftSlacksSignature (fun _ p xs => slacks (p.1 + p.2) xs) (fun e => nomatch e)

private def shiftSlacksRejected : Realization shiftSlacksSignature :=
  realize shiftSlacksSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev shiftSlacksArena : Arena where
  signature := shiftSlacksSignature
  Law r := ∀ (w extension : Int) (xs : List Op), r.readout () ⟨w, extension⟩ xs = (slacks w xs).map (· + extension)

private theorem shiftSlacksRejects : ¬ shiftSlacksArena.Law shiftSlacksRejected := by
  intro h
  have hbad := h 1 1 [B]
  change ([] : List Int) = [1] at hbad
  cases hbad

def shiftSlacksFamily : Registration shiftSlacksArena (type_of% @slacks_shift) where
  actual := shiftSlacksActual
  bridge := Iff.rfl
  variation := ⟨@slacks_shift, shiftSlacksRejected, shiftSlacksRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    shiftSlacksArena.Law shiftSlacksActual shiftSlacksRejected shiftSlacksRejects
  dependence := by
    intro role
    cases role
    refine ⟨⟨1, 1⟩, [B], [F], ?_⟩
    change ([1] : List Int) ≠ []
    decide

private abbrev nonnegSlacksSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Int)
    (fun _ => List Op) (fun _ => List Int)

private def nonnegSlacksActual : Realization nonnegSlacksSignature :=
  realize nonnegSlacksSignature (fun _ w xs => slacks w xs) (fun e => nomatch e)

private def nonnegSlacksRejected : Realization nonnegSlacksSignature :=
  realize nonnegSlacksSignature (fun _ _ _ => [-1]) (fun e => nomatch e)

private abbrev nonnegSlacksArena : Arena where
  signature := nonnegSlacksSignature
  Law r := ∀ {w : Int} {xs : List Op}, Trace w xs → ∀ q ∈ r.readout () w xs, 0 ≤ q

private theorem nonnegSlacksRejects : ¬ nonnegSlacksArena.Law nonnegSlacksRejected := by
  intro h
  have hbad : (0 : Int) ≤ -1 := h (w := 1) (xs := [F]) oneLeafLegal.1 (-1) (by simp [nonnegSlacksRejected, realize])
  omega

def nonnegSlacksFamily : Registration nonnegSlacksArena (type_of% @slacks_nonneg) where
  actual := nonnegSlacksActual
  bridge := Iff.rfl
  variation := ⟨@slacks_nonneg, nonnegSlacksRejected, nonnegSlacksRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    nonnegSlacksArena.Law nonnegSlacksActual nonnegSlacksRejected nonnegSlacksRejects
  dependence := by
    intro role
    cases role
    refine ⟨1, [B], [F], ?_⟩
    change ([0] : List Int) ≠ []
    decide

private abbrev traceMembershipSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Op)
    (fun _ => List Op) (fun _ => Bool)

private def traceMembershipActual : Realization traceMembershipSignature :=
  realize traceMembershipSignature (fun _ a xs => @decide (a ∈ xs) (memberDecision xs a)) (fun e => nomatch e)

private def traceMembershipRejected : Realization traceMembershipSignature :=
  realize traceMembershipSignature (fun _ _ _ => true) (fun e => nomatch e)

private abbrev traceMembershipArena : Arena where
  signature := traceMembershipSignature
  Law r := ∀ {w : Int} {xs : List Op}, Trace w xs → ∀ a, r.readout () a xs = true → WellFormedOp a

private theorem traceMembershipRejects : ¬ traceMembershipArena.Law traceMembershipRejected := by
  intro h
  have hm := h (w := 1) (xs := [F]) oneLeafLegal.1 ⟨0, 1⟩ rfl
  have hz := hm.1
  change 1 ≤ (0 : Nat) at hz
  omega

private theorem traceMembershipBridge :
    (type_of% @trace_wellFormed) ↔ traceMembershipArena.Law traceMembershipActual := by
  simp only [traceMembershipActual, realize, decide_eq_true_eq]

def traceMembershipFamily : Registration traceMembershipArena (type_of% @trace_wellFormed) where
  actual := traceMembershipActual
  bridge := traceMembershipBridge
  variation := ⟨traceMembershipBridge.mp (@trace_wellFormed), traceMembershipRejected, traceMembershipRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    traceMembershipArena.Law traceMembershipActual traceMembershipRejected traceMembershipRejects
  dependence := by
    intro role
    cases role
    refine ⟨F, [F], [B], ?_⟩
    change true ≠ false
    decide

private abbrev coreSlacksSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Int)
    (fun _ => List Op) (fun _ => List Int)

private def coreSlacksActual : Realization coreSlacksSignature :=
  realize coreSlacksSignature (fun _ w xs => slacks w xs) (fun e => nomatch e)

private def coreSlacksRejected : Realization coreSlacksSignature :=
  realize coreSlacksSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev coreSlacksArena : Arena where
  signature := coreSlacksSignature
  Law r := ∀ {w : Int} {xs : List Op}, EndsInternal xs →
            (∀ a ∈ xs, WellFormedOp a) → (∀ q ∈ r.readout () w xs, 0 ≤ q) →
            Trace w xs ∧ 1 ≤ w

private theorem coreSlacksRejects : ¬ coreSlacksArena.Law coreSlacksRejected := by
  intro h
  have hbad := h (w := 0) (xs := [B]) ⟨[], B, by decide, rfl⟩
    (by simp [B, WellFormedOp]) (by simp [coreSlacksRejected, realize])
  have hpos := hbad.2
  omega

def coreSlacksFamily : Registration coreSlacksArena (type_of% @trace_of_slacks_core) where
  actual := coreSlacksActual
  bridge := Iff.rfl
  variation := ⟨@trace_of_slacks_core, coreSlacksRejected, coreSlacksRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    coreSlacksArena.Law coreSlacksActual coreSlacksRejected coreSlacksRejects
  dependence := by
    intro role
    cases role
    refine ⟨2, [B], [⟨2, 1⟩], ?_⟩
    change ([1] : List Int) ≠ [0]
    decide

private abbrev nonemptyRootSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => Word) (fun _ => Nat)

private def nonemptyRootActual : Realization nonemptyRootSignature :=
  realize nonemptyRootSignature (fun _ _ x => x.root) (fun e => nomatch e)

private def nonemptyRootRejected : Realization nonemptyRootSignature :=
  realize nonemptyRootSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev nonemptyRootArena : Arena where
  signature := nonemptyRootSignature
  Law r := ∀ {x : Word}, Legal x → x.ops ≠ [] → 0 < r.readout () () x

private theorem nonemptyRootRejects : ¬ nonemptyRootArena.Law nonemptyRootRejected := by
  intro h
  have hbad : 0 < (0 : Nat) := h (x := oneLeaf) oneLeafLegal (by decide)
  omega

def nonemptyRootFamily : Registration nonemptyRootArena (type_of% @legal_root_pos) where
  actual := nonemptyRootActual
  bridge := Iff.rfl
  variation := ⟨@legal_root_pos, nonemptyRootRejected, nonemptyRootRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    nonemptyRootArena.Law nonemptyRootActual nonemptyRootRejected nonemptyRootRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), oneLeaf, twoLeaves, ?_⟩
    change (1 : Nat) ≠ 2
    decide

def appendWidthRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@width_append) (Realization appendWidthSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.width_append.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams.appendWidthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨appendWidthArena⟩
  objectArena := .source ⟨appendWidthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source appendWidthArena ⟨appendWidthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize appendWidthSignature (fun _ p ys => width p.1 (p.2 ++ ys)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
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

def appendTraceRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@trace_append) (Realization appendTraceSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.trace_append.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams.appendTraceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨appendTraceArena⟩
  objectArena := .source ⟨appendTraceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source appendTraceArena ⟨appendTraceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize appendTraceSignature (fun _ w xs => width w xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def shiftWidthRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@width_shift) (Realization shiftWidthSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.width_shift.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams.shiftWidthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨shiftWidthArena⟩
  objectArena := .source ⟨shiftWidthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source shiftWidthArena ⟨shiftWidthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shiftWidthSignature (fun _ p xs => width (p.1 + p.2) xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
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

def widenTraceRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@trace_widen) (Realization widenTraceSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.trace_widen.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams.widenTraceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨widenTraceArena⟩
  objectArena := .source ⟨widenTraceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source widenTraceArena ⟨widenTraceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize widenTraceSignature (fun _ w extension => w + extension) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def leafWidthRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@width_leaves) (Realization leafWidthSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.width_leaves.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams.leafWidthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leafWidthArena⟩
  objectArena := .source ⟨leafWidthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source leafWidthArena ⟨leafWidthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize leafWidthSignature (fun _ w n => width w (List.replicate n F)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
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

def leafTraceRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@trace_leaves) (Realization leafTraceSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.trace_leaves.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams.leafTraceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leafTraceArena⟩
  objectArena := .source ⟨leafTraceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source leafTraceArena ⟨leafTraceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize leafTraceSignature (fun _ _ n => List.replicate n F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def appendSlacksRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@slacks_append) (Realization appendSlacksSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.slacks_append.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams.appendSlacksFamily
  realizationSource := none
  generated := false
  arena := .source ⟨appendSlacksArena⟩
  objectArena := .source ⟨appendSlacksArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source appendSlacksArena ⟨appendSlacksFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize appendSlacksSignature (fun _ p ys => slacks p.1 (p.2 ++ ys)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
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

def leafSlacksRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@slacks_leaves) (Realization leafSlacksSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.slacks_leaves.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams.leafSlacksFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leafSlacksArena⟩
  objectArena := .source ⟨leafSlacksArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source leafSlacksArena ⟨leafSlacksFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize leafSlacksSignature (fun _ _ n => List.replicate n F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def shiftSlacksRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@slacks_shift) (Realization shiftSlacksSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.slacks_shift.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams.shiftSlacksFamily
  realizationSource := none
  generated := false
  arena := .source ⟨shiftSlacksArena⟩
  objectArena := .source ⟨shiftSlacksArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source shiftSlacksArena ⟨shiftSlacksFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shiftSlacksSignature (fun _ p xs => slacks (p.1 + p.2) xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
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

def nonnegSlacksRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@slacks_nonneg) (Realization nonnegSlacksSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.slacks_nonneg.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams.nonnegSlacksFamily
  realizationSource := none
  generated := false
  arena := .source ⟨nonnegSlacksArena⟩
  objectArena := .source ⟨nonnegSlacksArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source nonnegSlacksArena ⟨nonnegSlacksFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize nonnegSlacksSignature (fun _ w xs => slacks w xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def traceMembershipRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@trace_wellFormed) (Realization traceMembershipSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.trace_wellFormed.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams.traceMembershipFamily
  realizationSource := none
  generated := false
  arena := .source ⟨traceMembershipArena⟩
  objectArena := .source ⟨traceMembershipArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source traceMembershipArena ⟨traceMembershipFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize traceMembershipSignature (fun _ a xs => @decide (a ∈ xs) (memberDecision xs a)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def coreSlacksRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@trace_of_slacks_core) (Realization coreSlacksSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.trace_of_slacks_core.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams.coreSlacksFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coreSlacksArena⟩
  objectArena := .source ⟨coreSlacksArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coreSlacksArena ⟨coreSlacksFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coreSlacksSignature (fun _ w xs => slacks w xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def nonemptyRootRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@legal_root_pos) (Realization nonemptyRootSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.Callan.legal_root_pos.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams.nonemptyRootFamily
  realizationSource := none
  generated := false
  arena := .source ⟨nonemptyRootArena⟩
  objectArena := .source ⟨nonemptyRootArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source nonemptyRootArena ⟨nonemptyRootFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize nonemptyRootSignature (fun _ _ x => x.root) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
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

end

end Reg.D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams
