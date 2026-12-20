import Mathlib.Util.TermReduce
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.LinFu.Callan
open _root_.D5.S3.Combinatorics.Permutation.LinFu.Callan.Inversion110

noncomputable section


open scoped List

private theorem fitsLeaf (k : Nat) (hk : 1 ≤ k) : Fits (k : Int) F := by
  refine ⟨by decide, ?_, fun _ => rfl⟩
  exact_mod_cast hk

private theorem fitsUnary : Fits (1 : Int) B := by
  unfold Fits B
  decide

private theorem validEmpty : Valid [] := by
  constructor
  · trivial
  · intro a b hab h
    simp at h

private theorem oneMaskBinary : ∀ a ∈ ([1] : List Nat), a ≤ 1 := by
  simp

-- The kernel model of Nat.ble supplies a closed decision for the same cutoff.
private def logicalLE : Nat → Nat → Bool
  | .zero, _ => true
  | .succ _, .zero => false
  | .succ a, .succ b => logicalLE a b

private theorem logicalLE_eq (a b : Nat) : logicalLE a b = Nat.ble a b := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
    cases b with
    | zero => rfl
    | succ b => exact ih b

private theorem logicalLE_reflects (a : Nat) : (logicalLE a 1).Reflects (a ≤ 1) := by
  rw [logicalLE_eq]
  exact (Nat.decLe a 1).reflects_decide

private def leOneDecision (a : Nat) : Decidable (a ≤ 1) :=
  ⟨logicalLE a 1, logicalLE_reflects a⟩

private abbrev lowMemberSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => List Nat)

private def lowMemberActual : Realization lowMemberSignature :=
  realize lowMemberSignature (fun _ _ xs => low xs) (fun e => nomatch e)

private def lowMemberRejected : Realization lowMemberSignature :=
  realize lowMemberSignature (fun _ _ _ => [2]) (fun e => nomatch e)

private abbrev lowMemberArena : Arena where
  signature := lowMemberSignature
  Law r := ∀ {xs : List Nat} {a : Nat}, a ∈ r.readout () () xs → a ≤ 1

private theorem lowMemberRejects : ¬ lowMemberArena.Law lowMemberRejected := by
  intro h
  exact (by decide : ¬ 2 ≤ 1) (h (xs := []) (a := 2) (show 2 ∈ ([2] : List Nat) by decide))

def lowMemberFamily : Registration lowMemberArena (type_of% @low_mem) where
  actual := lowMemberActual
  bridge := Iff.rfl
  variation := ⟨@low_mem, lowMemberRejected, lowMemberRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    lowMemberArena.Law lowMemberActual lowMemberRejected lowMemberRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [1], by decide⟩

private abbrev maskFromOperationSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => List Nat)

private def maskFromOperationActual : Realization maskFromOperationSignature :=
  realize maskFromOperationSignature (fun _ _ ms => promotionMask (ms.count 0 + 1) (promotionOp ms)) (fun e => nomatch e)

private def maskFromOperationRejected : Realization maskFromOperationSignature :=
  realize maskFromOperationSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev maskFromOperationArena : Arena where
  signature := maskFromOperationSignature
  Law r := ∀ {ms : List Nat}, (∀ a ∈ ms, a ≤ 1) →
          ¬ [1, 1, 0] <+ ms → r.readout () () ms = ms

private theorem maskFromOperationRejects : ¬ maskFromOperationArena.Law maskFromOperationRejected := by
  intro h
  have he : ([] : List Nat) = [1] := h oneMaskBinary (by decide)
  cases he

def maskFromOperationFamily : Registration maskFromOperationArena (type_of% @mask_promotionOp) where
  actual := maskFromOperationActual
  bridge := Iff.rfl
  variation := ⟨@mask_promotionOp, maskFromOperationRejected, maskFromOperationRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    maskFromOperationArena.Law maskFromOperationActual maskFromOperationRejected maskFromOperationRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [1], by decide⟩

private abbrev maskBinarySignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat)
    (fun _ => Op) (fun _ => List Nat)

private def maskBinaryActual : Realization maskBinarySignature :=
  realize maskBinarySignature (fun _ k a => promotionMask k a) (fun e => nomatch e)

private def maskBinaryRejected : Realization maskBinarySignature :=
  realize maskBinarySignature (fun _ _ _ => [2]) (fun e => nomatch e)

private abbrev maskBinaryArena : Arena where
  signature := maskBinarySignature
  Law r := ∀ (k : Nat) (a : Op), ∀ b ∈ r.readout () k a, b ≤ 1

private theorem maskBinaryRejects : ¬ maskBinaryArena.Law maskBinaryRejected := by
  intro h
  exact (by decide : ¬ 2 ≤ 1) (h 1 F 2 (show 2 ∈ ([2] : List Nat) by decide))

def maskBinaryFamily : Registration maskBinaryArena (type_of% @promotionMask_le_one) where
  actual := maskBinaryActual
  bridge := Iff.rfl
  variation := ⟨@promotionMask_le_one, maskBinaryRejected, maskBinaryRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    maskBinaryArena.Law maskBinaryActual maskBinaryRejected maskBinaryRejects
  dependence := by
    intro role
    cases role
    exact ⟨1, F, B, by decide⟩

private abbrev operationFitsSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => Op)

private def operationFitsActual : Realization operationFitsSignature :=
  realize operationFitsSignature (fun _ _ ms => promotionOp ms) (fun e => nomatch e)

private def operationFitsRejected : Realization operationFitsSignature :=
  realize operationFitsSignature (fun _ _ _ => ⟨0, 0⟩) (fun e => nomatch e)

private abbrev operationFitsArena : Arena where
  signature := operationFitsSignature
  Law r := ∀ (ms : List Nat), (∀ a ∈ ms, a ≤ 1) → ¬ [1, 1, 0] <+ ms →
          Fits ((ms.count 0 + 1 : Nat) : Int) (r.readout () () ms)

private theorem operationFitsRejects : ¬ operationFitsArena.Law operationFitsRejected := by
  intro h
  exact (by decide : ¬ 1 ≤ 0) (h [1] oneMaskBinary (by decide)).1

def operationFitsFamily : Registration operationFitsArena (type_of% @promotionOp_fits) where
  actual := operationFitsActual
  bridge := Iff.rfl
  variation := ⟨@promotionOp_fits, operationFitsRejected, operationFitsRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    operationFitsArena.Law operationFitsActual operationFitsRejected operationFitsRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [1], by decide⟩

private abbrev operationFromMaskSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => Op)

private def operationFromMaskActual : Realization operationFromMaskSignature :=
  realize operationFromMaskSignature (fun _ _ ms => promotionOp ms) (fun e => nomatch e)

private def operationFromMaskRejected : Realization operationFromMaskSignature :=
  realize operationFromMaskSignature (fun _ _ _ => F) (fun e => nomatch e)

private abbrev operationFromMaskArena : Arena where
  signature := operationFromMaskSignature
  Law r := ∀ {a : Op} {k : Nat}, Fits (k : Int) a →
          r.readout () () (promotionMask k a) = a

private theorem operationFromMaskRejects : ¬ operationFromMaskArena.Law operationFromMaskRejected := by
  intro h
  have he : F = B := h (a := B) (k := 1) fitsUnary
  exact (by decide : F ≠ B) he

def operationFromMaskFamily : Registration operationFromMaskArena (type_of% @promotionOp_mask) where
  actual := operationFromMaskActual
  bridge := Iff.rfl
  variation := ⟨@promotionOp_mask, operationFromMaskRejected, operationFromMaskRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    operationFromMaskArena.Law operationFromMaskActual operationFromMaskRejected operationFromMaskRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [1], by decide⟩

private abbrev maskLengthSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat)
    (fun _ => Op) (fun _ => List Nat)

private def maskLengthActual : Realization maskLengthSignature :=
  realize maskLengthSignature (fun _ k a => promotionMask k a) (fun e => nomatch e)

private def maskLengthRejected : Realization maskLengthSignature :=
  realize maskLengthSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev maskLengthArena : Arena where
  signature := maskLengthSignature
  Law r := ∀ {a : Op} {k : Nat}, Fits (k : Int) a →
          (r.readout () k a).length = k + a.degree - 1

private theorem maskLengthRejects : ¬ maskLengthArena.Law maskLengthRejected := by
  intro h
  have he : 0 = 1 := h (a := B) (k := 1) fitsUnary
  cases he

def maskLengthFamily : Registration maskLengthArena (type_of% @promotionMask_length) where
  actual := maskLengthActual
  bridge := Iff.rfl
  variation := ⟨@promotionMask_length, maskLengthRejected, maskLengthRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    maskLengthArena.Law maskLengthActual maskLengthRejected maskLengthRejects
  dependence := by
    intro role
    cases role
    exact ⟨1, F, B, by decide⟩

private abbrev maskZeroCountSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat)
    (fun _ => Op) (fun _ => List Nat)

private def maskZeroCountActual : Realization maskZeroCountSignature :=
  realize maskZeroCountSignature (fun _ k a => promotionMask k a) (fun e => nomatch e)

private def maskZeroCountRejected : Realization maskZeroCountSignature :=
  realize maskZeroCountSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev maskZeroCountArena : Arena where
  signature := maskZeroCountSignature
  Law r := ∀ {a : Op} {k : Nat}, Fits (k : Int) a →
          (r.readout () k a).count 0 + 1 = k

private theorem maskZeroCountRejects : ¬ maskZeroCountArena.Law maskZeroCountRejected := by
  intro h
  have he : 1 = 2 := h (a := F) (k := 2) (fitsLeaf 2 (by decide))
  cases he

def maskZeroCountFamily : Registration maskZeroCountArena (type_of% @promotionMask_count_zero) where
  actual := maskZeroCountActual
  bridge := Iff.rfl
  variation := ⟨@promotionMask_count_zero, maskZeroCountRejected, maskZeroCountRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    maskZeroCountArena.Law maskZeroCountActual maskZeroCountRejected maskZeroCountRejects
  dependence := by
    intro role
    cases role
    exact ⟨1, F, B, by decide⟩

private abbrev restorationLengthSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (List Nat)
    (fun _ => List Nat) (fun _ => List Nat)

private def restorationLengthActual : Realization restorationLengthSignature :=
  realize restorationLengthSignature (fun _ xs ms => restore xs ms) (fun e => nomatch e)

private def restorationLengthRejected : Realization restorationLengthSignature :=
  realize restorationLengthSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev restorationLengthArena : Arena where
  signature := restorationLengthSignature
  Law r := ∀ (xs ms : List Nat),
          (r.readout () xs ms).length = xs.length

private theorem restorationLengthRejects : ¬ restorationLengthArena.Law restorationLengthRejected := by
  intro h
  have he : 0 = 1 := h [0] [1]
  cases he

def restorationLengthFamily : Registration restorationLengthArena (type_of% @restore_length) where
  actual := restorationLengthActual
  bridge := Iff.rfl
  variation := ⟨@restore_length, restorationLengthRejected, restorationLengthRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    restorationLengthArena.Law restorationLengthActual restorationLengthRejected restorationLengthRejects
  dependence := by
    intro role
    cases role
    exact ⟨[0], [0], [1], by decide⟩

private abbrev collapseRestorationSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (List Nat)
    (fun _ => List Nat) (fun _ => List Nat)

private def collapseRestorationActual : Realization collapseRestorationSignature :=
  realize collapseRestorationSignature (fun _ xs ms => restore xs ms) (fun e => nomatch e)

private def collapseRestorationRejected : Realization collapseRestorationSignature :=
  realize collapseRestorationSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev collapseRestorationArena : Arena where
  signature := collapseRestorationSignature
  Law r := ∀ {xs ms : List Nat}, (∀ a ∈ ms, a ≤ 1) →
          collapse (r.readout () xs ms) = xs

private theorem collapseRestorationRejects : ¬ collapseRestorationArena.Law collapseRestorationRejected := by
  intro h
  have he : ([] : List Nat) = [0] := h (xs := [0]) oneMaskBinary
  cases he

def collapseRestorationFamily : Registration collapseRestorationArena (type_of% @collapse_restore) where
  actual := collapseRestorationActual
  bridge := Iff.rfl
  variation := ⟨@collapse_restore, collapseRestorationRejected, collapseRestorationRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    collapseRestorationArena.Law collapseRestorationActual collapseRestorationRejected collapseRestorationRejects
  dependence := by
    intro role
    cases role
    exact ⟨[0], [0], [1], by decide⟩

private abbrev lowConsSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => List Nat)

private def lowConsActual : Realization lowConsSignature :=
  realize lowConsSignature (fun _ _ xs => low xs) (fun e => nomatch e)

private def lowConsRejected : Realization lowConsSignature :=
  realize lowConsSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev lowConsArena : Arena where
  signature := lowConsSignature
  Law r := ∀ (a : Nat) (xs : List Nat),
          r.readout () () (a :: xs) = @ite (List Nat) (a ≤ 1) (leOneDecision a)
            (a :: low xs) (low xs)

private theorem lowConsRejects : ¬ lowConsArena.Law lowConsRejected := by
  intro h
  have he : ([] : List Nat) = [1] := h 1 []
  cases he

private theorem lowConsBridge :
    (type_of% @low_cons) ↔ lowConsArena.Law lowConsActual := by
  change _ ↔ ∀ (a : Nat) (xs : List Nat),
    low (a :: xs) = @ite (List Nat) (a ≤ 1) (leOneDecision a) (a :: low xs) (low xs)
  exact forall_congr' fun a => forall_congr' fun xs => by
    rw [show leOneDecision a = Nat.decLe a 1 from Subsingleton.elim _ _]

def lowConsFamily : Registration lowConsArena (type_of% @low_cons) where
  actual := lowConsActual
  bridge := lowConsBridge
  variation := ⟨lowConsBridge.mp (@low_cons), lowConsRejected, lowConsRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    lowConsArena.Law lowConsActual lowConsRejected lowConsRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [1], by decide⟩

private abbrev collapseConsSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => List Nat)

private def collapseConsActual : Realization collapseConsSignature :=
  realize collapseConsSignature (fun _ _ xs => collapse xs) (fun e => nomatch e)

private def collapseConsRejected : Realization collapseConsSignature :=
  realize collapseConsSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev collapseConsArena : Arena where
  signature := collapseConsSignature
  Law r := ∀ (a : Nat) (xs : List Nat),
          r.readout () () (a :: xs) = (delta% a.pred) :: collapse xs

private theorem collapseConsRejects : ¬ collapseConsArena.Law collapseConsRejected := by
  intro h
  have he : ([] : List Nat) = [0] := h 1 []
  cases he

def collapseConsFamily : Registration collapseConsArena (type_of% @collapse_cons) where
  actual := collapseConsActual
  bridge := Iff.rfl
  variation := ⟨@collapse_cons, collapseConsRejected, collapseConsRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    collapseConsArena.Law collapseConsActual collapseConsRejected collapseConsRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [1], by decide⟩

private abbrev lowRestorationSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (List Nat)
    (fun _ => List Nat) (fun _ => List Nat)

private def lowRestorationActual : Realization lowRestorationSignature :=
  realize lowRestorationSignature (fun _ xs ms => restore xs ms) (fun e => nomatch e)

private def lowRestorationRejected : Realization lowRestorationSignature :=
  realize lowRestorationSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev lowRestorationArena : Arena where
  signature := lowRestorationSignature
  Law r := ∀ {xs ms : List Nat}, ms.length = xs.count 0 →
          (∀ a ∈ ms, a ≤ 1) → low (r.readout () xs ms) = ms

private theorem lowRestorationRejects : ¬ lowRestorationArena.Law lowRestorationRejected := by
  intro h
  have he : ([] : List Nat) = [1] := h (xs := [0]) (ms := [1]) rfl oneMaskBinary
  cases he

def lowRestorationFamily : Registration lowRestorationArena (type_of% @low_restore) where
  actual := lowRestorationActual
  bridge := Iff.rfl
  variation := ⟨@low_restore, lowRestorationRejected, lowRestorationRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    lowRestorationArena.Law lowRestorationActual lowRestorationRejected lowRestorationRejects
  dependence := by
    intro role
    cases role
    exact ⟨[0], [0], [1], by decide⟩

private abbrev restorationFromCollapseSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => List Nat)

private def restorationFromCollapseActual : Realization restorationFromCollapseSignature :=
  realize restorationFromCollapseSignature (fun _ _ ys => restore (collapse ys) (low ys)) (fun e => nomatch e)

private def restorationFromCollapseRejected : Realization restorationFromCollapseSignature :=
  realize restorationFromCollapseSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev restorationFromCollapseArena : Arena where
  signature := restorationFromCollapseSignature
  Law r := ∀ (ys : List Nat), r.readout () () ys = ys

private theorem restorationFromCollapseRejects : ¬ restorationFromCollapseArena.Law restorationFromCollapseRejected := by
  intro h
  have he : ([] : List Nat) = [1] := h [1]
  cases he

def restorationFromCollapseFamily : Registration restorationFromCollapseArena (type_of% @restore_collapse_low) where
  actual := restorationFromCollapseActual
  bridge := Iff.rfl
  variation := ⟨@restore_collapse_low, restorationFromCollapseRejected, restorationFromCollapseRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    restorationFromCollapseArena.Law restorationFromCollapseActual restorationFromCollapseRejected restorationFromCollapseRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [1], by decide⟩

private abbrev lowLengthSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => List Nat)

private def lowLengthActual : Realization lowLengthSignature :=
  realize lowLengthSignature (fun _ _ ys => low ys) (fun e => nomatch e)

private def lowLengthRejected : Realization lowLengthSignature :=
  realize lowLengthSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev lowLengthArena : Arena where
  signature := lowLengthSignature
  Law r := ∀ (ys : List Nat), (r.readout () () ys).length = (collapse ys).count 0

private theorem lowLengthRejects : ¬ lowLengthArena.Law lowLengthRejected := by
  intro h
  have he : 0 = 1 := h [1]
  cases he

def lowLengthFamily : Registration lowLengthArena (type_of% @low_length) where
  actual := lowLengthActual
  bridge := Iff.rfl
  variation := ⟨@low_length, lowLengthRejected, lowLengthRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    lowLengthArena.Law lowLengthActual lowLengthRejected lowLengthRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [1], by decide⟩

private abbrev lowZeroCountSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => List Nat)

private def lowZeroCountActual : Realization lowZeroCountSignature :=
  realize lowZeroCountSignature (fun _ _ ys => low ys) (fun e => nomatch e)

private def lowZeroCountRejected : Realization lowZeroCountSignature :=
  realize lowZeroCountSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev lowZeroCountArena : Arena where
  signature := lowZeroCountSignature
  Law r := ∀ (ys : List Nat), (r.readout () () ys).count 0 = ys.count 0

private theorem lowZeroCountRejects : ¬ lowZeroCountArena.Law lowZeroCountRejected := by
  intro h
  have he : 0 = 1 := h [0]
  cases he

def lowZeroCountFamily : Registration lowZeroCountArena (type_of% @low_count_zero) where
  actual := lowZeroCountActual
  bridge := Iff.rfl
  variation := ⟨@low_count_zero, lowZeroCountRejected, lowZeroCountRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    lowZeroCountArena.Law lowZeroCountActual lowZeroCountRejected lowZeroCountRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [0], by decide⟩

private abbrev lowCountSumSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => List Nat)

private def lowCountSumActual : Realization lowCountSumSignature :=
  realize lowCountSumSignature (fun _ _ ys => low ys) (fun e => nomatch e)

private def lowCountSumRejected : Realization lowCountSumSignature :=
  realize lowCountSumSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev lowCountSumArena : Arena where
  signature := lowCountSumSignature
  Law r := ∀ (ys : List Nat),
          (r.readout () () ys).count 0 + (low ys).count 1 = (low ys).length

private theorem lowCountSumRejects : ¬ lowCountSumArena.Law lowCountSumRejected := by
  intro h
  have he : 0 = 1 := h [0]
  cases he

def lowCountSumFamily : Registration lowCountSumArena (type_of% @low_count_sum) where
  actual := lowCountSumActual
  bridge := Iff.rfl
  variation := ⟨@low_count_sum, lowCountSumRejected, lowCountSumRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    lowCountSumArena.Law lowCountSumActual lowCountSumRejected lowCountSumRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [0], by decide⟩

private abbrev validRestorationSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (List Nat)
    (fun _ => List Nat) (fun _ => List Nat)

private def validRestorationActual : Realization validRestorationSignature :=
  realize validRestorationSignature (fun _ xs ms => restore xs ms) (fun e => nomatch e)

private def validRestorationRejected : Realization validRestorationSignature :=
  realize validRestorationSignature (fun _ _ _ => [2]) (fun e => nomatch e)

private abbrev validRestorationArena : Arena where
  signature := validRestorationSignature
  Law r := ∀ {xs : List Nat} {k : Nat} {a : Op}, Valid xs → Fits (k : Int) a →
          xs.count 0 = k + a.degree - 1 → Valid (0 :: r.readout () xs (promotionMask k a))

private theorem validRestorationRejects : ¬ validRestorationArena.Law validRestorationRejected := by
  intro h
  have he : Valid [0, 2] := h (xs := []) (k := 1) (a := F)
    validEmpty (fitsLeaf 1 (by decide)) rfl
  exact (by decide : ¬ 2 < 2) he.1.2.1

def validRestorationFamily : Registration validRestorationArena (type_of% @restore_valid) where
  actual := validRestorationActual
  bridge := Iff.rfl
  variation := ⟨@restore_valid, validRestorationRejected, validRestorationRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    validRestorationArena.Law validRestorationActual validRestorationRejected validRestorationRejects
  dependence := by
    intro role
    cases role
    exact ⟨[0], [0], [1], by decide⟩

def lowMemberRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@low_mem) (Realization lowMemberSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.low_mem.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.lowMemberFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lowMemberArena⟩
  objectArena := .source ⟨lowMemberArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lowMemberArena ⟨lowMemberFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lowMemberSignature (fun _ _ xs => low xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def maskFromOperationRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@mask_promotionOp) (Realization maskFromOperationSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.mask_promotionOp.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.maskFromOperationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨maskFromOperationArena⟩
  objectArena := .source ⟨maskFromOperationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source maskFromOperationArena ⟨maskFromOperationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize maskFromOperationSignature (fun _ _ ms => promotionMask (ms.count 0 + 1) (promotionOp ms)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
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

def maskBinaryRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@promotionMask_le_one) (Realization maskBinarySignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.promotionMask_le_one.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.maskBinaryFamily
  realizationSource := none
  generated := false
  arena := .source ⟨maskBinaryArena⟩
  objectArena := .source ⟨maskBinaryArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source maskBinaryArena ⟨maskBinaryFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize maskBinarySignature (fun _ k a => promotionMask k a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def operationFitsRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@promotionOp_fits) (Realization operationFitsSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.promotionOp_fits.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.operationFitsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨operationFitsArena⟩
  objectArena := .source ⟨operationFitsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source operationFitsArena ⟨operationFitsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize operationFitsSignature (fun _ _ ms => promotionOp ms) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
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

def operationFromMaskRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@promotionOp_mask) (Realization operationFromMaskSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.promotionOp_mask.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.operationFromMaskFamily
  realizationSource := none
  generated := false
  arena := .source ⟨operationFromMaskArena⟩
  objectArena := .source ⟨operationFromMaskArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source operationFromMaskArena ⟨operationFromMaskFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize operationFromMaskSignature (fun _ _ ms => promotionOp ms) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def maskLengthRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@promotionMask_length) (Realization maskLengthSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.promotionMask_length.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.maskLengthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨maskLengthArena⟩
  objectArena := .source ⟨maskLengthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source maskLengthArena ⟨maskLengthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize maskLengthSignature (fun _ k a => promotionMask k a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def maskZeroCountRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@promotionMask_count_zero) (Realization maskZeroCountSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.promotionMask_count_zero.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.maskZeroCountFamily
  realizationSource := none
  generated := false
  arena := .source ⟨maskZeroCountArena⟩
  objectArena := .source ⟨maskZeroCountArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source maskZeroCountArena ⟨maskZeroCountFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize maskZeroCountSignature (fun _ k a => promotionMask k a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def restorationLengthRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@restore_length) (Realization restorationLengthSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.restore_length.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.restorationLengthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨restorationLengthArena⟩
  objectArena := .source ⟨restorationLengthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source restorationLengthArena ⟨restorationLengthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize restorationLengthSignature (fun _ xs ms => restore xs ms) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def collapseRestorationRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@collapse_restore) (Realization collapseRestorationSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.collapse_restore.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.collapseRestorationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨collapseRestorationArena⟩
  objectArena := .source ⟨collapseRestorationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source collapseRestorationArena ⟨collapseRestorationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize collapseRestorationSignature (fun _ xs ms => restore xs ms) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def lowConsRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@low_cons) (Realization lowConsSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.low_cons.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.lowConsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lowConsArena⟩
  objectArena := .source ⟨lowConsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lowConsArena ⟨lowConsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lowConsSignature (fun _ _ xs => low xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def collapseConsRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@collapse_cons) (Realization collapseConsSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.collapse_cons.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.collapseConsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨collapseConsArena⟩
  objectArena := .source ⟨collapseConsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source collapseConsArena ⟨collapseConsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize collapseConsSignature (fun _ _ xs => collapse xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def lowRestorationRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@low_restore) (Realization lowRestorationSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.low_restore.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.lowRestorationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lowRestorationArena⟩
  objectArena := .source ⟨lowRestorationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lowRestorationArena ⟨lowRestorationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lowRestorationSignature (fun _ xs ms => restore xs ms) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def restorationFromCollapseRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@restore_collapse_low) (Realization restorationFromCollapseSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.restore_collapse_low.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.restorationFromCollapseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨restorationFromCollapseArena⟩
  objectArena := .source ⟨restorationFromCollapseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source restorationFromCollapseArena ⟨restorationFromCollapseFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize restorationFromCollapseSignature (fun _ _ ys => restore (collapse ys) (low ys)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def lowLengthRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@low_length) (Realization lowLengthSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.low_length.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.lowLengthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lowLengthArena⟩
  objectArena := .source ⟨lowLengthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lowLengthArena ⟨lowLengthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lowLengthSignature (fun _ _ ys => low ys) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def lowZeroCountRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@low_count_zero) (Realization lowZeroCountSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.low_count_zero.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.lowZeroCountFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lowZeroCountArena⟩
  objectArena := .source ⟨lowZeroCountArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lowZeroCountArena ⟨lowZeroCountFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lowZeroCountSignature (fun _ _ ys => low ys) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def lowCountSumRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@low_count_sum) (Realization lowCountSumSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.low_count_sum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.lowCountSumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lowCountSumArena⟩
  objectArena := .source ⟨lowCountSumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lowCountSumArena ⟨lowCountSumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lowCountSumSignature (fun _ _ ys => low ys) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def validRestorationRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@restore_valid) (Realization validRestorationSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.restore_valid.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion.validRestorationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨validRestorationArena⟩
  objectArena := .source ⟨validRestorationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source validRestorationArena ⟨validRestorationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize validRestorationSignature (fun _ xs ms => restore xs ms) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion
