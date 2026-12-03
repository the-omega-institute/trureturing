import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261MinimumOrder
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Register the literal count as the sequence readout in the least-order law. -/

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261MinimumOrder

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261Literal (a)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261MinimumOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

noncomputable section

attribute [local irreducible] a

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => a n) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := IsLeast {r : ℕ | ∃ c : Fin r → ℂ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (R.readout () () (n + r) : ℂ) = ∑ j : Fin r, c j * (R.readout () () (n + j.val) : ℂ)} 10

private theorem zeroReadout_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hle : 10 ≤ (0 : ℕ) := h.2 (show (0 : ℕ) ∈ _ from
    ⟨fun _ => 0, 0, fun _ _ => by simp [zeroReadout, realize]⟩)
  omega

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  by_contra! h
  have hle : 10 ≤ (1 : ℕ) := a233261_least_eventual_order.2
    (show (1 : ℕ) ∈ _ from ⟨fun _ => 1, 0, ?_⟩)
  · omega
  · intro n _
    have heq : a (n + 1) = a n := h () (n + 1) n
    simpa [Fin.sum_univ_one] using congrArg (fun k : ℕ => (k : ℂ)) heq

def family : Registration arena (type_of% @a233261_least_eventual_order) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨a233261_least_eventual_order, zeroReadout, zeroReadout_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroReadout zeroReadout_rejected
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@a233261_least_eventual_order) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261MinimumOrder.auditUnit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261MinimumOrder.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => a n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261MinimumOrder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "body", "arg", "body", "body", "body",
        "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end
end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA233261MinimumOrder
