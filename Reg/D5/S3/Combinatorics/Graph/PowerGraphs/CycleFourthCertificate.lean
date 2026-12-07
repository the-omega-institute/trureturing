import D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! A source-bound audit of the closed-walk budget exclusion. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate

open _root_.D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

open scoped Fin.NatCast

noncomputable section

private abbrev walkSignature : Signature :=
  signature Word (fun _ => List Bool) (fun _ => Nat)

private def walkActual : Realization walkSignature :=
  realize walkSignature (fun _ s bs => (run (start s) bs).cost) (fun e => nomatch e)

private def walkIntervention : Realization walkSignature :=
  realize walkSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev walkArena : Arena where
  signature := walkSignature
  Law R := ∀ (s : Word) (bs : List Bool),
    (run (start s) bs).word = s → 11 ≤ (run (start s) bs).len →
    5 ≤ (run (start s) bs).zeros → 5 ≤ (run (start s) bs).ones →
    2 ≤ (run (start s) bs).rises → ¬ R.readout () s bs ≤ 10

private theorem walk_intervention_fails : ¬ walkArena.Law walkIntervention := by
  intro h
  let bs := [false, false, true, true, false, true, true, false, false, false, true]
  exact h 1 bs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def walkEvidence : Registration walkArena (type_of% (@closedWalk_not_cost_le_ten)) where
  actual := walkActual
  bridge := Iff.rfl
  variation := ⟨closedWalk_not_cost_le_ten, walkIntervention, walk_intervention_fails⟩
  sensitivity := sensitivity walkArena.Law walkActual walkIntervention walk_intervention_fails
  dependence := by
    intro role
    cases role
    exact ⟨0, [], [true], by decide⟩

def walkRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@closedWalk_not_cost_le_ten) (Realization walkSignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate.closedWalk_not_cost_le_ten.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate.walkEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨walkArena⟩
  objectArena := .source ⟨walkArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source walkArena ⟨walkEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize walkSignature (fun _ s bs => (run (start s) bs).cost) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev cyclicSignature : Signature :=
  signature Nat (fun n => Fin (n + 1) → Bool) (fun _ => Nat)

private def cyclicActual : Realization cyclicSignature :=
  realize cyclicSignature (fun _ n w => ∑ i : Fin (n + 1), cyclicCharge w i)
    (fun e => nomatch e)

private def cyclicIntervention : Realization cyclicSignature :=
  realize cyclicSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev cyclicArena : Arena where
  signature := cyclicSignature
  Law R := ∀ {n : Nat} (w : Fin (n + 1) → Bool), 11 ≤ n + 1 →
    5 ≤ (∑ i : Fin (n + 1), (!w i).toNat) →
    5 ≤ (∑ i : Fin (n + 1), (w i).toNat) →
    2 ≤ (∑ i : Fin (n + 1), (w i && !w (i - 1)).toNat) →
    ¬ R.readout () n w ≤ 10

private def witnessWord (i : Fin 11) : Bool :=
  [false, false, true, true, false, true, true, false, false, false, true][i.val]!

private theorem cyclic_intervention_fails : ¬ cyclicArena.Law cyclicIntervention := by
  intro h
  exact h (n := 10) witnessWord (by decide) (by decide) (by decide) (by decide) (by decide)

def cyclicEvidence : Registration cyclicArena (type_of% (@cyclic_not_charge_le_ten)) where
  actual := cyclicActual
  bridge := Iff.rfl
  variation := ⟨@cyclic_not_charge_le_ten, cyclicIntervention, cyclic_intervention_fails⟩
  sensitivity := sensitivity cyclicArena.Law cyclicActual cyclicIntervention cyclic_intervention_fails
  dependence := by
    intro role
    cases role
    exact ⟨10, fun _ => false, witnessWord, by decide⟩

def cyclicRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@cyclic_not_charge_le_ten) (Realization cyclicSignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate.cyclic_not_charge_le_ten.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate.cyclicEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cyclicArena⟩
  objectArena := .source ⟨cyclicArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cyclicArena ⟨cyclicEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cyclicSignature (fun _ n w => ∑ i : Fin (n + 1), cyclicCharge w i)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate
