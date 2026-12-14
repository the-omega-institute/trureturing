import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Exact
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant

open _root_.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev orderSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => Bool)

abbrev orderReadout : Realization orderSignature :=
  realize orderSignature
    (fun _ _ n => @decide (OrdinaryForces target n) (Classical.propDecidable _))
    (fun a => nomatch a)

theorem order_dependence : ObservationalDependence orderSignature orderReadout := by
  classical
  intro role
  refine ⟨(), 16, 17, ?_⟩
  intro h
  have h17 : orderReadout.readout role () 17 = true :=
    decide_eq_true ramsey_seventeen.1.2
  exact not_ordinaryForces_of_le_sixteen le_rfl (of_decide_eq_true (h.trans h17))

namespace Lower

abbrev arena : Arena where
  signature := orderSignature
  Law r := ∀ {n : ℕ}, n ≤ 16 → ¬ r.readout () () n = true

private def rejected : Realization orderSignature :=
  realize orderSignature (fun _ _ _ => true) (fun a => nomatch a)

private theorem rejected_law : ¬ arena.Law rejected := fun h => h (n := 16) le_rfl rfl

def evidence : Registration arena (type_of% @not_ordinaryForces_of_le_sixteen) where
  actual := orderReadout
  bridge := by simp only [arena, orderReadout, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [orderReadout, realize, decide_eq_true_eq]
    using @not_ordinaryForces_of_le_sixteen, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law _ _ rejected_law
  dependence := order_dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@not_ordinaryForces_of_le_sixteen) (Realization orderSignature) Unit True where
  unitName :=
    `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.not_ordinaryForces_of_le_sixteen.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Lower.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize orderSignature
    (fun _ _ n => @decide (OrdinaryForces target n) (Classical.propDecidable _))
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lower

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
