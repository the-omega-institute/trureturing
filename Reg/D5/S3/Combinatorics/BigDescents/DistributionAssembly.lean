import D5.S3.Combinatorics.BigDescents.DistributionAssembly
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.BigDescents.DistributionAssembly

open _root_.D5.S3.Combinatorics.BigDescents
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev Params := (_P : Finset (List ℕ)) × ℕ
private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Params (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ p k => problem42Coefficient p.1 p.2 k) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {P : Finset (List ℕ)} (_hP : P ∈ problem42Bases) (n k : ℕ),
    problem42Frequency P n k = R.readout () ⟨P, n⟩ k

private def fullBasis : Finset (List ℕ) :=
  { [1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1] }

private theorem fullBasis_mem : fullBasis ∈ problem42Bases := by
  decide

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hz : problem42Frequency fullBasis 0 0 = 0 := by
    exact law fullBasis_mem 0 0
  have hone : problem42Frequency fullBasis 0 0 = 1 := by
    exact (problem42_distribution fullBasis_mem 0 0).trans (problem42Coefficient_small fullBasis_mem (by decide) 0)
  omega

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro ⟨⟩
  refine ⟨⟨fullBasis, 0⟩, 0, 1, ?_⟩
  change problem42Coefficient fullBasis 0 0 ≠ problem42Coefficient fullBasis 0 1
  rw [problem42Coefficient_small fullBasis_mem (by decide),
    problem42Coefficient_small fullBasis_mem (by decide)]
  decide

def sourceRegistration : Registration arena (type_of% @problem42_distribution) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem42_distribution, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := actual_dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@problem42_distribution) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.BigDescents.DistributionAssembly.unit
  realizationName := `Reg.D5.S3.Combinatorics.BigDescents.DistributionAssembly.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p k => problem42Coefficient p.1 p.2 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.BigDescents.DistributionAssembly
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.BigDescents.DistributionAssembly
