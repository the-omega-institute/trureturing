import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowIntegerDomination
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowIntegerDomination

open _root_.D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowIntegerDomination
open _root_.D5.S3.Combinatorics.Graph.Domination.LeeLiuThreeRowIntegerDomination (gamma2)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.SingleDependentReadout (sensitivity)

set_option autoImplicit false
noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => gamma2 4 n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 49 ≤ n → R.readout () () n = 2 * n - (n - 9) / 10

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h49 : (0 : ℕ) = 2 * 49 - (49 - 9) / 10 := h 49 (by decide)
  norm_num at h49

def source : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨(), 49, 50, ?_⟩
    change gamma2 4 49 ≠ gamma2 4 50
    rw [result 49 (by decide), result 50 (by decide)]
    decide

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowIntegerDomination.unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => gamma2 4 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowIntegerDomination
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowIntegerDomination
