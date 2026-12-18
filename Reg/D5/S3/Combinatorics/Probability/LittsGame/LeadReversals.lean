import D5.S3.Combinatorics.Probability.LittsGame.LeadReversals
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observation of the strict-win lead as the horizon varies. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace Reg.D5.S3.Combinatorics.Probability.LittsGame.LeadReversals

open _root_.D5.S3.Combinatorics.Probability.LittsGame.LeadReversals
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℚ)

private def observe (_ _ : Unit) (n : ℕ) : ℚ := lead n law alice bob

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def zeroLead : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r :=
    (∀ c, 0 < law c) ∧ (∑ c, law c = 1) ∧
    alice ≠ bob ∧ wordMass law alice = wordMass law bob ∧
    overlapCoeff law alice ≠ overlapCoeff law bob ∧
    (∀ n, meanScore n law alice bob = 0) ∧
    (∀ n ≤ 33, ∀ x : Word n, (starts alice x).card + (starts bob x).card ≤ 2) ∧
    0 < lead 26 law alice bob ∧ lead 27 law alice bob < 0 ∧ 0 < r.readout () () 33

private theorem zeroLead_fails : ¬ arena.Law zeroLead := by
  intro h
  exact (lt_irrefl (0 : ℚ)) h.2.2.2.2.2.2.2.2.2

def family : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, zeroLead, zeroLead_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual zeroLead zeroLead_fails
  dependence := by
    intro i
    cases i
    refine ⟨(), 26, 27, ?_⟩
    exact ne_of_gt (lt_trans result.2.2.2.2.2.2.2.2.1 result.2.2.2.2.2.2.2.1)

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Probability.LittsGame.LeadReversals.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Probability.LittsGame.LeadReversals.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Probability.LittsGame.LeadReversals
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Probability.LittsGame.LeadReversals
