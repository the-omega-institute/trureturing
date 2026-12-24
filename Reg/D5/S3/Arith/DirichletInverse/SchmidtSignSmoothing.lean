import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing

open _root_.D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

abbrev signature : Signature where
  Params := Unit
  State := fun _ => AF
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ f => f 2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Vary the value at two in the mixed-sign witness, keeping both counterexample
predicates and the positive regime fixed. -/
def arena : Arena where
  signature := signature
  Law r :=
    (∃ f g : AF, SourceCounterexample f g ∧ ∀ n > 0, 0 < f n) ∧
    (∃ f g : AF, SourceCounterexample f g ∧ r.readout () () f = -1)

private theorem zeroReadout_fails : ¬ arena.Law zeroReadout := by
  rintro ⟨_, ⟨f, _, _, h⟩⟩
  change (0 : ℤ) = -1 at h
  omega

def registration : Registration arena (type_of% conjecture_1_99_counterexamples) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨conjecture_1_99_counterexamples, zeroReadout, zeroReadout_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroReadout, ?_, rfl, zeroReadout_fails⟩
      intro j h
      exact (h (@Subsingleton.elim Unit _ j i)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    obtain ⟨f, _, _, h⟩ := conjecture_1_99_counterexamples.2
    refine ⟨(), f, (0 : AF), ?_⟩
    change f 2 ≠ (0 : AF) 2
    rw [h]
    simp

def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    conjecture_1_99_counterexamples (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing.conjecture_1_99_counterexamples.audit
  realizationName := `Reg.D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => f 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing
