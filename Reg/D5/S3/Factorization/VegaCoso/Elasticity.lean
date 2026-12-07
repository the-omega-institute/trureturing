import D5.S3.Factorization.VegaCoso.Elasticity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

open VegaCoso
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Factorization.VegaCoso.Elasticity

abbrev signature : Signature where
  Params := ℝ
  State := fun _ => List FixedOne
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ longer => longer.length) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ R : ℝ, ∃ p : FixedOne, ∃ shorter longer : List FixedOne,
    (∀ a ∈ shorter, Irreducible a) ∧ (∀ a ∈ longer, Irreducible a) ∧
    shorter.prod = p ∧ longer.prod = p ∧ shorter.length = 2 ∧
    2 * R < (r.readout () R longer : ℝ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, hlength⟩ := h 0
  change (2 : ℝ) * 0 < (0 : ℕ) at hlength
  simp at hlength

def evidence : Registration arena (type_of% two_atomic_factorizations_real) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨two_atomic_factorizations_real, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨0, [], [1], ?_⟩
    change (0 : ℕ) ≠ 1
    decide

#print axioms evidence


def registration : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@VegaCoso.two_atomic_factorizations_real)
    (type_of% (realize signature (fun _ _ longer => longer.length) (fun e => nomatch e)))
    Type Unit where
  unitName := `Reg.D5.S3.Factorization.VegaCoso.Elasticity.lengthUnit
  realizationName := `Reg.D5.S3.Factorization.VegaCoso.Elasticity.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ longer => longer.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.VegaCoso.Elasticity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "body", "arg",
        "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Factorization.VegaCoso.Elasticity
