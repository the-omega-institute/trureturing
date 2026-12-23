import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoK2

/-! # The interval endpoint readout in the two-summand off-diagonal Rado bound -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoK2

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.GaiserZavhorodko

abbrev signature : DependentFamily.Signature where
  Params := Unit
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ l => 3 * l) (fun e => nomatch e)

abbrev arena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ (l : ℕ) (_hl : 98 ≤ l) (colour : ℕ → Bool),
    (∃ a b : ℕ, (0 < a ∧ a ≤ R.readout () () l ∧ colour a = true) ∧
      (0 < b ∧ b ≤ 3 * l ∧ colour b = true) ∧
      (0 < a + b ∧ a + b ≤ 3 * l ∧ colour (a + b) = true)) ∨
    (∃ v : ℕ, (0 < v ∧ v ≤ 3 * l ∧ colour v = false) ∧ ∃ u : List ℕ,
      u.length = l ∧ (∀ d ∈ u, 0 < d ∧ d ≤ 3 * l ∧ colour d = false) ∧
      (u.map (fun d : ℕ => (1 : ℚ) / d)).sum = (1 : ℚ) / v)

abbrev sourceScope := type_of% (@result)

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  rcases h 98 (by decide) (fun _ => true) with ⟨a, _, ha, _⟩ | ⟨_, hv, _⟩
  · exact (Nat.not_le_of_lt ha.1) ha.2.1
  · exact Bool.noConfusion hv.2.2

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 98, 99, ?_⟩
    change 294 ≠ (297 : ℕ)
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@result) (DependentFamily.Realization signature) Type Unit where
  unitName := `GaiserZavhorodko.result.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoK2.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature
    (fun _ _ l => 3 * l) (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoK2
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "arg",
        "body", "fn", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoK2
