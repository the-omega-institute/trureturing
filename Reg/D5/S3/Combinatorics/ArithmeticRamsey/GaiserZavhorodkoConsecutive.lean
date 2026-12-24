import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoConsecutive

/-! # The interval endpoint readout for consecutive additive and reciprocal lengths -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoConsecutive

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
  DependentFamily.realize signature (fun _ _ l => 3 * l * (l + 1)) (fun e => nomatch e)

abbrev arena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ {l : ℕ} (_hl : 5 ≤ l),
    let forces (n : ℕ) : Prop :=
      ∀ colour : ℕ → Bool, HasRed (l + 1) n colour ∨
        ∃ (u : List ℕ) (v : ℕ), u.length = l ∧
          (u.map fun x : ℕ => (1 : ℚ) / x).sum = (1 : ℚ) / v ∧
          (∀ x ∈ u, InColour n colour false x) ∧ InColour n colour false v
    forces (R.readout () () l) ∧ ∀ n < 3 * l * (l + 1), ¬ forces n

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := (h (l := 5) (by decide)).1
  rcases hzero (fun _ => true) with ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩
  · exact (Nat.not_le_of_lt hv.1) hv.2.1
  · exact (Nat.not_le_of_lt hv.1) hv.2.1

def familyRegistration : DependentFamily.Registration arena (type_of% (@exactEndpointConsecutive)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exactEndpointConsecutive, rejected, rejected_law⟩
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
    refine ⟨(), 5, 6, ?_⟩
    change 90 ≠ (126 : ℕ)
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@exactEndpointConsecutive) (DependentFamily.Realization signature) Type Unit where
  unitName := `GaiserZavhorodko.exactEndpointConsecutive.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoConsecutive.familyRegistration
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
    (fun _ _ l => 3 * l * (l + 1)) (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoConsecutive
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoConsecutive
