import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.WreathProducts.McCullochLee
import Reg.Support.DependentFamily

/-! The rank-indexed cardinality readout in the strictly increasing family. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.FiniteGroups.WreathProducts.McCullochLee

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.WreathProducts.McCullochLee
open LeanInformationAudit

local notation "Eₙ" => (fun n : ℕ => Multiplicative (Fin n → ZMod 2))
local notation "Gₙ" => (fun n : ℕ => alternatingGroup (Fin 5) ≀ᵣ Eₙ n)

@[reducible] def signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

@[reducible] def arena : Arena where
  signature := signature
  Law f := ∃ (k : ℕ) (r : ℚ), k = 60 ∧ 0 < k ∧ r = 1 / 2 ∧ 0 < r ∧ r < 1 ∧
    Infinite {n : ℕ // 4 ≤ n} ∧ StrictMono (f.readout () ()) ∧
    (∀ ⦃m n : ℕ⦄, m ≠ n → ¬ Nonempty (Gₙ m ≃* Gₙ n)) ∧
    ∀ n : ℕ, 4 ≤ n →
      Finite (Gₙ n) ∧
      ¬ Group.IsSolvable (Gₙ n) ∧
      IsLeast {N : Subgroup (Gₙ n) | N.Normal ∧ N ≠ ⊥}
        (RegularWreathProduct.rightHom : Gₙ n →* Eₙ n).ker ∧
      Nonempty ((Gₙ n ⧸ (RegularWreathProduct.rightHom : Gₙ n →* Eₙ n).ker) ≃* Eₙ n) ∧
      (∀ g : Gₙ n, orderOf g ∣ k) ∧
      r < (Nat.card {g : Gₙ n // orderOf g = k} : ℚ) / Nat.card (Gₙ n)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => Nat.card (Gₙ n)) (fun a => nomatch a)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private theorem constant_zero_fails : ¬ arena.Law constantZero := by
  rintro ⟨_, _, _, _, _, _, _, _, hStrict, _⟩
  exact Nat.lt_irrefl 0 (hStrict (Nat.zero_lt_succ 0))

noncomputable def evidence : Registration arena (type_of% (@question_6_1_5)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨question_6_1_5, constantZero, constant_zero_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨constantZero, ?_, rfl, constant_zero_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro a
      exact nomatch a
  dependence := by
    rintro ⟨⟩
    obtain ⟨_, _, _, _, _, _, _, _, hStrict, _⟩ := question_6_1_5
    exact ⟨(), 0, 1, (hStrict (Nat.zero_lt_succ 0)).ne⟩

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@question_6_1_5) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.FiniteGroups.WreathProducts.McCullochLee.question_6_1_5.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.WreathProducts.McCullochLee.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => Nat.card (Gₙ n)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.WreathProducts.McCullochLee
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "fn",
        "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.FiniteGroups.WreathProducts.McCullochLee
