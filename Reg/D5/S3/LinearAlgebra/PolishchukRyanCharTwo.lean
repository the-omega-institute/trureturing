import LeanInformationAuditInterface.Contract.Registration
import D5.S3.LinearAlgebra.PolishchukRyanCharTwo
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# The pairwise radius of the projective permutation orbit
-/

namespace Reg.D5.S3.LinearAlgebra.PolishchukRyanCharTwo

open _root_.PolishchukRyan
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ q => q) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (K : Type u) [DivisionRing K] [CharP K 2] (q : ℕ), IsPrimePow q → Odd q →
    ∃ (P G : Type) (_ : Fintype P) (_ : Group G) (_ : Finite G) (_ : MulAction G P)
      (A₀ : Submodule K (P → K)),
      let A := fun g : G => A₀.map (permutationRepresentation K g).toLinearMap
      (∀ g : G, Module.finrank K (A g) = q ^ 2) ∧
      (∀ g h : G, A g ≠ A h → distance (A g) (A h) = r.readout () () q) ∧
      (∃ g h : G, A g ≠ A h) ∧
      (Invariant (G := G) (⊥ : Submodule K (P → K)) ∧
        ∀ g : G, distance (⊥ : Submodule K (P → K)) (A g) = 0) ∧
      (∀ W : Submodule K (P → K), Invariant (G := G) W →
        (∀ g : G, distance W (A g) ≤ q) → ∀ g : G, distance (A g) W = q ^ 2)

private theorem erased_law : ¬ arena.{u}.Law erased := by
  intro h
  let K := ULift.{u} (ZMod 2)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : CharP K 2 := inferInstanceAs (CharP (ULift.{u} (ZMod 2)) 2)
  have hprime : IsPrimePow (3 : ℕ) :=
    ⟨3, 1, Nat.prime_three.prime, Nat.one_pos, rfl⟩
  obtain ⟨P, G, _, _, _, _, A₀, hdim, hpair, ⟨g, h, hne⟩, _, _⟩ :=
    h K 3 hprime (by decide)
  let A := fun t : G => A₀.map (permutationRepresentation K t).toLinearMap
  have hz : distance (A g) (A h) = 0 := hpair g h hne
  have hle : Module.finrank K (A g) ≤ Module.finrank K ↥(A g ⊓ A h) :=
    Nat.sub_eq_zero_iff_le.mp hz
  have he := Submodule.eq_of_le_of_finrank_eq (inf_le_left : A g ⊓ A h ≤ A g)
    (le_antisymm (Submodule.finrank_mono inf_le_left) hle)
  have hsub : A g ≤ A h := (inf_eq_left.mp he)
  exact hne (Submodule.eq_of_le_of_finrank_eq hsub ((hdim g).trans (hdim h).symm))

def source_registration :
    Registration arena.{u} (type_of% @charTwo_one_sided_lower_bound.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@charTwo_one_sided_lower_bound, erased, erased_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨erased, fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_law⟩
    · intro e
      exact nomatch e
  dependence := fun _ => ⟨(), 1, 0, Nat.one_ne_zero⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@charTwo_one_sided_lower_bound.{u}) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.LinearAlgebra.PolishchukRyanCharTwo.unit
  realizationName := `Reg.D5.S3.LinearAlgebra.PolishchukRyanCharTwo.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ q => q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.PolishchukRyanCharTwo
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "body", "body", "arg", "fn", "arg", "body", "body", "body",
        "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.LinearAlgebra.PolishchukRyanCharTwo
