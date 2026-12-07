import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Factorization.Galois.IndependentSquareClassTower
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift

/-! # Source readouts for independent square classes -/

namespace Reg.D5.S3.Factorization.Galois.IndependentSquareClassTower

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Factorization.Galois.IndependentSquareClassTower
open LeanInformationAudit
open scoped BigOperators

universe u v w

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev towerSignature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

-- The observation is the source degree target. Square descent and every
-- hypothesis stay in the law.
private def towerArena : Arena where
  signature := towerSignature
  Law R :=
    ∀ {K : Type u} {L : Type v} {ι : Type w} [Field K] [CharZero K] [Field L] [Algebra K L]
      {a : ι → K} {root : ι → L} (s : Finset ι)
      (_hroot : ∀ i ∈ s, root i ^ 2 = algebraMap K L (a i))
      (_hind : ∀ t ⊆ s, t.Nonempty → ¬ IsSquare (∏ i ∈ t, a i)),
      Module.finrank K (IntermediateField.adjoin K (root '' (s : Set ι))) =
          R.readout () () s.card ∧
        (∀ q : K, IsSquare (algebraMap K (IntermediateField.adjoin K (root '' (s : Set ι))) q) →
          ∃ t ⊆ s, IsSquare (q * ∏ i ∈ t, a i))

private def zeroDegree : Realization towerSignature :=
  realize towerSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem zeroDegree_rejected : ¬ towerArena.{u, v, w}.Law zeroDegree := by
  intro h
  let K := ULift.{u} ℚ
  let L := ULift.{v} ℚ
  let _ : CharZero K :=
    ⟨fun _ _ heq => Nat.cast_injective (R := ℚ) (congrArg ULift.down heq)⟩
  let _ : Algebra K L :=
    (ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom).toAlgebra
  have hdegree := (h (K := K) (L := L) (ι := ULift.{w} Empty)
    (a := fun _ => 0) (root := fun _ => 0) ∅
    (by simp) (by
      intro t _ ht
      obtain ⟨i, _⟩ := ht
      exact nomatch i.down)).1
  change Module.finrank K (IntermediateField.adjoin K
    ((fun _ : ULift.{w} Empty => (0 : L)) '' ((∅ : Finset (ULift.{w} Empty)) : Set _))) =
      0 at hdegree
  rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty] at hdegree
  have hbot : Module.finrank K (⊥ : IntermediateField K L) = 1 := IntermediateField.finrank_bot
  exact Nat.one_ne_zero (hbot.symm.trans hdegree)

private def towerFamily : Registration towerArena.{u, v, w}
    (type_of% (@finrank_adjoin_roots.{u, v, w})) where
  actual := realize towerSignature (fun _ _ n => 2 ^ n) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@finrank_adjoin_roots.{u, v, w}, zeroDegree, zeroDegree_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroDegree, ?_, rfl, zeroDegree_rejected⟩
      intro j h
      change Unit at i j
      exact (h (Subsingleton.elim j i)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    exact (by decide : (2 : ℕ) ^ 0 ≠ 2 ^ 1)

def towerRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@finrank_adjoin_roots.{u, v, w}) (Realization towerSignature) Unit Unit := {
  unitName := Lean.Name.str
    `Reg.D5.S3.Factorization.Galois.IndependentSquareClassTower.finrank_adjoin_roots
    "__information_unit"
  realizationName := ``towerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨towerArena.{u, v, w}⟩
  objectArena := .source ⟨towerArena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := true
  realization := .source towerArena.{u, v, w} ⟨towerFamily.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize towerSignature (fun _ _ n => 2 ^ n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.Galois.IndependentSquareClassTower
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }] }

private abbrev primeSignature : Signature where
  Params := Unit
  State _ := Finset ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

private def primeArena : Arena where
  signature := primeSignature
  Law R := ∀ (s : Finset ℕ) (_hne : s.Nonempty) (_hp : ∀ p ∈ s, p.Prime),
    ¬ IsSquare (R.readout () () s)

private def unitProduct : Realization primeSignature :=
  realize primeSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem unitProduct_rejected : ¬ primeArena.Law unitProduct := by
  intro h
  have hcase := h {2} (Finset.singleton_nonempty _) (by simp [Nat.prime_two])
  exact hcase ⟨1, by simp [unitProduct, realize]⟩

private def primeFamily : Registration primeArena
    (type_of% (@prime_product_not_square)) where
  actual := realize primeSignature (fun _ _ s => ∏ p ∈ s, (p : ℚ)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@prime_product_not_square, unitProduct, unitProduct_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨unitProduct, ?_, rfl, unitProduct_rejected⟩
      intro j h
      change Unit at i j
      exact (h (Subsingleton.elim j i)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨(), ({2} : Finset ℕ), ({3} : Finset ℕ), ?_⟩
    change (∏ p ∈ ({2} : Finset ℕ), (p : ℚ)) ≠ ∏ p ∈ ({3} : Finset ℕ), (p : ℚ)
    norm_num

def primeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@prime_product_not_square) (Realization primeSignature) Unit Unit := {
  unitName := Lean.Name.str
    `Reg.D5.S3.Factorization.Galois.IndependentSquareClassTower.prime_product_not_square
    "__information_unit"
  realizationName := ``primeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨primeArena⟩
  objectArena := .source ⟨primeArena⟩
  catalog := Lean.Name.anonymous
  localNames := true
  realization := .source primeArena ⟨primeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize primeSignature (fun _ _ s => ∏ p ∈ s, (p : ℚ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.Galois.IndependentSquareClassTower
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }] }

end
end Reg.D5.S3.Factorization.Galois.IndependentSquareClassTower
