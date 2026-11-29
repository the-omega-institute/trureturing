/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldDistributionRefutation
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldDistributionRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldDistributionRefutation.claim; result=D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldDistributionRefutation.result; claim=D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldDistributionRefutation.claim
   digest: Two nonzero idempotents have zero probability in characteristic two, unlike two fixed points of a permutation of seven letters. -/

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.NormNum

import OmegaBuild.Commands

/-! The finite-field idempotent-count distribution consequence of Conjecture 2 of
Kaygorodov, Martín González and Viruel fails along powers of two. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuadraticForms.EvolutionAlgebras.FiniteFieldDistributionRefutation

private def NonzeroIdempotents {n : ℕ} {K : Type} [Field K]
    (A : Matrix (Fin n) (Fin n) K) :=
  {x : Fin n → K // x ≠ 0 ∧ A.mulVec (fun i => x i ^ 2) = x}

private noncomputable def uniformMass (α : Type) [Finite α] [Nonempty α]
    (event : α → Prop) : ℝ :=
  (Nat.card {a // event a} : ℝ) / (Nat.card α : ℝ)

private noncomputable def idempotentMass (n : ℕ) (K : Type) [Field K] [Finite K]
    (k : ℕ) : ℝ :=
  uniformMass (Matrix.GeneralLinearGroup (Fin n) K)
    (fun A => Nat.card (NonzeroIdempotents A.val) = k)

private noncomputable def permutationMass (n k : ℕ) : ℝ :=
  uniformMass (Equiv.Perm (Fin (2 ^ n - 1)))
    (fun σ => Nat.card {i // σ i = i} = k)

/-- At each fixed positive dimension, the idempotent-count law of a uniformly random
invertible structure matrix converges, as finite-field cardinality grows, to the
fixed-point-count law of a uniformly random permutation of `2 ^ n - 1` letters. -/
def claim : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ Q : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), 0 < r → Q ≤ Nat.card (GaloisField p r) →
      |idempotentMass n (GaloisField p r) k - permutationMass n k| < ε

private theorem card_nonzero_idempotents_ne_two {n : ℕ} {K : Type} [Field K] [CharP K 2]
    (A : Matrix (Fin n) (Fin n) K) : Nat.card (NonzeroIdempotents A) ≠ 2 := by
  intro h
  obtain ⟨x, y, hxy, hAll⟩ := Nat.card_eq_two_iff.mp h
  have hne : x.val ≠ y.val := fun he => hxy (Subtype.ext he)
  have hself : x.val + x.val = 0 := funext fun i => CharTwo.add_self_eq_zero (x.val i)
  have hnz : x.val + y.val ≠ 0 := by
    intro hs
    exact hne (add_left_cancel (hself.trans hs.symm))
  have hfix : A.mulVec (fun i => (x.val + y.val) i ^ 2) = x.val + y.val := by
    have hsq : (fun i => (x.val + y.val) i ^ 2) =
        (fun i => x.val i ^ 2) + (fun i => y.val i ^ 2) :=
      funext fun i => add_pow_char (x.val i) (y.val i) 2
    rw [hsq, Matrix.mulVec_add, x.property.2, y.property.2]
  let z : NonzeroIdempotents A := ⟨x.val + y.val, hnz, hfix⟩
  have hz : z ∈ ({x, y} : Set (NonzeroIdempotents A)) :=
    hAll.symm ▸ Set.mem_univ z
  rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz :
      z = x ∨ z = y) with hzx | hzy
  · have he : x.val + y.val = x.val + 0 :=
      (congrArg Subtype.val hzx).trans (add_zero _).symm
    exact y.property.1 (add_left_cancel he)
  · have he : x.val + y.val = 0 + y.val :=
      (congrArg Subtype.val hzy).trans (zero_add _).symm
    exact x.property.1 (add_right_cancel he)

private theorem permutation_mass_two_pos : 0 < permutationMass 3 2 := by
  let σ : Equiv.Perm (Fin 7) :=
    Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
  have hσ : Nat.card {i // σ i = i} = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  exact div_pos
    (Nat.cast_pos.mpr (Finite.card_pos_iff.mpr ⟨⟨σ, hσ⟩⟩))
    (Nat.cast_pos.mpr Finite.card_pos)

/-- In dimension three the mass at two vanishes at every power of two, while a
five-cycle with two fixed letters gives positive mass at two in `S₇`. -/
theorem result : ¬ claim := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let c := permutationMass 3 2
  have hc : 0 < c := permutation_mass_two_pos
  obtain ⟨Q, hQ⟩ := h 3 (by decide) 2 (c / 2) (half_pos hc)
  let r := Q + 1
  have hr : 0 < r := Nat.succ_pos Q
  have hsize : Q ≤ Nat.card (GaloisField 2 r) := by
    rw [GaloisField.card 2 (Nat.ne_of_gt hr)]
    exact (Nat.le_succ Q).trans (Nat.lt_two_pow_self r).le
  have hempty : IsEmpty
      {A : Matrix.GeneralLinearGroup (Fin 3) (GaloisField 2 r) //
        Nat.card (NonzeroIdempotents A.val) = 2} :=
    ⟨fun A => card_nonzero_idempotents_ne_two A.val.val A.property⟩
  have hzero : idempotentMass 3 (GaloisField 2 r) 2 = 0 := by
    simp [idempotentMass, uniformMass, Nat.card_eq_zero_of_isEmpty]
  have hclose := hQ 2 r hr hsize
  change |idempotentMass 3 (GaloisField 2 r) 2 - c| < c / 2 at hclose
  rw [hzero, zero_sub, abs_neg, abs_of_pos hc] at hclose
  exact (not_lt_of_ge (half_le_self hc.le)) hclose

end D5.S3.QuadraticForms.EvolutionAlgebras.FiniteFieldDistributionRefutation
