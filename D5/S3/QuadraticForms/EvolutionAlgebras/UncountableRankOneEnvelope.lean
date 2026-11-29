/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/UncountableRankOneEnvelope
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/UncountableRankOneEnvelope
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An uncountable rank-one-square algebra has no Hamel evolution envelope. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.CountableEvolutionEnvelope
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Set.Countable
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import OmegaBuild.Commands

/-! The countable union of the supports of the coordinate testers obstructs an
algebraic evolution envelope for this rank-one-square algebra. The algebra uses
the scalar-form construction of Martín Barquero, Martín González and Sánchez-Ortega,
Theorem 3.2 (doi:10.1007/s00009-025-02812-7). -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction.Annihilator
  (product_mem_square square)
open scoped BigOperators Cardinal

namespace D5.S3.QuadraticForms.EvolutionAlgebras.UncountableRankOneEnvelope

universe v w

private abbrev K := ZMod 2
private abbrev Sequences := ℕ → K
private abbrev FiniteSequences := ℕ →₀ K
/-- Binary sequences, finitely supported binary sequences, and a central scalar. -/
abbrev A := (Sequences × FiniteSequences) × K

noncomputable section

/-- Finite coordinate pairing of a finitely supported sequence with an arbitrary sequence. -/
private def pairing : FiniteSequences →ₗ[K] Sequences →ₗ[K] K :=
  Finsupp.linearCombination K (fun n => LinearMap.proj n)

private def central : K →ₗ[K] A :=
  LinearMap.inr K (Sequences × FiniteSequences) K

private def oneSidedPairing : A →ₗ[K] A →ₗ[K] K :=
  pairing.compl₁₂
    ((LinearMap.snd K Sequences FiniteSequences).comp
      (LinearMap.fst K (Sequences × FiniteSequences) K))
    ((LinearMap.fst K Sequences FiniteSequences).comp
      (LinearMap.fst K (Sequences × FiniteSequences) K))

/-- Each product is the sum of the pairing and its transpose, in the central line. -/
def multiplication : A →ₗ[K] A →ₗ[K] A :=
  (oneSidedPairing + oneSidedPairing.flip).compr₂ central

private theorem multiplication_apply (x y : A) :
    multiplication x y = central (pairing x.1.2 y.1.1 + pairing y.1.2 x.1.1) := rfl

private theorem multiplication_comm (x y : A) : multiplication x y = multiplication y x := by
  simp only [multiplication_apply]
  rw [add_comm]

private theorem central_annihilates (c : K) (x : A) : multiplication (central c) x = 0 := by
  simp [multiplication_apply, central]

private theorem triple_product_zero (x y z : A) : multiplication (multiplication x y) z = 0 := by
  rw [multiplication_apply x y, central_annihilates]

private theorem multiplication_assoc (x y z : A) :
    multiplication (multiplication x y) z = multiplication x (multiplication y z) := by
  rw [triple_product_zero, multiplication_comm x (multiplication y z), triple_product_zero]

private theorem cube_eq_bot :
    Submodule.span K {a : A | ∃ x y z, multiplication (multiplication x y) z = a} = ⊥ := by
  apply Submodule.span_eq_bot.mpr
  rintro _ ⟨x, y, z, rfl⟩
  exact triple_product_zero x y z

private def sequence (x : Sequences) : A := ((x, 0), 0)

private def tester (n : ℕ) : A := ((0, Finsupp.single n 1), 0)

private theorem tester_reads (x : Sequences) (n : ℕ) :
    multiplication (sequence x) (tester n) = central (x n) := by
  simp [multiplication_apply, sequence, tester, pairing, Finsupp.linearCombination_single]

private theorem central_injective : Function.Injective central :=
  fun _ _ h => congrArg Prod.snd h

private theorem square_eq_central_line : square multiplication = LinearMap.range central := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    exact ⟨_, (multiplication_apply x y).symm⟩
  · rintro _ ⟨c, rfl⟩
    have hw : central 1 ∈ square multiplication :=
      Submodule.subset_span ⟨sequence (fun _ => 1), tester 0, tester_reads (fun _ => 1) 0⟩
    simpa only [← map_smul, smul_eq_mul, mul_one] using (square multiplication).smul_mem c hw

private theorem square_rank : Module.rank K (square multiplication) = 1 := by
  rw [square_eq_central_line, ← (LinearEquiv.ofInjective central central_injective).rank_eq,
    Module.rank_self]

private theorem left_multiplication_rank_le_one (x : A) :
    Module.rank K (LinearMap.range (multiplication x)) ≤ 1 := by
  rw [← square_rank]
  apply Submodule.rank_mono
  rintro _ ⟨y, rfl⟩
  exact product_mem_square multiplication x y

private theorem sequences_uncountable : Uncountable Sequences := by
  apply not_countable_iff.mp
  intro h
  obtain ⟨g, hg⟩ := exists_surjective_nat Sequences
  obtain ⟨a, ha⟩ := Function.exists_fixed_point_of_surjective g hg (fun b : K => b + 1)
  exact one_ne_zero (add_left_cancel (show a + 1 = a + 0 by simpa only [add_zero] using ha))

private theorem source_rank_uncountable : Cardinal.aleph0 < Module.rank K A := by
  let b := Module.Free.chooseBasis K A
  by_contra! h
  have : Countable (Module.Free.ChooseBasisIndex K A) :=
    Cardinal.mk_le_aleph0_iff.mp (b.mk_eq_rank''.trans_le h)
  have hsequence : Function.Injective sequence :=
    fun _ _ hxy => congrArg (fun a : A => a.1.1) hxy
  exact (not_countable_iff.mpr sequences_uncountable)
    (b.repr.injective.comp hsequence).countable

section NaturalBasis

variable {E : Type v} [AddCommGroup E] [Module K E] {ι : Type w}
variable (b : Module.Basis ι K E) (ν : E →ₗ[K] E →ₗ[K] E)
variable (offDiagonal : ∀ i j, i ≠ j → ν (b i) (b j) = 0)

include offDiagonal in
/-- Multiplication by z only reads coordinates in the support of z. -/
private theorem multiply_eq_of_agree_on_support {x y z : E}
    (h : ∀ i ∈ (b.repr z).support, b.repr x i = b.repr y i) :
    ν x z = ν y z := by
  classical
  have diagonalTerm (q : E) (i : ι) :
      (∑ j ∈ (b.repr q).support, b.repr z i • b.repr q j • ν (b j) (b i)) =
        b.repr z i • b.repr q i • ν (b i) (b i) := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      simp [offDiagonal j i hji]
    · intro hi
      simp [Finsupp.notMem_support_iff.mp hi]
  change ν.flip z x = ν.flip z y
  rw [← LinearMap.sum_repr_mul_repr_mul b b (B := ν.flip) z x,
    ← LinearMap.sum_repr_mul_repr_mul b b (B := ν.flip) z y]
  simp only [Finsupp.sum, LinearMap.flip_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change (∑ j ∈ (b.repr x).support, b.repr z i • b.repr x j • ν (b j) (b i)) =
    (∑ j ∈ (b.repr y).support, b.repr z i • b.repr y j • ν (b j) (b i))
  rw [diagonalTerm x i, diagonalTerm y i, h i hi]

/-- The union of the finite supports of the images of the coordinate testers. -/
private def testerSupport (f : A →ₗ[K] E) : Set ι :=
  ⋃ n : ℕ, (↑(b.repr (f (tester n))).support : Set ι)

private theorem testerSupport_countable (f : A →ₗ[K] E) : (testerSupport b f).Countable :=
  Set.countable_iUnion (fun n => (b.repr (f (tester n))).support.finite_toSet.countable)

private def restrictedCoordinates (f : A →ₗ[K] E) (x : Sequences) : testerSupport b f →₀ K := by
  classical
  exact Finsupp.subtypeDomain (testerSupport b f) (b.repr (f (sequence x)))

include offDiagonal in
private theorem restrictedCoordinates_injective (f : A →ₗ[K] E)
    (hf : Function.Injective f) (hmul : ∀ x y, f (multiplication x y) = ν (f x) (f y)) :
    Function.Injective (restrictedCoordinates b f) := by
  intro x y h
  funext n
  apply central_injective
  apply hf
  rw [← tester_reads x n, ← tester_reads y n, hmul, hmul]
  apply multiply_eq_of_agree_on_support b ν offDiagonal
  intro i hi
  have hmem : i ∈ testerSupport b f := Set.mem_iUnion.mpr ⟨n, hi⟩
  exact congrArg (fun c : testerSupport b f →₀ K => c ⟨i, hmem⟩) h

include offDiagonal in
private theorem no_embedding_into_natural_basis :
    ¬ ∃ f : A →ₗ[K] E, Function.Injective f ∧
      ∀ x y, f (multiplication x y) = ν (f x) (f y) := by
  rintro ⟨f, hf, hmul⟩
  have : Countable (testerSupport b f) := testerSupport_countable b f
  exact (not_countable_iff.mpr sequences_uncountable)
    (restrictedCoordinates_injective b ν offDiagonal f hf hmul).countable

end NaturalBasis

/-- This commutative associative algebra has uncountable Hamel rank, one-dimensional
square, zero cube, and no multiplicative linear embedding into a Hamel natural-basis
target. The target carrier and basis index have independent universes. -/
theorem registered_obstruction :
    (∀ x y, multiplication x y = multiplication y x) ∧
    (∀ x y z, multiplication (multiplication x y) z = multiplication x (multiplication y z)) ∧
    Cardinal.aleph0 < Module.rank K A ∧
    Module.rank K (square multiplication) = 1 ∧
    Submodule.span K {a : A | ∃ x y z, multiplication (multiplication x y) z = a} = ⊥ ∧
    (∀ x, Module.rank K (LinearMap.range (multiplication x)) ≤ 1) ∧
    ∀ (E : Type v) [AddCommGroup E] [Module K E] (ν : E →ₗ[K] E →ₗ[K] E),
      (∃ (ι : Type w) (b : Module.Basis ι K E), ∀ i j, i ≠ j → ν (b i) (b j) = 0) →
      ¬ ∃ f : A →ₗ[K] E, Function.Injective f ∧
        ∀ x y, f (multiplication x y) = ν (f x) (f y) := by
  refine ⟨multiplication_comm, multiplication_assoc, source_rank_uncountable, square_rank,
    cube_eq_bot, left_multiplication_rank_le_one, ?_⟩
  intro E _ _ ν hBasis
  obtain ⟨ι, b, hoff⟩ := hBasis
  exact no_embedding_into_natural_basis b ν hoff

end

end D5.S3.QuadraticForms.EvolutionAlgebras.UncountableRankOneEnvelope
