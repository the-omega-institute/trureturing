/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.claim; result=D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.result; claim=D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation.claim
   digest: Maximal-ideal reductions do not determine perfect rank-two evolution algebras. -/

/-
admission_basis: escape-witness
proof_shape: content (result)
escape_witness: cycles_not_equivalent. The two-cycle with parameter 1 has a nonzero
idempotent. A nonzero idempotent for the parameter 1 + ε would force
1 = (1 + ε)x³ for a unit x in the dual numbers, which is impossible.
Direct frozen dependencies: none.
-/

import OmegaBuild.Commands
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.DualNumber

/-!
# Maximal-ideal reductions of perfect free rank-two evolution algebras

The reconstruction clause of Question 4 in Kaygorodov, Martín González and Viruel,
"Evolution algebras: a survey of results and a list of open problems".
https://arxiv.org/html/2610.22248v1#Thmquestion4

Cabrera Casado, Martín Barquero and Martín González classify the two-cycle family
over domains in §4.2 and Theorem 1(2) of https://arxiv.org/abs/2204.08410v1.
Their cube criterion already yields a counterexample over ℤ localized at 3,
using parameters 1 and 4. Here the coefficient ring is finite and local with
a nonzero square-zero element.
-/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.MaximalIdealReductionRefutation

open Module

private abbrev V (S : Type*) := Fin 2 → S

private abbrev Product (S : Type*) [CommRing S] :=
  V S →ₗ[S] V S →ₗ[S] V S

/-- A perfect evolution product on the free rank-two module, with its natural basis. -/
structure PerfectEvolution (S : Type*) [CommRing S] where
  mul : (Fin 2 → S) →ₗ[S] (Fin 2 → S) →ₗ[S] (Fin 2 → S)
  basis : Basis (Fin 2) S (Fin 2 → S)
  natural : ∀ i j, i ≠ j → mul (basis i) (basis j) = 0
  perfect : Submodule.span S (Set.range fun xy : (Fin 2 → S) × (Fin 2 → S) => mul xy.1 xy.2) = ⊤

/-- Isomorphism of the bilinear products by a linear equivalence of their common carrier. -/
def MultiplicativelyEquivalent (S : Type*) [CommRing S]
    {M : Type*} [AddCommGroup M] [Module S M] (μ ν : M →ₗ[S] M →ₗ[S] M) : Prop :=
  ∃ F : M ≃ₗ[S] M, ∀ x y, F (μ x y) = ν (F x) (F y)

section Quotients

variable {S : Type*} [CommRing S]

private abbrev standardBasis (S : Type*) [CommRing S] : Basis (Fin 2) S (V S) :=
  Pi.basisFun S (Fin 2)

private def fromTable (table : Fin 2 → Fin 2 → V S) : Product S :=
  (standardBasis S).constr S fun i => (standardBasis S).constr S (table i)

@[simp] private theorem fromTable_basis (table : Fin 2 → Fin 2 → V S) (i j : Fin 2) :
    fromTable table (standardBasis S i) (standardBasis S j) = table i j := by
  unfold fromTable
  rw [Basis.constr_basis, Basis.constr_basis]

private theorem fromTable_apply (table : Fin 2 → Fin 2 → V S) (x y : V S) :
    fromTable table x y = ∑ i, x i • ∑ j, y j • table i j := by
  simp [fromTable]

private theorem fromTable_eta (μ : Product S) :
    fromTable (fun i j => μ (standardBasis S i) (standardBasis S j)) = μ := by
  apply (standardBasis S).ext
  intro i
  apply (standardBasis S).ext
  intro j
  exact fromTable_basis _ i j

private abbrev coordinateIdeal (I : Ideal S) : Ideal (V S) :=
  Ideal.pi fun _ : Fin 2 => I

/-- The coordinatewise ideal submodule of the free module is exactly IV. -/
private theorem smul_top_eq_coordinateIdeal (I : Ideal S) :
    I • (⊤ : Submodule S (V S)) = (coordinateIdeal I).restrictScalars S := by
  apply le_antisymm
  · refine Submodule.smul_le.mpr fun r hr x _ => (Ideal.mem_pi _ _).mpr fun i => ?_
    exact I.mul_mem_right (x i) hr
  · intro x hx
    have hx' : ∀ i, x i ∈ I := (Ideal.mem_pi _ x).mp hx
    rw [← (standardBasis S).sum_repr x]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (by simpa using hx' i) Submodule.mem_top

/-- The actual module quotient V/IV. -/
abbrev QuotientModule (I : Ideal S) :=
  (Fin 2 → S) ⧸ (I • (⊤ : Submodule S (Fin 2 → S)))

private def reduce (I : Ideal S) (x : V S) : V (S ⧸ I) :=
  fun i => Ideal.Quotient.mk I (x i)

/-- Coefficient reduction identifies V/IV with (S/I)². -/
private def quotientModel (I : Ideal S) : QuotientModule I ≃ₗ[S ⧸ I] V (S ⧸ I) where
  toAddEquiv :=
    (Submodule.quotEquivOfEq _ _ (smul_top_eq_coordinateIdeal I)).toAddEquiv.trans
      (Ideal.piQuotEquiv (Fin 2) I).toAddEquiv
  map_smul' := by
    rintro ⟨a⟩ ⟨x⟩
    change reduce I (a • x) = Ideal.Quotient.mk I a • reduce I x
    funext i
    exact map_mul (Ideal.Quotient.mk I) a (x i)

@[simp] private theorem quotientModel_mk (I : Ideal S) (x : V S) :
    quotientModel I (Submodule.Quotient.mk x) = reduce I x :=
  rfl

/-- Extend the reduced multiplication table bilinearly over S/I. -/
private def residueProduct (I : Ideal S) (μ : Product S) : Product (S ⧸ I) :=
  fromTable fun i j => reduce I (μ (standardBasis S i) (standardBasis S j))

private theorem reduce_mul (I : Ideal S) (μ : Product S) (x y : V S) :
    reduce I (μ x y) = residueProduct I μ (reduce I x) (reduce I y) := by
  ext k
  conv_lhs => rw [← fromTable_eta μ, fromTable_apply]
  rw [residueProduct, fromTable_apply]
  simp [reduce, Finset.sum_apply, smul_eq_mul]

/-- Multiplication on the actual quotient module, expressed via the linear equivalence
to the coordinate model. -/
def quotientProduct (I : Ideal S)
    (μ : (Fin 2 → S) →ₗ[S] (Fin 2 → S) →ₗ[S] (Fin 2 → S)) :
    QuotientModule I →ₗ[S ⧸ I] QuotientModule I →ₗ[S ⧸ I] QuotientModule I :=
  let q := quotientModel I
  (q.symm.arrowCongr q.symm).toLinearMap.comp ((residueProduct I μ).comp q.toLinearMap)

@[simp] private theorem quotientModel_mul (I : Ideal S) (μ : Product S) (x y : QuotientModule I) :
    quotientModel I (quotientProduct I μ x y) =
      residueProduct I μ (quotientModel I x) (quotientModel I y) := by
  simp [quotientProduct]

/-- The quotient product is induced by the original product on representatives. -/
private theorem quotientProduct_mk (I : Ideal S) (μ : Product S) (x y : V S) :
    quotientProduct I μ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (μ x y) := by
  apply (quotientModel I).injective
  simpa only [quotientModel_mul, quotientModel_mk] using (reduce_mul I μ x y).symm

end Quotients

/-- The perfect free rank-two restriction of the reconstruction clause in Question 4. -/
def claim : Prop :=
  ∀ (S : Type) [CommRing S], ∀ A B : PerfectEvolution S,
    (∀ I : Ideal S, I.IsMaximal →
      MultiplicativelyEquivalent (S ⧸ I) (quotientProduct I A.mul) (quotientProduct I B.mul)) →
    MultiplicativelyEquivalent S A.mul B.mul

section TwoCycle

variable {S : Type*} [CommRing S]

private def cycleProduct (t : S) : Product S :=
  fromTable ![![standardBasis S 1, 0], ![0, t • standardBasis S 0]]

@[simp] private theorem cycleProduct_ee (t : S) :
    cycleProduct t (standardBasis S 0) (standardBasis S 0) = standardBasis S 1 := by
  rw [cycleProduct, fromTable_basis]
  rfl

@[simp] private theorem cycleProduct_ff (t : S) :
    cycleProduct t (standardBasis S 1) (standardBasis S 1) = t • standardBasis S 0 := by
  rw [cycleProduct, fromTable_basis]
  rfl

@[simp] private theorem cycleProduct_zero (t : S) (x y : V S) :
    cycleProduct t x y 0 = t * (x 1 * y 1) := by
  simp [cycleProduct, fromTable_apply, Fin.sum_univ_two, mul_left_comm, mul_comm]

@[simp] private theorem cycleProduct_one (t : S) (x y : V S) :
    cycleProduct t x y 1 = x 0 * y 0 := by
  simp [cycleProduct, fromTable_apply, Fin.sum_univ_two]

private def twoCycle (t : S) (ht : IsUnit t) : PerfectEvolution S where
  mul := cycleProduct t
  basis := standardBasis S
  natural i j hij := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | rw [cycleProduct, fromTable_basis]; rfl
  perfect := by
    apply le_antisymm le_top
    rw [← (standardBasis S).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · obtain ⟨u, rfl⟩ := ht
      apply Submodule.subset_span
      refine ⟨((↑u⁻¹ : S) • standardBasis S 1, standardBasis S 1), ?_⟩
      change cycleProduct (u : S) ((↑u⁻¹ : S) • standardBasis S 1)
        (standardBasis S 1) = standardBasis S 0
      rw [LinearMap.map_smul₂, cycleProduct_ff, smul_smul, Units.inv_mul, one_smul]
    · apply Submodule.subset_span
      exact ⟨(standardBasis S 0, standardBasis S 0), cycleProduct_ee t⟩

private theorem reduce_basis (I : Ideal S) (i : Fin 2) :
    reduce I (standardBasis S i) = standardBasis (S ⧸ I) i := by
  ext j
  by_cases h : j = i <;> simp [reduce, h]

private theorem residueProduct_cycle (I : Ideal S) (t : S) :
    residueProduct I (cycleProduct t) = cycleProduct (Ideal.Quotient.mk I t) := by
  apply (standardBasis (S ⧸ I)).ext
  intro i
  apply (standardBasis (S ⧸ I)).ext
  intro j
  have hzero : reduce I (0 : V S) = 0 :=
    funext fun _ => map_zero (Ideal.Quotient.mk I)
  have hsmul : reduce I (t • standardBasis S 0) =
      (Ideal.Quotient.mk I t) • standardBasis (S ⧸ I) 0 := by
    rw [← reduce_basis I 0]
    funext k
    simp [reduce, Pi.smul_apply, smul_eq_mul]
  simp only [residueProduct, cycleProduct, fromTable_basis]
  fin_cases i <;> fin_cases j
  · exact reduce_basis I 1
  · exact hzero
  · exact hzero
  · exact hsmul

end TwoCycle

private abbrev R := DualNumber (ZMod 3)

private def parameter : R := 1 + DualNumber.eps

private theorem epsilon_ne_zero : (DualNumber.eps : R) ≠ 0 := by
  intro h
  have hs := congrArg TrivSqZeroExt.snd h
  exact one_ne_zero hs

private theorem ring_finite : Finite R :=
  Finite.of_injective (fun x : R => (x.fst, x.snd))
    (fun _ _ h => TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

private theorem unit_iff (x : R) : IsUnit x ↔ x.fst ≠ 0 :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.trans isUnit_iff_ne_zero

private theorem parameter_unit : IsUnit parameter :=
  (unit_iff _).2 (by simp [parameter])

private theorem parameter_reduces_to_one (I : Ideal R) (hI : I.IsMaximal) :
    Ideal.Quotient.mk I parameter = 1 := by
  have he : DualNumber.eps ∈ I :=
    hI.isPrime.mem_of_pow_mem 2 (DualNumber.eps_pow_two (R := ZMod 3) ▸ I.zero_mem)
  simp [parameter, Ideal.Quotient.eq_zero_iff_mem.mpr he]

private theorem snd_cube (x : R) : (x ^ 3).snd = 0 := by
  rw [TrivSqZeroExt.snd_pow, ← Nat.cast_smul_eq_nsmul (R := ZMod 3),
    ZMod.natCast_self 3, zero_smul]

/-- The unit-parameter algebra with t = 1 has a nonzero idempotent.
The algebra with t = 1 + ε has only the zero idempotent. -/
private theorem cycles_not_equivalent :
    ¬ MultiplicativelyEquivalent R (cycleProduct parameter) (cycleProduct 1) := by
  rintro ⟨F, hF⟩
  let w : V R := fun _ => 1
  have hw : cycleProduct 1 w w = w := by
    funext i
    fin_cases i <;> simp [w]
  have hw_ne : w ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  let v := F.symm w
  have hv : cycleProduct parameter v v = v := by
    apply F.injective
    simpa [v, hw] using hF v v
  have hx : v 0 = parameter * (v 1 * v 1) := by
    simpa using (congrFun hv 0).symm
  have hy : v 1 = v 0 * v 0 := by
    simpa using (congrFun hv 1).symm
  have hfst : (v 0).fst ≠ 0 := by
    intro h
    have hsq : v 0 * v 0 = 0 := by
      apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_mul, h]
    have hy0 : v 1 = 0 := hy.trans hsq
    have hx0 : v 0 = 0 := by simpa [hy0] using hx
    have hv0 : v = 0 := by
      funext i
      fin_cases i
      · exact hx0
      · exact hy0
    exact hw_ne (by simpa [v] using congrArg F hv0)
  have hfourth : v 0 = parameter * (v 0) ^ 4 := by
    calc
      v 0 = parameter * (v 1 * v 1) := hx
      _ = parameter * (v 0) ^ 4 := by rw [hy]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hcube : 1 = parameter * (v 0) ^ 3 :=
    ((unit_iff _).2 hfst).mul_right_cancel (by
      simpa only [one_mul, mul_assoc, ← pow_succ] using hfourth)
  have hc : (v 0).fst ^ 3 = 0 := by
    have hs := congrArg TrivSqZeroExt.snd hcube
    rw [TrivSqZeroExt.snd_mul, snd_cube] at hs
    simpa [parameter] using hs.symm
  exact (pow_ne_zero 3 hfst) hc

private theorem cycles_equivalent_at_every_maximal (I : Ideal R) (hI : I.IsMaximal) :
    MultiplicativelyEquivalent (R ⧸ I)
      (quotientProduct I (cycleProduct parameter)) (quotientProduct I (cycleProduct 1)) := by
  refine ⟨LinearEquiv.refl _ _, ?_⟩
  rintro ⟨x⟩ ⟨y⟩
  change quotientProduct I (cycleProduct parameter) (Submodule.Quotient.mk x)
      (Submodule.Quotient.mk y) =
    quotientProduct I (cycleProduct 1) (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
  rw [quotientProduct_mk, quotientProduct_mk]
  apply (quotientModel I).injective
  rw [quotientModel_mk, quotientModel_mk, reduce_mul, reduce_mul, residueProduct_cycle,
    residueProduct_cycle, parameter_reduces_to_one I hI, map_one]

private theorem finiteLocalCounterexample :
    Finite R ∧ IsLocalRing R ∧ (∃ a : R, a ≠ 0 ∧ a ^ 2 = 0) ∧
      ∃ A B : PerfectEvolution R,
        (∀ I : Ideal R, I.IsMaximal →
          MultiplicativelyEquivalent (R ⧸ I) (quotientProduct I A.mul) (quotientProduct I B.mul)) ∧
        ¬ MultiplicativelyEquivalent R A.mul B.mul :=
  ⟨ring_finite, inferInstance, ⟨DualNumber.eps, epsilon_ne_zero, DualNumber.eps_pow_two⟩,
    twoCycle parameter parameter_unit, twoCycle 1 isUnit_one,
    cycles_equivalent_at_every_maximal, cycles_not_equivalent⟩

theorem result : ¬ claim := by
  intro h
  obtain ⟨_, _, _, A, B, hquot, hnot⟩ := finiteLocalCounterexample
  exact hnot (h R A B hquot)

end D5.S3.QuadraticForms.EvolutionAlgebras.MaximalIdealReductionRefutation
