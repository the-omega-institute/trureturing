/- GID: D5/S3/Algebra/FiniteRings/Telveenus/RamifiedTwo
   generality: I
   mirror-B: D5/B/S3/Algebra/FiniteRings/Telveenus/RamifiedTwo
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Algebra.Field.ZMod, mathlib/module/Mathlib.Algebra.Group.Units.Equiv, mathlib/module/Mathlib.Algebra.QuadraticAlgebra.Basic, mathlib/module/Mathlib.RingTheory.Ideal.Quotient.Nilpotent, mathlib/module/Mathlib.RingTheory.Ideal.Quotient.Operations, mathlib/module/Mathlib.RingTheory.LocalRing.ResidueField.Basic, mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: The ramified reduction at two gives cubic permutation coefficient counts and rules out completeness over Telveenus's ring modulo positive powers of two. -/

import D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Ring

/-! The ramified quadratic algebra and cubic counts at two. -/

namespace D5.S3.Algebra.FiniteRings.Telveenus.RamifiedTwo

abbrev RamifiedQuad (e : ℕ) := QuadraticAlgebra (ZMod (2 ^ e)) (-3) 0

private def coefficientReduction (e : ℕ) (he : 0 < e) : ZMod (2 ^ e) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 (Nat.ne_of_gt he)) (ZMod 2)

private theorem coefficientReduction_two (e : ℕ) (he : 0 < e) :
    coefficientReduction e he 2 = 0 := by
  change coefficientReduction e he (↑(2 : ℕ)) = 0
  rw [map_natCast, ZMod.natCast_self]

private theorem coefficientReduction_neg_three (e : ℕ) (he : 0 < e) :
    coefficientReduction e he (-3) = 1 := by
  change coefficientReduction e he (-(↑(3 : ℕ))) = 1
  simpa only [map_neg, map_natCast] using
    (show (-(↑(3 : ℕ)) : ZMod 2) = 1 from by decide)

/-- Reduce the sum of the coordinates modulo two, sending the quadratic generator to one. -/
def ramifiedQuadReduction (e : ℕ) (he : 0 < e) : RamifiedQuad e →+* ZMod 2 where
  toFun z := coefficientReduction e he (z.re + z.im)
  map_zero' := by
    change coefficientReduction e he (0 + 0) = 0
    rw [add_zero, map_zero]
  map_one' := by
    change coefficientReduction e he (1 + 0) = 1
    rw [add_zero, map_one]
  map_add' z w := by
    change coefficientReduction e he ((z + w).re + (z + w).im) =
      coefficientReduction e he (z.re + z.im) + coefficientReduction e he (w.re + w.im)
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
    ac_rfl
  map_mul' z w := by
    change coefficientReduction e he ((z * w).re + (z * w).im) =
      coefficientReduction e he (z.re + z.im) * coefficientReduction e he (w.re + w.im)
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul,
      coefficientReduction_neg_three, map_zero, one_mul, zero_mul, add_zero]
    ring

theorem ramifiedQuadReduction_apply (e : ℕ) (he : 0 < e) (z : RamifiedQuad e) :
    ramifiedQuadReduction e he z =
      ZMod.castHom (dvd_pow_self 2 (Nat.ne_of_gt he)) (ZMod 2) (z.re + z.im) :=
  rfl

theorem ramifiedQuadReduction_surjective (e : ℕ) (he : 0 < e) :
    Function.Surjective (ramifiedQuadReduction e he) := by
  intro x
  obtain ⟨a, ha⟩ := ZMod.castHom_surjective (dvd_pow_self 2 (Nat.ne_of_gt he)) x
  refine ⟨⟨a, 0⟩, ?_⟩
  simpa only [ramifiedQuadReduction_apply, add_zero] using ha

private theorem coefficientReduction_eq_zero_iff (e : ℕ) (he : 0 < e)
    (a : ZMod (2 ^ e)) : coefficientReduction e he a = 0 ↔ 2 ∣ a.val := by
  let : NeZero (2 ^ e) := ⟨pow_ne_zero _ Nat.prime_two.ne_zero⟩
  rw [coefficientReduction, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

theorem ramifiedQuadReduction_ker (e : ℕ) (he : 0 < e) :
    RingHom.ker (ramifiedQuadReduction e he) =
      Ideal.span ({2, QuadraticAlgebra.omega + 1} : Set (RamifiedQuad e)) := by
  let J := Ideal.span ({2, QuadraticAlgebra.omega + 1} : Set (RamifiedQuad e))
  change RingHom.ker (ramifiedQuadReduction e he) = J
  apply le_antisymm
  · intro z hz
    rw [RingHom.mem_ker] at hz
    change coefficientReduction e he (z.re + z.im) = 0 at hz
    have hsub : coefficientReduction e he (z.re - z.im) = 0 := by
      simpa only [map_add, map_sub, map_neg, sub_eq_add_neg, ZMod.neg_eq_self_mod_two] using hz
    obtain ⟨c, hc⟩ := (coefficientReduction_eq_zero_iff e he (z.re - z.im)).mp hsub
    let : NeZero (2 ^ e) := ⟨pow_ne_zero _ Nat.prime_two.ne_zero⟩
    have hmultiple : z.re - z.im = 2 * (c : ZMod (2 ^ e)) := by
      calc
        z.re - z.im = ((z.re - z.im).val : ZMod (2 ^ e)) :=
          (ZMod.natCast_zmod_val (z.re - z.im)).symm
        _ = ((2 * c : ℕ) : ZMod (2 ^ e)) := by rw [hc]
        _ = 2 * (c : ZMod (2 ^ e)) := Nat.cast_mul 2 c
    have hdecomp : z = QuadraticAlgebra.C (2 * (c : ZMod (2 ^ e))) +
        (QuadraticAlgebra.omega + 1) * (⟨z.im, 0⟩ : RamifiedQuad e) := by
      rw [add_mul, one_mul, QuadraticAlgebra.omega_mul_mk]
      apply QuadraticAlgebra.ext
      · change z.re = 2 * (c : ZMod (2 ^ e)) + ((-3) * 0 + z.im)
        rw [mul_zero, zero_add, ← hmultiple, sub_add_cancel]
      · change z.im = 0 + ((z.im + 0 * 0) + 0)
        simp only [mul_zero, add_zero, zero_add]
    have htwo : (2 : RamifiedQuad e) ∈ J :=
      Ideal.subset_span (Set.mem_insert _ _)
    have homega : (QuadraticAlgebra.omega + 1 : RamifiedQuad e) ∈ J :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hconstant : (QuadraticAlgebra.C (2 * (c : ZMod (2 ^ e))) : RamifiedQuad e) ∈ J := by
      rw [mul_comm (2 : ZMod (2 ^ e)), QuadraticAlgebra.C_mul, QuadraticAlgebra.C_ofNat]
      exact J.mul_mem_left _ htwo
    rw [hdecomp]
    exact J.add_mem hconstant (Ideal.mul_mem_right _ J homega)
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    change z ∈ RingHom.ker (ramifiedQuadReduction e he)
    refine RingHom.mem_ker.mpr ?_
    rcases hz with rfl | rfl
    · change ramifiedQuadReduction e he (↑(2 : ℕ)) = 0
      rw [map_natCast, ZMod.natCast_self]
    · change coefficientReduction e he ((0 + 1) + (1 + 0)) = 0
      simpa only [zero_add, add_zero, one_add_one_eq_two] using coefficientReduction_two e he

end D5.S3.Algebra.FiniteRings.Telveenus.RamifiedTwo

namespace D5.S3.Algebra.FiniteRings.Telveenus.RamifiedTwo.ResidueCriterion

open D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic (f derivative)
open D5.S3.Algebra.FiniteRings.Telveenus.ResidueTriples (Coefficients eval qualifyingTriples permTriples)
open D5.S3.Algebra.FiniteRings.Telveenus.Fibers (card_triple_lifts card_zero_first_triple_lifts)
open scoped BigOperators

private theorem f2_mem_permTriples_iff (t : Coefficients 2) :
    t ∈ permTriples 2 ↔ t.1 = 0 ∧ t.2.1 = 0 ∧ t.2.2 = 1 := by
  rcases t with ⟨A, B, C⟩
  rw [ResidueTriples.f2_permTriples_eq_singleton]
  simp only [Finset.mem_singleton, Prod.mk.injEq]

section Reduction

variable {R : Type*} [CommRing R] (π : R →+* ZMod 2)

def coefficientTriple (A B C : R) : Coefficients 2 := (π A, π B, π C)

private theorem isUnit_iff_reduction_ne_zero (hπ : Function.Surjective π)
    (hnil : IsNilpotent (RingHom.ker π)) (x : R) : IsUnit x ↔ π x ≠ 0 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E := π.quotientKerEquivOfSurjective hπ
  calc
    IsUnit x ↔ IsUnit (Ideal.Quotient.mk (RingHom.ker π) x) :=
      hnil.isUnit_quotient_mk_iff.symm
    _ ↔ IsUnit (E (Ideal.Quotient.mk (RingHom.ker π) x)) :=
      (isUnit_map_iff E _).symm
    _ ↔ π x ≠ 0 := by
      rw [RingHom.quotientKerEquivOfSurjective_apply_mk, isUnit_iff_ne_zero]

private theorem derivative_isUnit_iff_residue_derivative (hπ : Function.Surjective π)
    (hnil : IsNilpotent (RingHom.ker π)) (A B C : R) :
    (∀ x, IsUnit (derivative A B C x)) ↔
      ∀ y, ResidueTriples.derivative (coefficientTriple π A B C) y ≠ 0 := by
  have hderivative (x : R) : π (derivative A B C x) =
      ResidueTriples.derivative (coefficientTriple π A B C) (π x) := by
    change π (derivative A B C x) = 3 * π A * (π x) ^ 2 + 2 * π B * π x + π C
    simp only [derivative, map_add, map_mul, map_pow, map_ofNat π 3, map_ofNat π 2]
  constructor
  · intro hunit y
    obtain ⟨x, rfl⟩ := hπ y
    rw [← hderivative]
    exact (isUnit_iff_reduction_ne_zero π hπ hnil _).mp (hunit x)
  · intro hnonzero x
    apply (isUnit_iff_reduction_ne_zero π hπ hnil _).mpr
    rw [hderivative]
    exact hnonzero (π x)

variable [Finite R]

/-- The nilpotent kernel identifies the local residue field with `ZMod 2`. -/
theorem bijective_iff_mem_permTriples (hπ : Function.Surjective π)
    (hker : RingHom.ker π ≠ 0) (hnil : IsNilpotent (RingHom.ker π)) (A B C : R) :
    Function.Bijective (f A B C) ↔ coefficientTriple π A B C ∈ permTriples 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : IsLocalHom π :=
    ⟨fun z hz => (isUnit_iff_reduction_ne_zero π hπ hnil z).mpr (isUnit_iff_ne_zero.mp hz)⟩
  letI : IsLocalRing R := π.domain_isLocalRing
  have hm : IsLocalRing.maximalIdeal R = RingHom.ker π :=
    (IsLocalRing.ker_eq_maximalIdeal π hπ).symm
  let E : IsLocalRing.ResidueField R ≃+* ZMod 2 :=
    (Ideal.quotEquivOfEq hm).trans (π.quotientKerEquivOfSurjective hπ)
  let ρ := IsLocalRing.residue R
  have hreduce (z : R) : E (ρ z) = π z := by
    change ((Ideal.quotEquivOfEq hm).trans (π.quotientKerEquivOfSurjective hπ))
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) z) = π z
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  have heval (x : IsLocalRing.ResidueField R) :
      E (f (ρ A) (ρ B) (ρ C) x) = eval (coefficientTriple π A B C) (E x) := by
    simp only [f, eval, coefficientTriple, map_add, map_mul, map_pow, hreduce]
  have hinj : Function.Injective (f (ρ A) (ρ B) (ρ C)) ↔
      Function.Injective (eval (coefficientTriple π A B C)) := by
    constructor
    · intro h x y hxy
      obtain ⟨u, rfl⟩ := E.surjective x
      obtain ⟨v, rfl⟩ := E.surjective y
      rw [← heval u, ← heval v] at hxy
      exact congrArg (fun z => E z) (h (E.injective hxy))
    · intro h x y hxy
      apply E.injective
      apply h
      rw [← heval x, ← heval y, hxy]
  simp only [permTriples, qualifyingTriples, Finset.mem_filter, Finset.mem_univ, true_and]
  change Function.Bijective (f A B C) ↔
    Function.Injective (eval (coefficientTriple π A B C)) ∧
      (∀ y, ResidueTriples.derivative (coefficientTriple π A B C) y ≠ 0)
  rw [← hinj, ← derivative_isUnit_iff_residue_derivative π hπ hnil A B C]
  constructor
  · intro h
    have hm_nonzero : IsLocalRing.maximalIdeal R ≠ 0 := by simpa only [hm] using hker
    have hm_nilpotent : IsNilpotent (IsLocalRing.maximalIdeal R) := by
      simpa only [hm] using hnil
    obtain ⟨hres, hunit⟩ := LocalCubic.residue_bijective_and_derivative_isUnit
      A B C hm_nonzero hm_nilpotent h.1
    exact ⟨hres.1, hunit⟩
  · rintro ⟨hres, hunit⟩
    exact LocalCubic.bijective_of_residue_injective_of_derivative_isUnit
      A B C hres hunit

theorem eval_bijective_iff (hπ : Function.Surjective π)
    (hker : RingHom.ker π ≠ 0) (hnil : IsNilpotent (RingHom.ker π)) (A B C D : R) :
    Function.Bijective (fun x => f A B C x + D) ↔ π A = 0 ∧ π B = 0 ∧ π C = 1 :=
  ((Equiv.addRight D).bijective.of_comp_iff' (f A B C)).trans
    ((bijective_iff_mem_permTriples π hπ hker hnil A B C).trans
      (f2_mem_permTriples_iff (coefficientTriple π A B C)))

/-- The linear residue coefficient of a permutation cubic is `1`, so the
linear residue coefficient of its shift by the identity is `0`. -/
theorem not_complete (hπ : Function.Surjective π)
    (hker : RingHom.ker π ≠ 0) (hnil : IsNilpotent (RingHom.ker π)) (A B C D : R) :
    ¬ (Function.Bijective (fun x => f A B C x + D) ∧
      Function.Bijective (fun x => f A B C x + D + x)) := by
  rintro ⟨h, hshift⟩
  have hC := ((eval_bijective_iff π hπ hker hnil A B C D).mp h).2.2
  have hshiftEq : (fun x => f A B C x + D + x) = (fun x => f A B (C + 1) x + D) := by
    funext x
    rw [add_right_comm (f A B C x) D x]
    simp only [f, add_mul, one_mul, add_assoc]
  rw [hshiftEq] at hshift
  have hshiftC := ((eval_bijective_iff π hπ hker hnil A B (C + 1) D).mp hshift).2.2
  have htwo : (1 : ZMod 2) + 1 = 0 := rfl
  rw [map_add, hC, map_one, htwo] at hshiftC
  exact zero_ne_one hshiftC

private theorem addKer_card : Nat.card π.toAddMonoidHom.ker = Nat.card (RingHom.ker π) := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
  change z ∈ π.toAddMonoidHom.ker ↔ z ∈ RingHom.ker π
  exact (AddMonoidHom.mem_ker (f := π.toAddMonoidHom)).trans (RingHom.mem_ker (f := π)).symm

/-- For exact degree three, remove the lifts whose first coefficient is zero in `R`. -/
theorem perm_triple_lifts_card (hπ : Function.Surjective π) :
    let K := Nat.card (RingHom.ker π)
    Nat.card {t : R × R × R // coefficientTriple π t.1 t.2.1 t.2.2 ∈ permTriples 2 ∧ t.1 ≠ 0} =
      K ^ 3 - K ^ 2 := by
  classical
  letI : Fintype R := Fintype.ofFinite R
  let qualifies (t : R × R × R) : Prop := coefficientTriple π t.1 t.2.1 t.2.2 ∈ permTriples 2
  let Lifts := Subtype qualifies
  let zeroFirst (t : Lifts) : Prop := t.val.1 = 0
  let K := Nat.card (RingHom.ker π)
  have hsurj : Function.Surjective π.toAddMonoidHom := hπ
  have htotalCard : (permTriples 2).card = 1 :=
    congrArg Prod.fst ResidueTriples.f2_perm_counts
  have hzeroCard : ((permTriples 2).filter fun t => t.1 = 0).card = 1 :=
    congrArg Prod.snd ResidueTriples.f2_perm_counts
  have htotal : Nat.card Lifts = K ^ 3 := by
    simpa only [addKer_card π, htotalCard, one_mul] using!
      card_triple_lifts π.toAddMonoidHom hsurj (permTriples 2)
  have hzero : Nat.card {t : Lifts // zeroFirst t} = K ^ 2 := by
    calc
      _ = Nat.card {t // qualifies t ∧ t.1 = 0} := Nat.card_congr
        (Equiv.subtypeSubtypeEquivSubtypeInter qualifies (fun t => t.1 = 0))
      _ = _ := by
        simpa only [addKer_card π, hzeroCard, one_mul] using!
          card_zero_first_triple_lifts π.toAddMonoidHom hsurj (permTriples 2)
  have hpartition : Nat.card {t : Lifts // zeroFirst t} + Nat.card {t : Lifts // ¬ zeroFirst t} =
      Nat.card Lifts := by
    simpa only [Nat.card_sum] using Nat.card_congr (Equiv.sumCompl zeroFirst)
  change Nat.card {t // qualifies t ∧ t.1 ≠ 0} = K ^ 3 - K ^ 2
  calc
    _ = Nat.card {t : Lifts // ¬ zeroFirst t} := Nat.card_congr
      (Equiv.subtypeSubtypeEquivSubtypeInter qualifies (fun t => t.1 ≠ 0)).symm
    _ = Nat.card Lifts - Nat.card {t : Lifts // zeroFirst t} := by
      rw [← hpartition, Nat.add_sub_cancel_left]
    _ = _ := by rw [htotal, hzero]

/-- The constant coefficient can be any element of `R`. -/
theorem perm_card (hπ : Function.Surjective π)
    (hker : RingHom.ker π ≠ 0) (hnil : IsNilpotent (RingHom.ker π)) :
    let K := Nat.card (RingHom.ker π)
    Nat.card {q : R × R × R × R // q.1 ≠ 0 ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2)} =
      Nat.card R * (K ^ 3 - K ^ 2) := by
  let Lifts := {t : R × R × R //
    coefficientTriple π t.1 t.2.1 t.2.2 ∈ permTriples 2 ∧ t.1 ≠ 0}
  have hqual (A B C D : R) : Function.Bijective (fun x => f A B C x + D) ↔
      coefficientTriple π A B C ∈ permTriples 2 :=
    (eval_bijective_iff π hπ hker hnil A B C D).trans
      (f2_mem_permTriples_iff (coefficientTriple π A B C)).symm
  let E : {q : R × R × R × R // q.1 ≠ 0 ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2)} ≃ R × Lifts :=
    { toFun := fun q => (q.val.2.2.2, ⟨(q.val.1, q.val.2.1, q.val.2.2.1),
        (hqual _ _ _ _).mp q.property.2, q.property.1⟩)
      invFun := fun x => ⟨(x.2.val.1, x.2.val.2.1, x.2.val.2.2, x.1),
        x.2.property.2, (hqual _ _ _ _).mpr x.2.property.1⟩
      left_inv := by
        rintro ⟨⟨A, B, C, D⟩, h⟩
        rfl
      right_inv := by
        rintro ⟨D, ⟨⟨A, B, C⟩, h⟩⟩
        rfl }
  exact (Nat.card_congr E).trans ((Nat.card_prod R Lifts).trans
    (congrArg (Nat.card R * ·) (perm_triple_lifts_card π hπ)))

theorem complete_card (hπ : Function.Surjective π)
    (hker : RingHom.ker π ≠ 0) (hnil : IsNilpotent (RingHom.ker π)) :
    Nat.card {q : R × R × R × R // q.1 ≠ 0 ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2) ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2 + x)} = 0 := by
  apply Nat.card_eq_zero.mpr
  exact Or.inl ⟨fun q => not_complete π hπ hker hnil _ _ _ _ q.property.2⟩

/-- A surjective reduction to `ZMod 2` partitions the ring into two equal fibers. -/
theorem two_mul_kernel_card (hπ : Function.Surjective π) :
    2 * Nat.card (RingHom.ker π) = Nat.card R := by
  let g := π.toAddMonoidHom
  have hg : Function.Surjective g := hπ
  have hfiber (r : ZMod 2) :
      Nat.card {x : R // g x = r} = Nat.card (RingHom.ker π) :=
    (Fibers.card_residueFiber_eq_card_ker g hg r).trans (addKer_card π)
  calc
    2 * Nat.card (RingHom.ker π) = ∑ r : ZMod 2, Nat.card {x : R // g x = r} := by
      simp only [hfiber, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, ZMod.card]
    _ = Nat.card (Σ r : ZMod 2, {x : R // g x = r}) := Nat.card_sigma.symm
    _ = Nat.card R := Nat.card_congr (Equiv.sigmaFiberEquiv g)

theorem kernel_card_of_card_eq (hπ : Function.Surjective π) (e : ℕ) (he : 0 < e)
    (hcard : Nat.card R = (2 ^ e) ^ 2) : Nat.card (RingHom.ker π) = 2 ^ (2 * e - 1) := by
  apply mul_left_cancel₀ (a := (2 : ℕ)) two_ne_zero
  rw [two_mul_kernel_card π hπ, hcard, ← pow_mul, mul_comm e 2]
  rw [mul_comm 2 (2 ^ (2 * e - 1)), ← pow_succ]
  have hpos : 0 < 2 * e := Nat.mul_pos (show 0 < (2 : ℕ) by decide) he
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)]

/-- The exact-degree count when the ring has two coordinates over `ZMod (2 ^ e)`. -/
theorem prime_power_perm_card (hπ : Function.Surjective π)
    (hker : RingHom.ker π ≠ 0) (hnil : IsNilpotent (RingHom.ker π))
    (e : ℕ) (he : 0 < e) (hcard : Nat.card R = (2 ^ e) ^ 2) :
    let K := 2 ^ (2 * e - 1)
    Nat.card {q : R × R × R × R // q.1 ≠ 0 ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2)} =
      (2 ^ e) ^ 2 * (K ^ 3 - K ^ 2) := by
  simpa only [hcard, kernel_card_of_card_eq π hπ e he hcard] using perm_card π hπ hker hnil

end Reduction

end D5.S3.Algebra.FiniteRings.Telveenus.RamifiedTwo.ResidueCriterion

namespace D5.S3.Algebra.FiniteRings.Telveenus.RamifiedTwo

open D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic (f)

theorem ramifiedQuadReduction_ker_ne_zero (e : ℕ) (he : 0 < e) :
    RingHom.ker (ramifiedQuadReduction e he) ≠ 0 := by
  rw [Ideal.zero_eq_bot, ramifiedQuadReduction_ker]
  intro h
  have hmem : (QuadraticAlgebra.omega + 1 : RamifiedQuad e) ∈
      Ideal.span ({2, QuadraticAlgebra.omega + 1} : Set (RamifiedQuad e)) :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [h] at hmem
  have hz := (Submodule.mem_bot (RamifiedQuad e)).mp hmem
  have him : (1 : ZMod (2 ^ e)) = 0 := by
    simpa only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_omega,
      QuadraticAlgebra.im_one, QuadraticAlgebra.im_zero, add_zero] using
      congrArg (fun z : RamifiedQuad e => z.im) hz
  let reduction : ZMod (2 ^ e) →+* ZMod 2 :=
    ZMod.castHom (dvd_pow_self 2 (Nat.ne_of_gt he)) (ZMod 2)
  have htwo : (1 : ZMod 2) = 0 := by
    simpa only [map_one, map_zero] using congrArg reduction him
  letI : Fact (1 < (2 : ℕ)) := ⟨by decide⟩
  exact one_ne_zero htwo

/-- The square of the reduction kernel lies in the ideal generated by two. -/
theorem ramifiedQuadReduction_ker_pow_eq_bot (e : ℕ) (he : 0 < e) :
    RingHom.ker (ramifiedQuadReduction e he) ^ (2 * e) = ⊥ := by
  rw [ramifiedQuadReduction_ker]
  let w : RamifiedQuad e := QuadraticAlgebra.omega + 1
  let J : Ideal (RamifiedQuad e) := Ideal.span {2, w}
  let I : Ideal (RamifiedQuad e) := Ideal.span {2}
  change J ^ (2 * e) = ⊥
  have htwo : (2 : RamifiedQuad e) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have homega_sq : (QuadraticAlgebra.omega : RamifiedQuad e) ^ 2 = -3 := by
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp only [map_neg, map_ofNat, map_zero, zero_mul, add_zero]
  have hw_sq : w ^ 2 = 2 * (QuadraticAlgebra.omega - 1) := by
    change (QuadraticAlgebra.omega + 1 : RamifiedQuad e) ^ 2 =
      2 * (QuadraticAlgebra.omega - 1)
    rw [add_sq, homega_sq]
    ring
  have hJ_sq : J ^ 2 ≤ I := by
    change Ideal.span ({2, w} : Set (RamifiedQuad e)) ^ 2 ≤ I
    rw [pow_two, Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact I.mul_mem_left 2 htwo
    · exact Ideal.mul_mem_right w I htwo
    · exact I.mul_mem_left w htwo
    · rw [← pow_two, hw_sq]
      exact Ideal.mul_mem_right (QuadraticAlgebra.omega - 1) I htwo
  have hchar : (2 : ZMod (2 ^ e)) ^ e = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ e)
  have htwo_pow : (2 : RamifiedQuad e) ^ e = 0 := by
    simpa only [map_pow, map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod (2 ^ e)) (RamifiedQuad e)) hchar
  have hI_pow : I ^ e = ⊥ := by
    change Ideal.span ({2} : Set (RamifiedQuad e)) ^ e = ⊥
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, htwo_pow]
  apply le_antisymm _ bot_le
  calc
    J ^ (2 * e) = (J ^ 2) ^ e := pow_mul J 2 e
    _ ≤ I ^ e := Ideal.pow_right_mono hJ_sq e
    _ = ⊥ := hI_pow

theorem ramifiedQuadReduction_ker_isNilpotent (e : ℕ) (he : 0 < e) :
    IsNilpotent (RingHom.ker (ramifiedQuadReduction e he)) :=
  ⟨2 * e, (ramifiedQuadReduction_ker_pow_eq_bot e he).trans Ideal.zero_eq_bot.symm⟩

theorem ramifiedQuad_card (e : ℕ) : Nat.card (RamifiedQuad e) = (2 ^ e) ^ 2 := by
  let coords := QuadraticAlgebra.equivProd (-3 : ZMod (2 ^ e)) 0
  calc
    Nat.card (RamifiedQuad e) = Nat.card (ZMod (2 ^ e) × ZMod (2 ^ e)) :=
      Nat.card_congr coords
    _ = (2 ^ e) ^ 2 := by rw [Nat.card_prod, Nat.card_zmod, pow_two]

private theorem ramifiedQuad_finite (e : ℕ) : Finite (RamifiedQuad e) := by
  letI : NeZero (2 ^ e : ℕ) := ⟨pow_ne_zero _ Nat.prime_two.ne_zero⟩
  exact Finite.of_equiv _ (QuadraticAlgebra.equivProd (-3 : ZMod (2 ^ e)) 0).symm

theorem ramifiedQuadReduction_ker_card (e : ℕ) (he : 0 < e) :
    Nat.card (RingHom.ker (ramifiedQuadReduction e he)) = 2 ^ (2 * e - 1) := by
  letI : Finite (RamifiedQuad e) := ramifiedQuad_finite e
  exact RamifiedTwo.ResidueCriterion.kernel_card_of_card_eq (ramifiedQuadReduction e he)
    (ramifiedQuadReduction_surjective e he) e he (ramifiedQuad_card e)

/-- Count permutation cubics by coefficient tuples with nonzero cubic coefficient. -/
theorem ramifiedQuad_perm_card (e : ℕ) (he : 0 < e) :
    let R := RamifiedQuad e
    let K := 2 ^ (2 * e - 1)
    Nat.card {q : R × R × R × R // q.1 ≠ 0 ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2)} =
      (2 ^ e) ^ 2 * (K ^ 3 - K ^ 2) := by
  letI : Finite (RamifiedQuad e) := ramifiedQuad_finite e
  exact RamifiedTwo.ResidueCriterion.prime_power_perm_card (ramifiedQuadReduction e he)
    (ramifiedQuadReduction_surjective e he) (ramifiedQuadReduction_ker_ne_zero e he)
    (ramifiedQuadReduction_ker_isNilpotent e he) e he (ramifiedQuad_card e)

/-- There are no complete cubics with nonzero cubic coefficient. -/
theorem ramifiedQuad_complete_card (e : ℕ) (he : 0 < e) :
    let R := RamifiedQuad e
    Nat.card {q : R × R × R × R // q.1 ≠ 0 ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2) ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2 + x)} = 0 := by
  letI : Finite (RamifiedQuad e) := ramifiedQuad_finite e
  exact RamifiedTwo.ResidueCriterion.complete_card (ramifiedQuadReduction e he)
    (ramifiedQuadReduction_surjective e he) (ramifiedQuadReduction_ker_ne_zero e he)
    (ramifiedQuadReduction_ker_isNilpotent e he)

end D5.S3.Algebra.FiniteRings.Telveenus.RamifiedTwo

namespace D5.S3.Algebra.FiniteRings.Telveenus.RamifiedTwo

open D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic (f)
open D5.S3.Algebra.FiniteRings.Telveenus.ResidueTriples (permTriples f2_perm_counts)
open D5.S3.Algebra.FiniteRings.Telveenus.Fibers (finite_quadratic_power card_zero_leading_lifts card_leading_partition)
section P2

local instance p2Finite (e : ℕ) : Finite (RamifiedQuad e) :=
  finite_quadratic_power 2 e Nat.prime_two.ne_zero

theorem p2_perm_zero_leading_card (e : ℕ) (he : 0 < e) :
    let R := RamifiedQuad e
    let K := 2 ^ (2 * e - 1)
    Nat.card {q : R × R × R × R // q.1 = 0 ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2)} =
      (2 ^ e) ^ 2 * K ^ 2 := by
  let π := ramifiedQuadReduction e he
  have hQ (q : RamifiedQuad e × RamifiedQuad e × RamifiedQuad e × RamifiedQuad e) :
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2) ↔
        (π q.1, π q.2.1, π q.2.2.1) ∈ permTriples 2 :=
    (RamifiedTwo.ResidueCriterion.eval_bijective_iff π (ramifiedQuadReduction_surjective e he)
      (RamifiedTwo.ramifiedQuadReduction_ker_ne_zero e he)
      (RamifiedTwo.ramifiedQuadReduction_ker_isNilpotent e he)
      q.1 q.2.1 q.2.2.1 q.2.2.2).trans
        (RamifiedTwo.ResidueCriterion.f2_mem_permTriples_iff (π q.1, π q.2.1, π q.2.2.1)).symm
  have hzero : ((permTriples 2).filter fun r => r.1 = 0).card = 1 :=
    congrArg Prod.snd f2_perm_counts
  simpa only [hzero, one_mul, RamifiedTwo.ramifiedQuad_card e,
    RamifiedTwo.ramifiedQuadReduction_ker_card e he, π] using
    card_zero_leading_lifts π (ramifiedQuadReduction_surjective e he) (permTriples 2) hQ

theorem p2_perm_card (e : ℕ) (he : 0 < e) :
    let R := RamifiedQuad e
    let K := 2 ^ (2 * e - 1)
    Nat.card {q : R × R × R × R //
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2)} =
      (2 ^ e) ^ 2 * K ^ 3 := by
  dsimp only
  have hpow : (2 ^ (2 * e - 1) : ℕ) ^ 2 ≤ (2 ^ (2 * e - 1) : ℕ) ^ 3 :=
    Nat.pow_le_pow_right (pow_pos (by decide) _) (by decide)
  rw [card_leading_partition (R := RamifiedQuad e), RamifiedTwo.ramifiedQuad_perm_card e he,
    p2_perm_zero_leading_card e he, ← Nat.mul_add, Nat.sub_add_cancel hpow]

theorem p2_complete_zero_leading_card (e : ℕ) (he : 0 < e) :
    let R := RamifiedQuad e
    Nat.card {q : R × R × R × R // q.1 = 0 ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2) ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2 + x)} = 0 := by
  apply Nat.card_eq_zero.mpr
  exact Or.inl ⟨fun q =>
    RamifiedTwo.ResidueCriterion.not_complete (ramifiedQuadReduction e he)
      (ramifiedQuadReduction_surjective e he)
      (RamifiedTwo.ramifiedQuadReduction_ker_ne_zero e he)
      (RamifiedTwo.ramifiedQuadReduction_ker_isNilpotent e he)
      _ _ _ _ q.property.2⟩

theorem p2_complete_card (e : ℕ) (he : 0 < e) :
    let R := RamifiedQuad e
    Nat.card {q : R × R × R × R //
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2) ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2 + x)} = 0 := by
  dsimp only
  rw [card_leading_partition (R := RamifiedQuad e),
    RamifiedTwo.ramifiedQuad_complete_card e he, p2_complete_zero_leading_card e he]

end P2

end D5.S3.Algebra.FiniteRings.Telveenus.RamifiedTwo
