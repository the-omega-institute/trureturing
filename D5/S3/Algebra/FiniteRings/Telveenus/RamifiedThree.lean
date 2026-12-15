/- GID: D5/S3/Algebra/FiniteRings/Telveenus/RamifiedThree
   generality: I
   mirror-B: D5/B/S3/Algebra/FiniteRings/Telveenus/RamifiedThree
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Algebra.Field.ZMod, mathlib/module/Mathlib.Algebra.QuadraticAlgebra.Basic, mathlib/module/Mathlib.RingTheory.Ideal.Quotient.Operations, mathlib/module/Mathlib.RingTheory.LocalRing.ResidueField.Basic]
   utility: none
   digest: The ramified reduction at three gives cubic permutation and complete permutation coefficient counts over Telveenus's ring modulo positive powers of three. -/

import D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The ramified quadratic algebra and cubic counts at three. -/

namespace D5.S3.Algebra.FiniteRings.Telveenus.RamifiedThree

abbrev RamifiedQuad (e : ℕ) := QuadraticAlgebra (ZMod (3 ^ e)) (-3) 0

private def coefficientReduction (e : ℕ) (he : 0 < e) : ZMod (3 ^ e) →+* ZMod 3 :=
  ZMod.castHom (dvd_pow_self 3 (Nat.ne_of_gt he)) (ZMod 3)

@[simp]
private theorem coefficientReduction_three (e : ℕ) (he : 0 < e) :
    coefficientReduction e he 3 = 0 := by
  change coefficientReduction e he (↑(3 : ℕ)) = 0
  rw [map_natCast, ZMod.natCast_self]

/-- Reduce the real coordinate modulo three. -/
def ramifiedQuadReduction (e : ℕ) (he : 0 < e) : RamifiedQuad e →+* ZMod 3 where
  toFun z := coefficientReduction e he z.re
  map_zero' := (coefficientReduction e he).map_zero
  map_one' := (coefficientReduction e he).map_one
  map_add' z w := (coefficientReduction e he).map_add z.re w.re
  map_mul' z w := by
    change coefficientReduction e he (z * w).re =
      coefficientReduction e he z.re * coefficientReduction e he w.re
    rw [QuadraticAlgebra.re_mul]
    simp only [map_add, map_mul, map_neg, coefficientReduction_three, neg_zero,
      zero_mul, add_zero]

theorem ramifiedQuadReduction_apply (e : ℕ) (he : 0 < e) (z : RamifiedQuad e) :
    ramifiedQuadReduction e he z =
      ZMod.castHom (dvd_pow_self 3 (Nat.ne_of_gt he)) (ZMod 3) z.re :=
  rfl

theorem ramifiedQuadReduction_surjective (e : ℕ) (he : 0 < e) :
    Function.Surjective (ramifiedQuadReduction e he) := by
  intro x
  obtain ⟨a, ha⟩ := ZMod.castHom_surjective (dvd_pow_self 3 (Nat.ne_of_gt he)) x
  exact ⟨⟨a, 0⟩, ha⟩

private theorem coefficientReduction_eq_zero_iff (e : ℕ) (he : 0 < e)
    (a : ZMod (3 ^ e)) : coefficientReduction e he a = 0 ↔ 3 ∣ a.val := by
  let : NeZero (3 ^ e) := ⟨pow_ne_zero _ Nat.prime_three.ne_zero⟩
  rw [coefficientReduction, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

private theorem isUnit_iff_coefficientReduction_ne_zero (e : ℕ) (he : 0 < e)
    (a : ZMod (3 ^ e)) : IsUnit a ↔ coefficientReduction e he a ≠ 0 := by
  let : NeZero (3 ^ e) := ⟨pow_ne_zero _ Nat.prime_three.ne_zero⟩
  rw [ne_eq, coefficientReduction_eq_zero_iff e he a]
  simpa only [ZMod.natCast_zmod_val] using
    (ZMod.isUnit_natCast_iff_not_dvd_pow (a := a.val) Nat.prime_three he)

theorem ramifiedQuad_isUnit_iff (e : ℕ) (he : 0 < e) (z : RamifiedQuad e) :
    IsUnit z ↔ ramifiedQuadReduction e he z ≠ 0 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hnorm : coefficientReduction e he z.norm = (ramifiedQuadReduction e he z) ^ 2 := by
    change coefficientReduction e he z.norm = (coefficientReduction e he z.re) ^ 2
    rw [QuadraticAlgebra.norm_def]
    simp only [map_sub, map_mul, map_neg, coefficientReduction_three,
      neg_zero, zero_mul, add_zero, sub_zero, pow_two]
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, isUnit_iff_coefficientReduction_ne_zero e he, hnorm]
  simp only [pow_two, ne_eq, mul_eq_zero, or_self]

theorem ramifiedQuad_isLocalRing (e : ℕ) (he : 0 < e) : IsLocalRing (RamifiedQuad e) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsLocalHom (ramifiedQuadReduction e he) :=
    ⟨fun z hz => (ramifiedQuad_isUnit_iff e he z).mpr (isUnit_iff_ne_zero.mp hz)⟩
  exact (ramifiedQuadReduction e he).domain_isLocalRing

theorem ramifiedQuadReduction_ker (e : ℕ) (he : 0 < e) :
    RingHom.ker (ramifiedQuadReduction e he) =
      Ideal.span ({QuadraticAlgebra.omega} : Set (RamifiedQuad e)) := by
  refine SetLike.ext fun z => ?_
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hz
    change coefficientReduction e he z.re = 0 at hz
    obtain ⟨c, hc⟩ := (coefficientReduction_eq_zero_iff e he z.re).mp hz
    let : NeZero (3 ^ e) := ⟨pow_ne_zero _ Nat.prime_three.ne_zero⟩
    have hre : z.re = 3 * (c : ZMod (3 ^ e)) := by
      calc
        z.re = (z.re.val : ZMod (3 ^ e)) := (ZMod.natCast_zmod_val z.re).symm
        _ = ((3 * c : ℕ) : ZMod (3 ^ e)) := by rw [hc]
        _ = 3 * (c : ZMod (3 ^ e)) := Nat.cast_mul 3 c
    refine ⟨⟨z.im, -(c : ZMod (3 ^ e))⟩, ?_⟩
    apply QuadraticAlgebra.ext
    · simpa only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_omega,
        QuadraticAlgebra.im_omega, zero_mul, mul_one, zero_add, neg_mul_neg] using hre
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega,
        QuadraticAlgebra.im_omega, zero_mul, one_mul, zero_add, add_zero]
  · rintro ⟨a, rfl⟩
    have homega : ramifiedQuadReduction e he (QuadraticAlgebra.omega : RamifiedQuad e) = 0 :=
      (coefficientReduction e he).map_zero
    rw [map_mul, homega, zero_mul]

theorem ramifiedQuad_local_residue (e : ℕ) (he : 0 < e) :
    ∃ h : IsLocalRing (RamifiedQuad e),
      letI : IsLocalRing (RamifiedQuad e) := h
      IsLocalRing.maximalIdeal (RamifiedQuad e) =
          Ideal.span ({QuadraticAlgebra.omega} : Set (RamifiedQuad e)) ∧
        ∃ E : IsLocalRing.ResidueField (RamifiedQuad e) ≃+* ZMod 3,
          ∀ z : RamifiedQuad e,
            E (IsLocalRing.residue (RamifiedQuad e) z) =
              ZMod.castHom (dvd_pow_self 3 (Nat.ne_of_gt he)) (ZMod 3) z.re := by
  let : IsLocalRing (RamifiedQuad e) := ramifiedQuad_isLocalRing e he
  have hker : IsLocalRing.maximalIdeal (RamifiedQuad e) =
      RingHom.ker (ramifiedQuadReduction e he) := by
    refine SetLike.ext fun z => ?_
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ramifiedQuad_isUnit_iff e he,
      RingHom.mem_ker, ne_eq, not_not]
  refine ⟨inferInstance, hker.trans (ramifiedQuadReduction_ker e he), ?_⟩
  let E := (Ideal.quotEquivOfEq hker).trans
    ((ramifiedQuadReduction e he).quotientKerEquivOfSurjective
      (ramifiedQuadReduction_surjective e he))
  refine ⟨E, ?_⟩
  intro z
  change E (Ideal.Quotient.mk _ z) = _
  dsimp only [E]
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, ramifiedQuadReduction_apply]

end D5.S3.Algebra.FiniteRings.Telveenus.RamifiedThree

namespace D5.S3.Algebra.FiniteRings.Telveenus.RamifiedThree

open scoped BigOperators

/-- Both coordinates of the ramified quadratic algebra range over `ZMod (3 ^ e)`. -/
theorem ramifiedQuad_card (e : ℕ) (_he : 0 < e) :
    Nat.card (RamifiedQuad e) = (3 ^ e) ^ 2 := by
  let coords := QuadraticAlgebra.equivProd (-3 : ZMod (3 ^ e)) 0
  calc
    Nat.card (RamifiedQuad e) = Nat.card (ZMod (3 ^ e) × ZMod (3 ^ e)) :=
      Nat.card_congr coords
    _ = (3 ^ e) ^ 2 := by rw [Nat.card_prod, Nat.card_zmod, pow_two]

/-- The three residue fibers all have the cardinality of the reduction kernel. -/
theorem ramifiedQuadReduction_ker_card (e : ℕ) (he : 0 < e) :
    3 * Nat.card (RingHom.ker (ramifiedQuadReduction e he)) = (3 ^ e) ^ 2 := by
  classical
  letI : NeZero (3 ^ e : ℕ) := ⟨pow_ne_zero _ Nat.prime_three.ne_zero⟩
  letI : Finite (RamifiedQuad e) :=
    Finite.of_equiv _ (QuadraticAlgebra.equivProd (-3 : ZMod (3 ^ e)) 0).symm
  let reduction := ramifiedQuadReduction e he
  let f : RamifiedQuad e →+ ZMod 3 := reduction.toAddMonoidHom
  have hf : Function.Surjective f := ramifiedQuadReduction_surjective e he
  have hzero : Nat.card {z : RamifiedQuad e // f z = 0} =
      Nat.card (RingHom.ker reduction) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
    change reduction z = 0 ↔ z ∈ RingHom.ker reduction
    exact RingHom.mem_ker.symm
  have hfiber (r : ZMod 3) :
      Nat.card {z : RamifiedQuad e // f z = r} = Nat.card (RingHom.ker reduction) :=
    (Fibers.card_residueFiber_eq_card_ker f hf r).trans
      ((Fibers.card_residueFiber_eq_card_ker f hf 0).symm.trans hzero)
  calc
    3 * Nat.card (RingHom.ker reduction) =
        ∑ r : ZMod 3, Nat.card {z : RamifiedQuad e // f z = r} := by
      simp only [hfiber, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, ZMod.card]
    _ = Nat.card (Σ r : ZMod 3, {z : RamifiedQuad e // f z = r}) := Nat.card_sigma.symm
    _ = Nat.card (RamifiedQuad e) := Nat.card_congr (Equiv.sigmaFiberEquiv f)
    _ = (3 ^ e) ^ 2 := ramifiedQuad_card e he

end D5.S3.Algebra.FiniteRings.Telveenus.RamifiedThree

namespace D5.S3.Algebra.FiniteRings.Telveenus.RamifiedThree


private theorem omega_ne_zero (e : ℕ) (he : 0 < e) :
    (QuadraticAlgebra.omega : RamifiedQuad e) ≠ 0 := by
  intro homega
  have him : (1 : ZMod (3 ^ e)) = 0 :=
    congrArg (fun z : RamifiedQuad e => z.im) homega
  let reduction : ZMod (3 ^ e) →+* ZMod 3 :=
    ZMod.castHom (dvd_pow_self 3 (Nat.ne_of_gt he)) (ZMod 3)
  have hthree : (1 : ZMod 3) = 0 := by
    simpa only [map_one, map_zero] using congrArg reduction him
  letI : Fact (1 < (3 : ℕ)) := ⟨by decide⟩
  exact one_ne_zero hthree

private theorem omega_pow_two_mul_eq_zero (e : ℕ) :
    (QuadraticAlgebra.omega : RamifiedQuad e) ^ (2 * e) = 0 := by
  let coeff := algebraMap (ZMod (3 ^ e)) (RamifiedQuad e)
  have hsquare : (QuadraticAlgebra.omega : RamifiedQuad e) ^ 2 = coeff (-3) := by
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp only [coeff, map_zero, zero_mul, add_zero]
  have hchar : (3 : ZMod (3 ^ e)) ^ e = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ e)
  have hneg : (-3 : ZMod (3 ^ e)) ^ e = 0 := by
    rw [neg_pow, hchar, mul_zero]
  calc
    (QuadraticAlgebra.omega : RamifiedQuad e) ^ (2 * e) =
        ((QuadraticAlgebra.omega : RamifiedQuad e) ^ 2) ^ e := pow_mul _ _ _
    _ = coeff ((-3 : ZMod (3 ^ e)) ^ e) := by rw [hsquare, map_pow]
    _ = 0 := by rw [hneg, map_zero]

/-- The maximal ideal is nonzero and its `(2 * e)`th power vanishes. -/
theorem ramifiedQuad_maximalIdeal_nonzero_nilpotent (e : ℕ) (he : 0 < e) :
    letI : IsLocalRing (RamifiedQuad e) := ramifiedQuad_isLocalRing e he
    IsLocalRing.maximalIdeal (RamifiedQuad e) ≠ ⊥ ∧
      IsLocalRing.maximalIdeal (RamifiedQuad e) ^ (2 * e) = ⊥ := by
  letI : IsLocalRing (RamifiedQuad e) := ramifiedQuad_isLocalRing e he
  change IsLocalRing.maximalIdeal (RamifiedQuad e) ≠ ⊥ ∧
    IsLocalRing.maximalIdeal (RamifiedQuad e) ^ (2 * e) = ⊥
  obtain ⟨_, hspan, _⟩ := ramifiedQuad_local_residue e he
  rw [hspan]
  exact ⟨fun h => omega_ne_zero e he (Ideal.span_singleton_eq_bot.mp h),
    by rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, omega_pow_two_mul_eq_zero]⟩

end D5.S3.Algebra.FiniteRings.Telveenus.RamifiedThree

namespace D5.S3.Algebra.FiniteRings.Telveenus.RamifiedThree.ResidueCriterion

open D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic (f)
open D5.S3.Algebra.FiniteRings.Telveenus.ResidueTriples (Coefficients eval permTriples completeTriples qualifyingTriples)

private theorem ramifiedQuad_finite (e : ℕ) : Finite (RamifiedQuad e) := by
  let : NeZero (3 ^ e) := ⟨pow_ne_zero _ Nat.prime_three.ne_zero⟩
  refine Finite.of_injective (fun z : RamifiedQuad e => (z.re, z.im)) ?_
  intro z w h
  apply QuadraticAlgebra.ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- Reduce all three cubic coefficients using the ramified quadratic reduction. -/
def coefficientTriple (e : ℕ) (he : 0 < e) (A B C : RamifiedQuad e) :
    Coefficients 3 :=
  (ramifiedQuadReduction e he A, ramifiedQuadReduction e he B, ramifiedQuadReduction e he C)

private theorem mem_permTriples_iff (t : Coefficients 3) :
    t ∈ permTriples 3 ↔
      Function.Injective (eval t) ∧ ∀ x, ResidueTriples.derivative t x ≠ 0 := by
  simp only [permTriples, qualifyingTriples, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Injective]

private theorem residue_injective_iff (e : ℕ) (he : 0 < e)
    [IsLocalRing (RamifiedQuad e)] (A B C : RamifiedQuad e) :
    Function.Injective
      (f (IsLocalRing.residue (RamifiedQuad e) A) (IsLocalRing.residue (RamifiedQuad e) B)
        (IsLocalRing.residue (RamifiedQuad e) C)) ↔
      Function.Injective (eval (coefficientTriple e he A B C)) := by
  obtain ⟨_, _, E, hE⟩ := ramifiedQuad_local_residue e he
  let ρ := IsLocalRing.residue (RamifiedQuad e)
  have hreduce (z : RamifiedQuad e) : E (ρ z) = ramifiedQuadReduction e he z :=
    (hE z).trans (ramifiedQuadReduction_apply e he z).symm
  have heval (x : IsLocalRing.ResidueField (RamifiedQuad e)) :
      E (f (ρ A) (ρ B) (ρ C) x) = eval (coefficientTriple e he A B C) (E x) := by
    simp only [f, eval, coefficientTriple, map_add, map_mul, map_pow, hreduce]
  change Function.Injective (f (ρ A) (ρ B) (ρ C)) ↔ _
  constructor
  · intro hinj x y hxy
    obtain ⟨u, rfl⟩ := E.surjective x
    obtain ⟨v, rfl⟩ := E.surjective y
    rw [← heval u, ← heval v] at hxy
    exact congrArg (fun z => E z) (hinj (E.injective hxy))
  · intro hinj x y hxy
    apply E.injective
    apply hinj
    rw [← heval x, ← heval y, hxy]

theorem ramifiedQuad_derivative_isUnit_iff (e : ℕ) (he : 0 < e)
    (A B C : RamifiedQuad e) :
    (∀ x, IsUnit (LocalCubic.derivative A B C x)) ↔
      ∀ y, ResidueTriples.derivative (coefficientTriple e he A B C) y ≠ 0 := by
  let π := ramifiedQuadReduction e he
  have hderivative (x : RamifiedQuad e) :
      π (LocalCubic.derivative A B C x) =
        ResidueTriples.derivative (coefficientTriple e he A B C) (π x) := by
    change π (LocalCubic.derivative A B C x) =
      3 * π A * (π x) ^ 2 + 2 * π B * π x + π C
    simp only [LocalCubic.derivative, map_add, map_mul, map_pow,
      map_ofNat π 3, map_ofNat π 2]
  constructor
  · intro hunit y
    obtain ⟨x, rfl⟩ := ramifiedQuadReduction_surjective e he y
    rw [← hderivative]
    exact (ramifiedQuad_isUnit_iff e he _).mp (hunit x)
  · intro hnonzero x
    apply (ramifiedQuad_isUnit_iff e he _).mpr
    change π (LocalCubic.derivative A B C x) ≠ 0
    rw [hderivative]
    exact hnonzero (π x)

/-- A cubic over the ramified quadratic ring is bijective exactly when its
reduced coefficients satisfy the permutation predicate over `ZMod 3`. -/
theorem ramifiedQuad_bijective_iff_mem_permTriples (e : ℕ) (he : 0 < e)
    (A B C : RamifiedQuad e) :
    letI : IsLocalRing (RamifiedQuad e) := ramifiedQuad_isLocalRing e he
    IsLocalRing.maximalIdeal (RamifiedQuad e) ≠ 0 →
      IsNilpotent (IsLocalRing.maximalIdeal (RamifiedQuad e)) →
      (Function.Bijective (f A B C) ↔ coefficientTriple e he A B C ∈ permTriples 3) := by
  let : IsLocalRing (RamifiedQuad e) := ramifiedQuad_isLocalRing e he
  let : Finite (RamifiedQuad e) := ramifiedQuad_finite e
  change IsLocalRing.maximalIdeal (RamifiedQuad e) ≠ 0 →
    IsNilpotent (IsLocalRing.maximalIdeal (RamifiedQuad e)) → _
  intro hm hnil
  rw [mem_permTriples_iff, ← residue_injective_iff e he A B C,
    ← ramifiedQuad_derivative_isUnit_iff e he A B C]
  constructor
  · intro hbij
    obtain ⟨hres, hunit⟩ :=
      LocalCubic.residue_bijective_and_derivative_isUnit A B C hm hnil hbij.1
    exact ⟨hres.1, hunit⟩
  · rintro ⟨hres, hunit⟩
    exact LocalCubic.bijective_of_residue_injective_of_derivative_isUnit
      A B C hres hunit

/-- Bijectivity of the cubic and its sum with the identity corresponds to the
complete triple predicate. -/
theorem ramifiedQuad_bijective_iff_mem_completeTriples (e : ℕ) (he : 0 < e)
    (A B C : RamifiedQuad e) :
    letI : IsLocalRing (RamifiedQuad e) := ramifiedQuad_isLocalRing e he
    IsLocalRing.maximalIdeal (RamifiedQuad e) ≠ 0 →
      IsNilpotent (IsLocalRing.maximalIdeal (RamifiedQuad e)) →
      ((Function.Bijective (f A B C) ∧ Function.Bijective (fun x => f A B C x + x)) ↔
        coefficientTriple e he A B C ∈ completeTriples 3) := by
  let : IsLocalRing (RamifiedQuad e) := ramifiedQuad_isLocalRing e he
  change IsLocalRing.maximalIdeal (RamifiedQuad e) ≠ 0 →
    IsNilpotent (IsLocalRing.maximalIdeal (RamifiedQuad e)) → _
  intro hm hnil
  have hshift : f A B (C + 1) = fun x => f A B C x + x := by
    funext x
    simp only [f, add_mul, one_mul, add_assoc]
  have heval : eval (coefficientTriple e he A B (C + 1)) =
      fun x => eval (coefficientTriple e he A B C) x + x := by
    funext x
    simp only [coefficientTriple, map_add, map_one, eval, add_mul, one_mul, add_assoc]
  have hderivative (x : ZMod 3) :
      ResidueTriples.derivative (coefficientTriple e he A B (C + 1)) x =
        ResidueTriples.derivative (coefficientTriple e he A B C) x + 1 := by
    simp only [coefficientTriple, map_add, map_one, ResidueTriples.derivative,
      add_assoc]
  rw [← hshift, ramifiedQuad_bijective_iff_mem_permTriples e he A B C hm hnil,
    ramifiedQuad_bijective_iff_mem_permTriples e he A B (C + 1) hm hnil]
  simp only [completeTriples, qualifyingTriples, Finset.mem_filter,
    mem_permTriples_iff (coefficientTriple e he A B (C + 1)), heval, hderivative,
    Function.Injective]

end D5.S3.Algebra.FiniteRings.Telveenus.RamifiedThree.ResidueCriterion

namespace D5.S3.Algebra.FiniteRings.Telveenus.RamifiedThree

open D5.S3.Algebra.FiniteRings.Telveenus.RamifiedThree.ResidueCriterion
open D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic (f)
open D5.S3.Algebra.FiniteRings.Telveenus.ResidueTriples
open D5.S3.Algebra.FiniteRings.Telveenus.Fibers (card_triple_lifts card_zero_first_triple_lifts)

private theorem ramifiedQuad_finite (e : ℕ) (he : 0 < e) : Finite (RamifiedQuad e) := by
  apply Nat.finite_of_card_ne_zero
  rw [ramifiedQuad_card e he]
  exact pow_ne_zero _ (pow_ne_zero _ Nat.prime_three.ne_zero)

/-- Subtract the lifts with first coefficient zero in the ring. -/
private theorem card_nonzero_first_triple_lifts (e : ℕ) (he : 0 < e)
    (T : Finset (Coefficients 3)) :
    let K := Nat.card (RingHom.ker (ramifiedQuadReduction e he))
    Nat.card {t : RamifiedQuad e × RamifiedQuad e × RamifiedQuad e //
      coefficientTriple e he t.1 t.2.1 t.2.2 ∈ T ∧ t.1 ≠ 0} =
      T.card * K ^ 3 - (T.filter fun r => r.1 = 0).card * K ^ 2 := by
  letI : Finite (RamifiedQuad e) := ramifiedQuad_finite e he
  letI : Fintype (RamifiedQuad e) := Fintype.ofFinite _
  let reduction := ramifiedQuadReduction e he
  let qualifies (t : RamifiedQuad e × RamifiedQuad e × RamifiedQuad e) : Prop :=
    coefficientTriple e he t.1 t.2.1 t.2.2 ∈ T
  let Lifts := Subtype qualifies
  let zeroFirst (t : Lifts) : Prop := t.val.1 = 0
  have hsurj : Function.Surjective reduction.toAddMonoidHom :=
    ramifiedQuadReduction_surjective e he
  have addKer_card : Nat.card reduction.toAddMonoidHom.ker = Nat.card (RingHom.ker reduction) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
    change z ∈ reduction.toAddMonoidHom.ker ↔ z ∈ RingHom.ker reduction
    exact (AddMonoidHom.mem_ker (f := reduction.toAddMonoidHom)).trans
      (RingHom.mem_ker (f := reduction)).symm
  have htotal : Nat.card Lifts = T.card * (Nat.card (RingHom.ker reduction)) ^ 3 := by
    have hcard : Nat.card {t : RamifiedQuad e × RamifiedQuad e × RamifiedQuad e //
        (reduction.toAddMonoidHom t.1, reduction.toAddMonoidHom t.2.1,
          reduction.toAddMonoidHom t.2.2) ∈ T} =
        T.card * (Nat.card reduction.toAddMonoidHom.ker) ^ 3 :=
      card_triple_lifts reduction.toAddMonoidHom hsurj T
    with_unfolding_all
      change Nat.card Lifts = T.card * (Nat.card reduction.toAddMonoidHom.ker) ^ 3 at hcard
    rwa [addKer_card] at hcard
  have hzero : Nat.card {t : Lifts // zeroFirst t} =
      (T.filter fun r => r.1 = 0).card * (Nat.card (RingHom.ker reduction)) ^ 2 := by
    calc
      Nat.card {t : Lifts // zeroFirst t} =
          Nat.card {t // qualifies t ∧ t.1 = 0} :=
        Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter qualifies (fun t => t.1 = 0))
      _ = _ := by
        have hcard : Nat.card {t : RamifiedQuad e × RamifiedQuad e × RamifiedQuad e //
            (reduction.toAddMonoidHom t.1, reduction.toAddMonoidHom t.2.1,
              reduction.toAddMonoidHom t.2.2) ∈ T ∧ t.1 = 0} =
            (T.filter fun r => r.1 = 0).card * (Nat.card reduction.toAddMonoidHom.ker) ^ 2 :=
          card_zero_first_triple_lifts reduction.toAddMonoidHom hsurj T
        with_unfolding_all
          change Nat.card {t // qualifies t ∧ t.1 = 0} =
            (T.filter fun r => r.1 = 0).card * (Nat.card reduction.toAddMonoidHom.ker) ^ 2 at hcard
        rwa [addKer_card] at hcard
  have hpartition : Nat.card {t : Lifts // zeroFirst t} + Nat.card {t : Lifts // ¬zeroFirst t} =
      Nat.card Lifts := by
    classical
    simpa only [Nat.card_sum] using Nat.card_congr (Equiv.sumCompl zeroFirst)
  change Nat.card {t // qualifies t ∧ t.1 ≠ 0} =
    T.card * (Nat.card (RingHom.ker reduction)) ^ 3 -
      (T.filter fun r => r.1 = 0).card * (Nat.card (RingHom.ker reduction)) ^ 2
  calc
    Nat.card {t // qualifies t ∧ t.1 ≠ 0} = Nat.card {t : Lifts // ¬zeroFirst t} :=
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter qualifies (fun t => t.1 ≠ 0)).symm
    _ = Nat.card Lifts - Nat.card {t : Lifts // zeroFirst t} := by
      rw [← hpartition, Nat.add_sub_cancel_left]
    _ = _ := by rw [htotal, hzero]

theorem ramifiedQuad_perm_triples_card (e : ℕ) (he : 0 < e) :
    let K := Nat.card (RingHom.ker (ramifiedQuadReduction e he))
    Nat.card {t : RamifiedQuad e × RamifiedQuad e × RamifiedQuad e //
      coefficientTriple e he t.1 t.2.1 t.2.2 ∈ permTriples 3 ∧ t.1 ≠ 0} =
      4 * K ^ 3 - 2 * K ^ 2 := by
  have htotal : (permTriples 3).card = 4 := congrArg Prod.fst f3_perm_counts
  have hzero : ((permTriples 3).filter fun r => r.1 = 0).card = 2 :=
    congrArg Prod.snd f3_perm_counts
  simpa only [htotal, hzero] using card_nonzero_first_triple_lifts e he (permTriples 3)

theorem ramifiedQuad_complete_triples_card (e : ℕ) (he : 0 < e) :
    let K := Nat.card (RingHom.ker (ramifiedQuadReduction e he))
    Nat.card {t : RamifiedQuad e × RamifiedQuad e × RamifiedQuad e //
      coefficientTriple e he t.1 t.2.1 t.2.2 ∈ completeTriples 3 ∧ t.1 ≠ 0} =
      K ^ 3 - K ^ 2 := by
  have htotal : (completeTriples 3).card = 1 := congrArg Prod.fst f3_complete_counts
  have hzero : ((completeTriples 3).filter fun r => r.1 = 0).card = 1 :=
    congrArg Prod.snd f3_complete_counts
  simpa only [htotal, hzero, one_mul] using
    card_nonzero_first_triple_lifts e he (completeTriples 3)

private theorem bijective_add_const_iff {R : Type*} [AddGroup R] (g : R → R) (D : R) :
    Function.Bijective (fun x => g x + D) ↔ Function.Bijective g := by
  have hadd : Function.Injective (fun y : R => y + D) := by
    intro y z hyz
    exact add_right_cancel hyz
  constructor
  · intro h
    constructor
    · intro x y hxy
      exact h.1 (congrArg (fun a : R => a + D) hxy)
    · intro y
      obtain ⟨x, hx⟩ := h.2 (y + D)
      exact ⟨x, hadd hx⟩
  · intro h
    constructor
    · intro x y hxy
      exact h.1 (hadd hxy)
    · intro y
      obtain ⟨x, hx⟩ := h.2 (y - D)
      exact ⟨x, by change g x + D = y; rw [hx, sub_add_cancel]⟩

theorem ramifiedQuad_eval_bijective_iff_mem_permTriples (e : ℕ) (he : 0 < e)
    (A B C D : RamifiedQuad e) :
    Function.Bijective (fun x => f A B C x + D) ↔
      coefficientTriple e he A B C ∈ permTriples 3 := by
  rw [bijective_add_const_iff (f A B C) D]
  letI : IsLocalRing (RamifiedQuad e) := ramifiedQuad_isLocalRing e he
  obtain ⟨hm, hpow⟩ := ramifiedQuad_maximalIdeal_nonzero_nilpotent e he
  exact ramifiedQuad_bijective_iff_mem_permTriples e he A B C hm ⟨2 * e, hpow⟩

theorem ramifiedQuad_eval_bijective_iff_mem_completeTriples (e : ℕ) (he : 0 < e)
    (A B C D : RamifiedQuad e) :
    (Function.Bijective (fun x => f A B C x + D) ∧
      Function.Bijective (fun x => f A B C x + D + x)) ↔
      coefficientTriple e he A B C ∈ completeTriples 3 := by
  have hshift : (fun x => f A B C x + D + x) = (fun x => (f A B C x + x) + D) := by
    funext x
    exact add_right_comm (f A B C x) D x
  rw [hshift, bijective_add_const_iff (f A B C) D,
    bijective_add_const_iff (fun x => f A B C x + x) D]
  letI : IsLocalRing (RamifiedQuad e) := ramifiedQuad_isLocalRing e he
  obtain ⟨hm, hpow⟩ := ramifiedQuad_maximalIdeal_nonzero_nilpotent e he
  exact ramifiedQuad_bijective_iff_mem_completeTriples e he A B C hm ⟨2 * e, hpow⟩

private theorem card_with_constant {R : Type*}
    (P : R × R × R → Prop) {Q : R × R × R × R → Prop}
    (h : ∀ q, Q q ↔ P (q.1, q.2.1, q.2.2.1)) :
    Nat.card (Subtype Q) = Nat.card R * Nat.card (Subtype P) := by
  let E : Subtype Q ≃ R × Subtype P := {
    toFun q := (q.val.2.2.2, ⟨(q.val.1, q.val.2.1, q.val.2.2.1), (h q.val).mp q.property⟩)
    invFun x := ⟨(x.2.val.1, x.2.val.2.1, x.2.val.2.2, x.1), (h _).mpr x.2.property⟩
    left_inv := by rintro ⟨⟨A, B, C, D⟩, hq⟩; rfl
    right_inv := by rintro ⟨D, ⟨⟨A, B, C⟩, ht⟩⟩; rfl }
  exact (Nat.card_congr E).trans (Nat.card_prod _ _)

/-- Count permutation cubics by coefficient tuples `(A, B, C, D)` with `A ≠ 0`. -/
theorem ramifiedQuad_perm_card (e : ℕ) (he : 0 < e) :
    let R := RamifiedQuad e
    let K := Nat.card (RingHom.ker (ramifiedQuadReduction e he))
    Nat.card {q : R × R × R × R //
      q.1 ≠ 0 ∧ Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2)} =
      Nat.card R * (4 * K ^ 3 - 2 * K ^ 2) := by
  dsimp only
  calc
    _ = Nat.card (RamifiedQuad e) *
        Nat.card {t : RamifiedQuad e × RamifiedQuad e × RamifiedQuad e //
          coefficientTriple e he t.1 t.2.1 t.2.2 ∈ permTriples 3 ∧ t.1 ≠ 0} := by
      refine card_with_constant (fun t => coefficientTriple e he t.1 t.2.1 t.2.2 ∈
        permTriples 3 ∧ t.1 ≠ 0) ?_
      intro q
      change (q.1 ≠ 0 ∧ Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2)) ↔
        (coefficientTriple e he q.1 q.2.1 q.2.2.1 ∈ permTriples 3 ∧ q.1 ≠ 0)
      rw [ramifiedQuad_eval_bijective_iff_mem_permTriples e he]
      exact and_comm
    _ = _ := congrArg (Nat.card (RamifiedQuad e) * ·) (ramifiedQuad_perm_triples_card e he)

/-- Count complete cubics by coefficient tuples `(A, B, C, D)` with `A ≠ 0`. -/
theorem ramifiedQuad_complete_card (e : ℕ) (he : 0 < e) :
    let R := RamifiedQuad e
    let K := Nat.card (RingHom.ker (ramifiedQuadReduction e he))
    Nat.card {q : R × R × R × R //
      q.1 ≠ 0 ∧ Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2) ∧
        Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2 + x)} =
      Nat.card R * (K ^ 3 - K ^ 2) := by
  dsimp only
  calc
    _ = Nat.card (RamifiedQuad e) *
        Nat.card {t : RamifiedQuad e × RamifiedQuad e × RamifiedQuad e //
          coefficientTriple e he t.1 t.2.1 t.2.2 ∈ completeTriples 3 ∧ t.1 ≠ 0} := by
      refine card_with_constant (fun t => coefficientTriple e he t.1 t.2.1 t.2.2 ∈
        completeTriples 3 ∧ t.1 ≠ 0) ?_
      intro q
      change (q.1 ≠ 0 ∧ Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2) ∧
        Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2 + x)) ↔
        (coefficientTriple e he q.1 q.2.1 q.2.2.1 ∈ completeTriples 3 ∧ q.1 ≠ 0)
      rw [ramifiedQuad_eval_bijective_iff_mem_completeTriples e he]
      exact and_comm
    _ = _ := congrArg (Nat.card (RamifiedQuad e) * ·) (ramifiedQuad_complete_triples_card e he)

end D5.S3.Algebra.FiniteRings.Telveenus.RamifiedThree

namespace D5.S3.Algebra.FiniteRings.Telveenus.RamifiedThree

open D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic (f)
open D5.S3.Algebra.FiniteRings.Telveenus.ResidueTriples (permTriples completeTriples f3_perm_counts f3_complete_counts)
open D5.S3.Algebra.FiniteRings.Telveenus.Fibers (finite_quadratic_power card_zero_leading_lifts card_leading_partition)
section P3

local instance p3Finite (e : ℕ) : Finite (RamifiedQuad e) :=
  finite_quadratic_power 3 e Nat.prime_three.ne_zero

theorem p3_perm_zero_leading_card (e : ℕ) (he : 0 < e) :
    let R := RamifiedQuad e
    let K := Nat.card (RingHom.ker (ramifiedQuadReduction e he))
    Nat.card {q : R × R × R × R // q.1 = 0 ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2)} =
      Nat.card R * (2 * K ^ 2) := by
  have hzero : ((permTriples 3).filter fun r => r.1 = 0).card = 2 :=
    congrArg Prod.snd f3_perm_counts
  simpa only [hzero] using card_zero_leading_lifts
    (ramifiedQuadReduction e he) (ramifiedQuadReduction_surjective e he) (permTriples 3)
    (fun q => by
      exact RamifiedThree.ramifiedQuad_eval_bijective_iff_mem_permTriples e he
        q.1 q.2.1 q.2.2.1 q.2.2.2)

theorem p3_perm_card (e : ℕ) (he : 0 < e) :
    let R := RamifiedQuad e
    let K := Nat.card (RingHom.ker (ramifiedQuadReduction e he))
    Nat.card {q : R × R × R × R //
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2)} =
      Nat.card R * (4 * K ^ 3) := by
  dsimp only
  let K := Nat.card (RingHom.ker (ramifiedQuadReduction e he))
  have hpos : 0 < K := Nat.card_pos
  have hle : 2 * K ^ 2 ≤ 4 * K ^ 3 :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hpos (by decide))
  rw [card_leading_partition (R := RamifiedQuad e), RamifiedThree.ramifiedQuad_perm_card e he,
    p3_perm_zero_leading_card e he, ← Nat.mul_add, Nat.sub_add_cancel hle]

theorem p3_complete_zero_leading_card (e : ℕ) (he : 0 < e) :
    let R := RamifiedQuad e
    let K := Nat.card (RingHom.ker (ramifiedQuadReduction e he))
    Nat.card {q : R × R × R × R // q.1 = 0 ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2) ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2 + x)} =
      Nat.card R * K ^ 2 := by
  have hzero : ((completeTriples 3).filter fun r => r.1 = 0).card = 1 :=
    congrArg Prod.snd f3_complete_counts
  simpa only [hzero, one_mul] using card_zero_leading_lifts
    (ramifiedQuadReduction e he) (ramifiedQuadReduction_surjective e he) (completeTriples 3)
    (fun q => by
      exact RamifiedThree.ramifiedQuad_eval_bijective_iff_mem_completeTriples e he
        q.1 q.2.1 q.2.2.1 q.2.2.2)

theorem p3_complete_card (e : ℕ) (he : 0 < e) :
    let R := RamifiedQuad e
    let K := Nat.card (RingHom.ker (ramifiedQuadReduction e he))
    Nat.card {q : R × R × R × R //
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2) ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2 + x)} =
      Nat.card R * K ^ 3 := by
  dsimp only
  let K := Nat.card (RingHom.ker (ramifiedQuadReduction e he))
  have hpos : 0 < K := Nat.card_pos
  have hpow : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right hpos (by decide)
  rw [card_leading_partition (R := RamifiedQuad e),
    RamifiedThree.ramifiedQuad_complete_card e he, p3_complete_zero_leading_card e he,
    ← Nat.mul_add, Nat.sub_add_cancel hpow]

end P3

end D5.S3.Algebra.FiniteRings.Telveenus.RamifiedThree
