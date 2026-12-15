/- GID: D5/S3/Algebra/FiniteRings/Telveenus/Unramified
   generality: G
   mirror-B: D5/B/S3/Algebra/FiniteRings/Telveenus/Unramified
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Algebra.Group.Units.Equiv, mathlib/module/Mathlib.Algebra.Polynomial.Degree.Support, mathlib/module/Mathlib.Algebra.Polynomial.Eval.Defs, mathlib/module/Mathlib.Algebra.Ring.Prod, mathlib/module/Mathlib.Data.Fintype.Prod, mathlib/module/Mathlib.GroupTheory.Index, mathlib/module/Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots, mathlib/module/Mathlib.Tactic.FieldSimp, mathlib/module/Mathlib.Tactic.LinearCombination, mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: The affine residue criterion gives cubic permutation and complete permutation coefficient counts in the split and inert odd prime-power cases of Telveenus's ring. -/

import D5.S3.Algebra.FiniteRings.Telveenus.Quadratic
import D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Cubic counts in the split and inert odd prime-power cases. -/

open scoped BigOperators

namespace D5.S3.Algebra.FiniteRings.Telveenus.CubicCollisions

variable {k : Type*} [Field k] {ζ : k}

/-- A depressed cubic has a collision over a field containing a primitive cube root. -/
theorem exists_depressed_cubic_collision (hζ : IsPrimitiveRoot ζ 3) (p : k) :
    ∃ x y : k, x ≠ y ∧ x ^ 3 + p * x = y ^ 3 + p * y := by
  have hprod : ζ * ζ ^ 2 = 1 := calc
    ζ * ζ ^ 2 = ζ ^ 3 := by ring
    _ = 1 := hζ.pow_eq_one
  have hsum : ζ + ζ ^ 2 = -1 := by
    have hgeom : (1 : k) + ζ + ζ ^ 2 = 0 := by
      simpa [Finset.sum_range_succ] using hζ.geom_sum_eq_zero (by decide)
    calc
      ζ + ζ ^ 2 = (1 + ζ + ζ ^ 2) - 1 := by ring
      _ = -1 := by rw [hgeom, zero_sub]
  have hdist : ζ ≠ ζ ^ 2 := by
    intro h
    have hpow : ζ ^ 1 = ζ ^ 2 := by simpa only [pow_one] using h
    have heq : (1 : ℕ) = 2 := hζ.pow_inj (by decide) (by decide) hpow
    have hne : (1 : ℕ) ≠ 2 := by decide
    exact hne heq

  -- The change of coordinates sends the diagonal to v = -(ζ ^ 2) * u.
  have hwitness : ∃ u v : k, v ≠ -(ζ ^ 2) * u ∧ u * v = -p := by
    by_cases hp : -p = -(ζ ^ 2)
    · refine ⟨ζ, -ζ, ?_, ?_⟩
      · have hdiag : -(ζ ^ 2) * ζ = (-1 : k) := calc
          -(ζ ^ 2) * ζ = -(ζ * ζ ^ 2) := by ring
          _ = -1 := by rw [hprod]
        rw [hdiag]
        intro h
        apply hζ.ne_one (by decide)
        simpa only [neg_neg] using congrArg (fun a : k => -a) h
      · calc
          ζ * (-ζ) = -(ζ ^ 2) := by ring
          _ = -p := hp.symm
    · refine ⟨1, -p, ?_, one_mul _⟩
      simpa only [mul_one] using hp
  obtain ⟨u, v, huv, huvprod⟩ := hwitness

  let y : k := (u - v) / (ζ ^ 2 - ζ)
  let x : k := u + ζ * y
  have hden : ζ ^ 2 - ζ ≠ 0 := sub_ne_zero.mpr hdist.symm
  have hy : (ζ ^ 2 - ζ) * y = u - v := by
    dsimp [y]
    rw [mul_comm (ζ ^ 2 - ζ), div_mul_cancel₀ (u - v) hden]
  have hu : x - ζ * y = u := by
    dsimp [x]
    ring
  have hv : x - ζ ^ 2 * y = v := calc
    x - ζ ^ 2 * y = u - (ζ ^ 2 - ζ) * y := by dsimp [x]; ring
    _ = v := by rw [hy]; ring
  have hline : (1 : k) - ζ ^ 2 = -(ζ ^ 2) * (1 - ζ) := calc
    1 - ζ ^ 2 = ζ * ζ ^ 2 - ζ ^ 2 := by rw [hprod]
    _ = _ := by ring
  have hxy : x ≠ y := by
    intro heq
    apply huv
    calc
      v = x - ζ ^ 2 * y := hv.symm
      _ = (1 - ζ ^ 2) * y := by rw [heq]; ring
      _ = -(ζ ^ 2) * ((1 - ζ) * y) := by rw [hline, mul_assoc]
      _ = -(ζ ^ 2) * u := by rw [← hu, heq]; ring

  have hform : (x - ζ * y) * (x - ζ ^ 2 * y) = x ^ 2 + x * y + y ^ 2 := calc
    (x - ζ * y) * (x - ζ ^ 2 * y) =
        x ^ 2 - (ζ + ζ ^ 2) * (x * y) + (ζ * ζ ^ 2) * y ^ 2 := by ring
    _ = x ^ 2 + x * y + y ^ 2 := by rw [hsum, hprod]; ring
  have hfactor : x ^ 2 + x * y + y ^ 2 + p = 0 := by
    rw [← hform, hu, hv, huvprod, neg_add_cancel]
  refine ⟨x, y, hxy, sub_eq_zero.mp ?_⟩
  calc
    (x ^ 3 + p * x) - (y ^ 3 + p * y) =
        (x - y) * (x ^ 2 + x * y + y ^ 2 + p) := by ring
    _ = 0 := by rw [hfactor, mul_zero]

/-- Translation removes the quadratic term of a cubic with nonzero leading coefficient. -/
theorem not_injective_cubic (hζ : IsPrimitiveRoot ζ 3) {a : k} (ha : a ≠ 0) (b c d : k) :
    ¬ Function.Injective (fun x : k => a * x ^ 3 + b * x ^ 2 + c * x + d) := by
  have hthree : (3 : k) ≠ 0 := by simpa using (hζ.neZero').out
  let shift : k := b / (3 * a)
  let p : k := c / a - 3 * shift ^ 2
  let f (x : k) : k := a * x ^ 3 + b * x ^ 2 + c * x + d
  change ¬ Function.Injective f
  have hb : b = 3 * a * shift := by
    dsimp [shift]
    field_simp [hthree, ha] <;> ring
  have hc : c = a * (p + 3 * shift ^ 2) := by
    dsimp [p]
    field_simp [ha] <;> ring
  have hshift (x : k) : f (x - shift) = a * (x ^ 3 + p * x) + f (-shift) := by
    dsimp [f]
    rw [hb, hc]
    ring
  obtain ⟨x, y, hxy, heval⟩ := exists_depressed_cubic_collision hζ p
  intro hinj
  have heval' : f (x - shift) = f (y - shift) := by
    rw [hshift x, hshift y, heval]
  have hsub : x - shift = y - shift := hinj heval'
  apply hxy
  linear_combination hsub

end D5.S3.Algebra.FiniteRings.Telveenus.CubicCollisions

namespace D5.S3.Algebra.FiniteRings.Telveenus.OddField

open D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic (f)

variable {k : Type*} [Field k] {ζ : k}

/-- The points one unit on either side of the vertex give a quadratic collision. -/
theorem exists_quadratic_reflection_collision (h₂ : (2 : k) ≠ 0)
    {B : k} (hB : B ≠ 0) (C : k) :
    ∃ x y : k, x ≠ y ∧ B * x ^ 2 + C * x = B * y ^ 2 + C * y := by
  let center : k := -C / (2 * B)
  have hcenter : 2 * B * center + C = 0 := by
    dsimp [center]
    rw [mul_div_cancel₀ _ (mul_ne_zero h₂ hB), neg_add_cancel]
  refine ⟨center + 1, center - 1, ?_, sub_eq_zero.mp ?_⟩
  · intro h
    apply h₂
    calc
      (2 : k) = (center + 1) - (center - 1) := by ring
      _ = 0 := sub_eq_zero.mpr h
  · calc
      (B * (center + 1) ^ 2 + C * (center + 1)) -
          (B * (center - 1) ^ 2 + C * (center - 1)) =
          2 * (2 * B * center + C) := by ring
      _ = 0 := by rw [hcenter, mul_zero]

/-- Over a field with a primitive cube root of unity, a cubic with zero
constant term permutes the field exactly when it is a nonzero linear map.
The primitive root already implies that three is nonzero in the field. -/
theorem bijective_iff_affine (h₂ : (2 : k) ≠ 0) (hζ : IsPrimitiveRoot ζ 3)
    (A B C : k) : Function.Bijective (f A B C) ↔ A = 0 ∧ B = 0 ∧ C ≠ 0 := by
  constructor
  · intro h
    have hinj := h.1
    have hA : A = 0 := by
      by_contra hA
      change Function.Injective (fun x : k => A * x ^ 3 + B * x ^ 2 + C * x) at hinj
      exact CubicCollisions.not_injective_cubic hζ hA B C 0
        (by simpa only [add_zero] using hinj)
    have hB : B = 0 := by
      by_contra hB
      obtain ⟨x, y, hxy, heval⟩ := exists_quadratic_reflection_collision h₂ hB C
      have heval' : f A B C x = f A B C y := by
        simpa only [f, hA, zero_mul, zero_add] using heval
      exact hxy (hinj heval')
    refine ⟨hA, hB, ?_⟩
    intro hC
    apply (zero_ne_one : (0 : k) ≠ 1)
    apply hinj
    simp only [f, hA, hB, hC, zero_mul, zero_add]
  · rintro ⟨rfl, rfl, hC⟩
    have hmul : Function.Bijective (fun x : k => C * x) := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        exact mul_left_cancel₀ hC hxy
      · intro y
        exact ⟨y / C, mul_div_cancel₀ y hC⟩
    have hlinear : f 0 0 C = (fun x : k => C * x) := by
      funext x
      simp only [f, zero_mul, zero_add]
    rw [hlinear]
    exact hmul

/-- A square root of minus three gives a primitive cube root by the quadratic formula. -/
theorem primitive_cube_root_of_sq_eq_neg_three (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
    {t : k} (ht : t ^ 2 = -3) : IsPrimitiveRoot ((t - 1) / 2) 3 := by
  let root : k := (t - 1) / 2
  change IsPrimitiveRoot root 3
  have hquad : root ^ 2 + root + 1 = 0 := calc
    root ^ 2 + root + 1 = (t ^ 2 + 3) / (2 : k) ^ 2 := by
      dsimp [root]
      field_simp [h₂] <;> ring
    _ = 0 := by rw [ht, neg_add_cancel, zero_div]
  have hne : root ≠ 1 := by
    intro h
    apply h₃
    calc
      (3 : k) = 1 ^ 2 + 1 + 1 := by ring
      _ = 0 := by simpa only [h] using hquad
  have hcube : root ^ 3 = 1 := by
    apply sub_eq_zero.mp
    calc
      root ^ 3 - 1 = (root - 1) * (root ^ 2 + root + 1) := by ring
      _ = 0 := by rw [hquad, mul_zero]
  classical
  exact isPrimitiveRoot_of_mem_nthRootsFinset Nat.prime_three
    ((Polynomial.mem_nthRootsFinset (by decide : 0 < (3 : ℕ)) (1 : k)).2 hcube) hne

end D5.S3.Algebra.FiniteRings.Telveenus.OddField

namespace D5.S3.Algebra.FiniteRings.Telveenus.OddLocal

open D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic (f derivative)

/-- A constant coefficient translates the output of the cubic. -/
theorem bijective_add_const_iff {R : Type*} [CommRing R] (A B C D : R) :
    Function.Bijective (fun x => f A B C x + D) ↔ Function.Bijective (f A B C) :=
  (Equiv.addRight D).bijective.of_comp_iff' (f A B C)

section Reduction

variable {R k : Type*} [CommRing R] [Field k] (π : R →+* k)

/-- The residue coefficients in cubic, quadratic, linear order. -/
def coefficientTriple (A B C : R) : k × k × k :=
  (π A, π B, π C)

variable [Finite R] [IsLocalHom π] {ζ : k}

/-- A cubic over a finite ring permutes exactly when its residue is linear
with nonzero slope. A field with the identity reduction gives the case `e = 1`. -/
theorem bijective_iff_affine (hπ : Function.Surjective π)
    (h₂ : (2 : k) ≠ 0) (hζ : IsPrimitiveRoot ζ 3) (A B C : R) :
    Function.Bijective (f A B C) ↔ π A = 0 ∧ π B = 0 ∧ π C ≠ 0 := by
  constructor
  · intro h
    letI : Finite k := Finite.of_surjective π hπ
    have hres : Function.Surjective (f (π A) (π B) (π C)) := by
      intro y
      obtain ⟨z, hz⟩ := hπ y
      obtain ⟨x, hx⟩ := h.surjective z
      refine ⟨π x, ?_⟩
      simpa only [f, map_add, map_mul, map_pow] using
        (congrArg (fun w : R => π w) hx).trans hz
    exact (OddField.bijective_iff_affine h₂ hζ (π A) (π B) (π C)).mp
      (Finite.surjective_iff_bijective.mp hres)
  · rintro ⟨hA, hB, hC⟩
    letI : IsLocalRing R := π.domain_isLocalRing
    let ρ := IsLocalRing.residue R
    have hzero (z : R) : ρ z = 0 ↔ π z = 0 := by
      change IsLocalRing.residue R z = 0 ↔ π z = 0
      rw [IsLocalRing.residue_eq_zero_iff, ← IsLocalRing.ker_eq_maximalIdeal π hπ,
        RingHom.mem_ker]
    have hρA := (hzero A).mpr hA
    have hρB := (hzero B).mpr hB
    have hρC : ρ C ≠ 0 := fun hz => hC ((hzero C).mp hz)
    refine LocalCubic.bijective_of_residue_injective_of_derivative_isUnit
      A B C ?_ ?_
    · change Function.Injective (f (ρ A) (ρ B) (ρ C))
      intro x y hxy
      apply mul_left_cancel₀ hρC
      simpa only [f, hρA, hρB, zero_mul, zero_add] using hxy
    · intro x
      apply (isUnit_map_iff π _).mp
      rw [isUnit_iff_ne_zero]
      simpa only [derivative, map_add, map_mul, map_pow, map_ofNat π 3, map_ofNat π 2,
        hA, hB, mul_zero, zero_mul, zero_add] using hC

/-- The residue slope determines bijectivity for every constant coefficient. -/
theorem eval_bijective_iff_affine (hπ : Function.Surjective π)
    (h₂ : (2 : k) ≠ 0) (hζ : IsPrimitiveRoot ζ 3) (A B C D : R) :
    Function.Bijective (fun x => f A B C x + D) ↔ π A = 0 ∧ π B = 0 ∧ π C ≠ 0 :=
  (bijective_add_const_iff A B C D).trans (bijective_iff_affine π hπ h₂ hζ A B C)

/-- A complete cubic has affine residue with slope outside `{0, -1}`. -/
theorem eval_complete_iff_affine (hπ : Function.Surjective π)
    (h₂ : (2 : k) ≠ 0) (hζ : IsPrimitiveRoot ζ 3) (A B C D : R) :
    (Function.Bijective (fun x => f A B C x + D) ∧
      Function.Bijective (fun x => f A B C x + D + x)) ↔
        π A = 0 ∧ π B = 0 ∧ π C ≠ 0 ∧ π C ≠ -1 := by
  have hshift : (fun x => f A B C x + D + x) = (fun x => f A B (C + 1) x + D) := by
    funext x
    unfold f
    ring
  have hshiftSlope : π (C + 1) ≠ 0 ↔ π C ≠ -1 := by
    rw [map_add, map_one]
    constructor
    · intro h heq
      apply h
      rw [heq, neg_add_cancel]
    · intro h heq
      exact h (add_right_cancel (heq.trans (neg_add_cancel (1 : k)).symm))
  rw [hshift, eval_bijective_iff_affine π hπ h₂ hζ A B C D,
    eval_bijective_iff_affine π hπ h₂ hζ A B (C + 1) D, hshiftSlope]
  constructor
  · rintro ⟨⟨hA, hB, hC⟩, ⟨_, _, hC'⟩⟩
    exact ⟨hA, hB, hC, hC'⟩
  · rintro ⟨hA, hB, hC, hC'⟩
    exact ⟨⟨hA, hB, hC⟩, ⟨hA, hB, hC'⟩⟩

end Reduction

section Filters

variable (k : Type*) [Field k] [Fintype k] [DecidableEq k]

/-- Affine residue triples with nonzero slope. -/
def permTriples : Finset (k × k × k) :=
  Finset.univ.filter fun t => t.1 = 0 ∧ t.2.1 = 0 ∧ t.2.2 ≠ 0

/-- Affine residue triples with slope outside `{0, -1}`. -/
def completeTriples : Finset (k × k × k) :=
  (permTriples k).filter fun t => t.2.2 ≠ -1

variable {k}

@[simp] theorem mem_permTriples (t : k × k × k) :
    t ∈ permTriples k ↔ t.1 = 0 ∧ t.2.1 = 0 ∧ t.2.2 ≠ 0 := by
  simp only [permTriples, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem mem_completeTriples (t : k × k × k) :
    t ∈ completeTriples k ↔ t.1 = 0 ∧ t.2.1 = 0 ∧ t.2.2 ≠ 0 ∧ t.2.2 ≠ -1 := by
  simp only [completeTriples, Finset.mem_filter, mem_permTriples, and_assoc]

variable {R : Type*} [CommRing R] [Finite R] (π : R →+* k) [IsLocalHom π] {ζ : k}

theorem eval_bijective_iff_mem_permTriples (hπ : Function.Surjective π)
    (h₂ : (2 : k) ≠ 0) (hζ : IsPrimitiveRoot ζ 3) (A B C D : R) :
    Function.Bijective (fun x => f A B C x + D) ↔
      coefficientTriple π A B C ∈ permTriples k := by
  rw [mem_permTriples]
  exact eval_bijective_iff_affine π hπ h₂ hζ A B C D

theorem eval_complete_iff_mem_completeTriples (hπ : Function.Surjective π)
    (h₂ : (2 : k) ≠ 0) (hζ : IsPrimitiveRoot ζ 3) (A B C D : R) :
    (Function.Bijective (fun x => f A B C x + D) ∧
      Function.Bijective (fun x => f A B C x + D + x)) ↔
        coefficientTriple π A B C ∈ completeTriples k := by
  rw [mem_completeTriples]
  exact eval_complete_iff_affine π hπ h₂ hζ A B C D

end Filters

end D5.S3.Algebra.FiniteRings.Telveenus.OddLocal

namespace D5.S3.Algebra.FiniteRings.Telveenus.OddLocal

open D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic (f)
open D5.S3.Algebra.FiniteRings.Telveenus.Fibers (card_triple_lifts card_zero_first_triple_lifts)

section ResidueCounts

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

private theorem card_affineTriples (T : Finset (k × k × k)) (slopes : Finset k)
    (h : ∀ t : k × k × k, t ∈ T ↔ t.1 = 0 ∧ t.2.1 = 0 ∧ t.2.2 ∈ slopes) :
    T.card = slopes.card := by
  let e : k ↪ k × k × k :=
    ⟨fun c => (0, 0, c), fun _ _ heq => congrArg (fun t : k × k × k => t.2.2) heq⟩
  have hmap : T = slopes.map e := by
    apply Finset.ext
    intro t
    rw [h t, Finset.mem_map]
    constructor
    · rcases t with ⟨a, b, c⟩
      rintro ⟨ha, hb, hc⟩
      change a = 0 at ha
      change b = 0 at hb
      subst a
      subst b
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨rfl, rfl, hc⟩
  rw [hmap, Finset.card_map]

private theorem card_permTriples : (permTriples k).card = Nat.card k - 1 := by
  calc
    _ = ((Finset.univ : Finset k).erase 0).card := by
      apply card_affineTriples
      intro t
      simp only [mem_permTriples, Finset.mem_erase, Finset.mem_univ, and_true]
    _ = _ := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : k)), Finset.card_univ,
        Nat.card_eq_fintype_card]

private theorem card_completeTriples : (completeTriples k).card = Nat.card k - 2 := by
  have hneg : (-1 : k) ∈ (Finset.univ : Finset k).erase 0 :=
    Finset.mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩
  calc
    _ = (((Finset.univ : Finset k).erase 0).erase (-1)).card := by
      apply card_affineTriples
      intro t
      simp only [mem_completeTriples, Finset.mem_erase, Finset.mem_univ, and_true]
      rw [show (t.2.2 ≠ (-1 : k) ∧ t.2.2 ≠ 0) ↔
        (t.2.2 ≠ 0 ∧ t.2.2 ≠ (-1 : k)) from and_comm]
    _ = _ := by
      rw [Finset.card_erase_of_mem hneg, Finset.card_erase_of_mem (Finset.mem_univ (0 : k)),
        Finset.card_univ, Nat.card_eq_fintype_card, Nat.sub_sub]

end ResidueCounts

variable {R k : Type*} [CommRing R] [Field k]

/-- A predicate determined by the first three coefficients leaves the constant free. -/
private theorem card_with_constant
    (P : R × R × R → Prop) {Q : R × R × R × R → Prop}
    (h : ∀ a, Q a ↔ P (a.1, a.2.1, a.2.2.1)) :
    Nat.card (Subtype Q) = Nat.card R * Nat.card (Subtype P) := by
  let e : Subtype Q ≃ R × Subtype P := {
    toFun a := (a.val.2.2.2, ⟨(a.val.1, a.val.2.1, a.val.2.2.1), (h a.val).mp a.property⟩)
    invFun x := ⟨(x.2.val.1, x.2.val.2.1, x.2.val.2.2, x.1), (h _).mpr x.2.property⟩
    left_inv := by
      rintro ⟨⟨A, B, C, D⟩, _⟩
      rfl
    right_inv := by
      rintro ⟨D, ⟨⟨A, B, C⟩, _⟩⟩
      rfl }
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

variable (π : R →+* k)

private theorem card_additive_ker :
    Nat.card π.toAddMonoidHom.ker = Nat.card (RingHom.ker π) := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
  change z ∈ π.toAddMonoidHom.ker ↔ z ∈ RingHom.ker π
  exact (AddMonoidHom.mem_ker (f := π.toAddMonoidHom)).trans (RingHom.mem_ker (f := π)).symm

variable [Finite R]

private theorem card_of_residue (hπ : Function.Surjective π)
    (T : Finset (k × k × k)) (Q : R × R × R × R → Prop)
    (h : ∀ a, Q a ↔ coefficientTriple π a.1 a.2.1 a.2.2.1 ∈ T) :
    Nat.card (Subtype Q) = (Nat.card (RingHom.ker π)) ^ 3 * Nat.card R * T.card := by
  letI : Fintype R := Fintype.ofFinite R
  have hsurj : Function.Surjective π.toAddMonoidHom := hπ
  have hcard := card_triple_lifts π.toAddMonoidHom hsurj T
  with_unfolding_all
    change Nat.card {t : R × R × R // coefficientTriple π t.1 t.2.1 t.2.2 ∈ T} =
      T.card * (Nat.card π.toAddMonoidHom.ker) ^ 3 at hcard
  rw [card_with_constant (fun t => coefficientTriple π t.1 t.2.1 t.2.2 ∈ T) h,
    hcard, card_additive_ker π]
  ac_rfl

private theorem card_zero_leading_of_residue [DecidableEq k] (hπ : Function.Surjective π)
    (T : Finset (k × k × k)) (hzero : ∀ t ∈ T, t.1 = 0)
    (Q : R × R × R × R → Prop)
    (h : ∀ a, Q a ↔ coefficientTriple π a.1 a.2.1 a.2.2.1 ∈ T ∧ a.1 = 0) :
    Nat.card (Subtype Q) = (Nat.card (RingHom.ker π)) ^ 2 * Nat.card R * T.card := by
  letI : Fintype R := Fintype.ofFinite R
  have hsurj : Function.Surjective π.toAddMonoidHom := hπ
  have hcard := card_zero_first_triple_lifts π.toAddMonoidHom hsurj T
  with_unfolding_all
    change Nat.card {t : R × R × R // coefficientTriple π t.1 t.2.1 t.2.2 ∈ T ∧ t.1 = 0} =
      (T.filter fun t => t.1 = 0).card * (Nat.card π.toAddMonoidHom.ker) ^ 2 at hcard
  rw [card_with_constant (fun t => coefficientTriple π t.1 t.2.1 t.2.2 ∈ T ∧ t.1 = 0) h,
    hcard, Finset.filter_eq_self.mpr hzero, card_additive_ker π]
  ac_rfl

variable [IsLocalHom π] {ζ : k}

/-- Count permutation coefficient tuples `(A, B, C, D)` of degree at most three. -/
theorem perm_card (hπ : Function.Surjective π) (h₂ : (2 : k) ≠ 0)
    (hζ : IsPrimitiveRoot ζ 3) :
    Nat.card {a : R × R × R × R //
      Function.Bijective (fun x => f a.1 a.2.1 a.2.2.1 x + a.2.2.2)} =
      (Nat.card (RingHom.ker π)) ^ 3 * Nat.card R * (Nat.card k - 1) := by
  classical
  letI : Finite k := Finite.of_surjective π hπ
  letI : Fintype k := Fintype.ofFinite k
  rw [← card_permTriples (k := k)]
  exact card_of_residue π hπ (permTriples k) _
    (fun a => eval_bijective_iff_mem_permTriples π hπ h₂ hζ a.1 a.2.1 a.2.2.1 a.2.2.2)

/-- Count permutation tuples whose cubic coefficient is zero in the ring. -/
theorem perm_zero_leading_card (hπ : Function.Surjective π) (h₂ : (2 : k) ≠ 0)
    (hζ : IsPrimitiveRoot ζ 3) :
    Nat.card {a : R × R × R × R // a.1 = 0 ∧
      Function.Bijective (fun x => f a.1 a.2.1 a.2.2.1 x + a.2.2.2)} =
      (Nat.card (RingHom.ker π)) ^ 2 * Nat.card R * (Nat.card k - 1) := by
  classical
  letI : Finite k := Finite.of_surjective π hπ
  letI : Fintype k := Fintype.ofFinite k
  rw [← card_permTriples (k := k)]
  refine card_zero_leading_of_residue π hπ (permTriples k)
    (fun t ht => ((mem_permTriples t).mp ht).1) _ ?_
  intro a
  rw [eval_bijective_iff_mem_permTriples π hπ h₂ hζ]
  exact and_comm

/-- Count complete coefficient tuples `(A, B, C, D)` of degree at most three. -/
theorem complete_card (hπ : Function.Surjective π) (h₂ : (2 : k) ≠ 0)
    (hζ : IsPrimitiveRoot ζ 3) :
    Nat.card {a : R × R × R × R //
      Function.Bijective (fun x => f a.1 a.2.1 a.2.2.1 x + a.2.2.2) ∧
        Function.Bijective (fun x => f a.1 a.2.1 a.2.2.1 x + a.2.2.2 + x)} =
      (Nat.card (RingHom.ker π)) ^ 3 * Nat.card R * (Nat.card k - 2) := by
  classical
  letI : Finite k := Finite.of_surjective π hπ
  letI : Fintype k := Fintype.ofFinite k
  rw [← card_completeTriples (k := k)]
  exact card_of_residue π hπ (completeTriples k) _
    (fun a => eval_complete_iff_mem_completeTriples π hπ h₂ hζ a.1 a.2.1 a.2.2.1 a.2.2.2)

/-- Count complete tuples whose cubic coefficient is zero in the ring. -/
theorem complete_zero_leading_card (hπ : Function.Surjective π) (h₂ : (2 : k) ≠ 0)
    (hζ : IsPrimitiveRoot ζ 3) :
    Nat.card {a : R × R × R × R // a.1 = 0 ∧
      Function.Bijective (fun x => f a.1 a.2.1 a.2.2.1 x + a.2.2.2) ∧
        Function.Bijective (fun x => f a.1 a.2.1 a.2.2.1 x + a.2.2.2 + x)} =
      (Nat.card (RingHom.ker π)) ^ 2 * Nat.card R * (Nat.card k - 2) := by
  classical
  letI : Finite k := Finite.of_surjective π hπ
  letI : Fintype k := Fintype.ofFinite k
  rw [← card_completeTriples (k := k)]
  refine card_zero_leading_of_residue π hπ (completeTriples k)
    (fun t ht => ((mem_completeTriples t).mp ht).1) _ ?_
  intro a
  rw [eval_complete_iff_mem_completeTriples π hπ h₂ hζ]
  exact and_comm

end D5.S3.Algebra.FiniteRings.Telveenus.OddLocal

namespace D5.S3.Algebra.FiniteRings.Telveenus.Inert

open D5.S3.Algebra.FiniteRings.Telveenus.Reduction

variable {p e : ℕ}

/-- The quadratic generator gives the primitive cube root `(ω - 1) / 2` in the inert field. -/
theorem inert_residue_root [Fact p.Prime] [Fact (¬ IsSquare (-3 : ZMod p))]
    (hp : 3 < p) :
    (2 : Quadratic.S p) ≠ 0 ∧
      IsPrimitiveRoot (((QuadraticAlgebra.omega : Quadratic.S p) - 1) / 2) 3 := by
  let ι := algebraMap (ZMod p) (Quadratic.S p)
  have hι : Function.Injective ι := QuadraticAlgebra.algebraMap_injective
  have cast_ne_zero (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : Quadratic.S p) ≠ 0 := by
    intro hz
    have hcast : ι (n : ZMod p) = ι 0 := by
      simpa only [map_natCast, map_zero] using hz
    exact (Nat.not_le_of_lt hnp)
      (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp (hι hcast)))
  have h₂ : (2 : Quadratic.S p) ≠ 0 := cast_ne_zero 2 (by decide) (lt_trans (by decide : 2 < 3) hp)
  have h₃ : (3 : Quadratic.S p) ≠ 0 := cast_ne_zero 3 (by decide) hp
  have hω : (QuadraticAlgebra.omega : Quadratic.S p) ^ 2 = -3 := by
    simp only [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap,
      map_zero, zero_mul, add_zero, map_neg, map_ofNat]
  exact ⟨h₂, OddField.primitive_cube_root_of_sq_eq_neg_three h₂ h₃ hω⟩

/-- The kernel counts the lifts of a fixed residue for one quadratic coefficient. -/
theorem quadReduction_ker_card [NeZero p] (he : 0 < e) :
    Nat.card (RingHom.ker (quadReduction p e he)) = (p ^ (e - 1)) ^ 2 := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero e (NeZero.ne p)⟩
  let π := quadReduction p e he
  let reduction : Quadratic.S (p ^ e) →+ Quadratic.S p := π.toAddMonoidHom
  have hsurj : Function.Surjective reduction := quadReduction_surjective p e he
  have hker : Nat.card reduction.ker = Nat.card (RingHom.ker π) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
    change z ∈ π.toAddMonoidHom.ker ↔ z ∈ RingHom.ker π
    exact (AddMonoidHom.mem_ker (f := π.toAddMonoidHom)).trans
      (RingHom.mem_ker (f := π)).symm
  have hcard := AddSubgroup.card_ker_mul_card_of_surjective (f := reduction) hsurj
  rw [hker, Quadratic.card p, Quadratic.card (p ^ e)] at hcard
  have hpow : p ^ e = p ^ (e - 1) * p := by
    calc
      p ^ e = p ^ (e - 1 + 1) :=
        congrArg (fun n : ℕ => p ^ n) (Nat.sub_add_cancel (Nat.succ_le_of_lt he)).symm
      _ = _ := pow_succ _ _
  apply mul_right_cancel₀ (pow_ne_zero 2 (NeZero.ne p))
  calc
    Nat.card (RingHom.ker π) * p ^ 2 = (p ^ e) ^ 2 := hcard
    _ = (p ^ (e - 1)) ^ 2 * p ^ 2 := by rw [hpow, mul_pow]

end D5.S3.Algebra.FiniteRings.Telveenus.Inert

namespace D5.S3.Algebra.FiniteRings.Telveenus.Split

open D5.S3.Algebra.FiniteRings.Telveenus.Reduction

private theorem isUnit_two_mul_of_residue_root (p e : ℕ) [Fact p.Prime]
    (hp : 3 < p) (he : 0 < e) (s : ZMod (p ^ e))
    (hs : (coefficientReduction p e he s) ^ 2 = -3) : IsUnit (2 * s) := by
  letI : NeZero p := ⟨(Nat.zero_lt_of_lt hp).ne'⟩
  let ρ := coefficientReduction p e he
  letI : IsLocalHom ρ := coefficientReduction_isLocalHom p e he
  have cast_ne_zero (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_le_of_lt hnp) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp h))
  have htwo : (2 : ZMod p) ≠ 0 :=
    cast_ne_zero 2 (by decide) (lt_trans (by decide : 2 < 3) hp)
  have hthree : (3 : ZMod p) ≠ 0 := cast_ne_zero 3 (by decide) hp
  have hs_ne : ρ s ≠ 0 := by
    intro hzero
    apply hthree
    change ρ s ^ 2 = -3 at hs
    simpa [hzero] using hs.symm
  apply (isUnit_map_iff ρ (2 * s)).mp
  rw [map_mul, map_ofNat]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero htwo hs_ne)

/-- Lift the specified root modulo `p` to a root modulo `p ^ e`. -/
theorem exists_lift_neg_three_sq (p e : ℕ) [Fact p.Prime]
    (hp : 3 < p) (he : 0 < e) (s₀ : ZMod p) (hs₀ : s₀ ^ 2 = -3) :
    ∃ s : ZMod (p ^ e), coefficientReduction p e he s = s₀ ∧ s ^ 2 = -3 := by
  letI : NeZero p := ⟨(Nat.zero_lt_of_lt hp).ne'⟩
  let ρ := coefficientReduction p e he
  let I := RingHom.ker ρ
  have lifts : ∀ n : ℕ, ∃ s : ZMod (p ^ e), ρ s = s₀ ∧ s ^ 2 + 3 ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨s, hs⟩ := coefficientReduction_surjective p e he s₀
      change ρ s = s₀ at hs
      refine ⟨s, hs, ?_⟩
      change s ^ 2 + 3 ∈ (RingHom.ker ρ) ^ (1 : ℕ)
      rw [pow_one, RingHom.mem_ker, map_add, map_pow, map_ofNat, hs, hs₀, neg_add_cancel]
    | succ n ih =>
      obtain ⟨s, hs, herr⟩ := ih
      have hunit : IsUnit (2 * s) := by
        apply isUnit_two_mul_of_residue_root p e hp he s
        change (ρ s) ^ 2 = -3
        rw [hs, hs₀]
      let correction := (s ^ 2 + 3) * Ring.inverse (2 * s)
      have hcorrection : correction ∈ I ^ (n + 1) :=
        Ideal.mul_mem_right _ _ herr
      have hcorrection_mem : correction ∈ I :=
        (Ideal.pow_le_self (I := I) (Nat.succ_ne_zero n)) hcorrection
      have hcorrection_zero : ρ correction = 0 :=
        RingHom.mem_ker.mp hcorrection_mem
      have hcancel : correction * (2 * s) = s ^ 2 + 3 := by
        dsimp only [correction]
        rw [mul_assoc, Ring.inverse_mul_cancel _ hunit, mul_one]
      have herror : (s - correction) ^ 2 + 3 = correction ^ 2 := by
        linear_combination -hcancel
      refine ⟨s - correction, ?_, ?_⟩
      · rw [map_sub, hs, hcorrection_zero, sub_zero]
      · change (s - correction) ^ 2 + 3 ∈ I ^ ((n + 1) + 1)
        rw [herror, pow_two, pow_succ I (n + 1)]
        exact Ideal.mul_mem_mul hcorrection hcorrection_mem
  have he' : 1 ≤ e := he
  have hnil : I ^ e = ⊥ := coefficientReduction_ker_pow p e he
  obtain ⟨s, hs, herr⟩ := lifts (e - 1)
  rw [Nat.sub_add_cancel he', hnil, Submodule.mem_bot] at herr
  refine ⟨s, hs, ?_⟩
  linear_combination herr

/-- Evaluate the quadratic algebra at `s` and `-s`. -/
noncomputable def quadSplitEquiv (p e : ℕ) [Fact p.Prime]
    (hp : 3 < p) (he : 0 < e) (s : ZMod (p ^ e)) (hs : s ^ 2 = -3) :
    Quadratic.S (p ^ e) ≃+* ZMod (p ^ e) × ZMod (p ^ e) := by
  let R := ZMod (p ^ e)
  have hres : (coefficientReduction p e he s) ^ 2 = -3 := by
    simpa only [map_pow, map_neg, map_ofNat] using
      congrArg (coefficientReduction p e he) hs
  have hunit := isUnit_two_mul_of_residue_root p e hp he s hres
  let t : R := Ring.inverse (2 * s)
  have ht : (2 * s) * t = 1 := Ring.mul_inverse_cancel _ hunit
  let eval (r : R) (hr : r ^ 2 = -3) : Quadratic.S (p ^ e) →+* R :=
    (QuadraticAlgebra.lift (a := (-3 : R)) (b := (0 : R)) (A := R) ⟨r, by
      change r * r = (-3 : R) * 1 + 0 * r
      simpa only [mul_one, zero_mul, add_zero, pow_two] using hr⟩).toRingHom
  have hneg : (-s) ^ 2 = -3 := by simpa only [neg_sq] using hs
  let f := (eval s hs).prod (eval (-s) hneg)
  have hf (z : Quadratic.S (p ^ e)) : f z = (z.re + z.im * s, z.re - z.im * s) := by
    change (z.re * 1 + z.im * s, z.re * 1 + z.im * (-s)) = _
    simp [sub_eq_add_neg]
  let g (x : R × R) : Quadratic.S (p ^ e) :=
    ⟨s * t * (x.1 + x.2), t * (x.1 - x.2)⟩
  refine
    { toFun := f
      invFun := g
      left_inv := ?_
      right_inv := ?_
      map_mul' := map_mul f
      map_add' := map_add f }
  · intro z
    change g (f z) = z
    rw [hf]
    apply QuadraticAlgebra.ext
    · change s * t * ((z.re + z.im * s) + (z.re - z.im * s)) = z.re
      linear_combination z.re * ht
    · change t * ((z.re + z.im * s) - (z.re - z.im * s)) = z.im
      linear_combination z.im * ht
  · intro x
    change f (g x) = x
    rw [hf]
    apply Prod.ext
    · change s * t * (x.1 + x.2) + t * (x.1 - x.2) * s = x.1
      linear_combination x.1 * ht
    · change s * t * (x.1 + x.2) - t * (x.1 - x.2) * s = x.2
      linear_combination x.2 * ht

end D5.S3.Algebra.FiniteRings.Telveenus.Split

namespace D5.S3.Algebra.FiniteRings.Telveenus.Split

open D5.S3.Algebra.FiniteRings.Telveenus.Reduction

variable {p e : ℕ}

/-- The two signs of a residue root of minus three give primitive cube roots. -/
theorem split_residue_roots [Fact p.Prime] (hp : 3 < p) {s₀ : ZMod p} (hs₀ : s₀ ^ 2 = -3) :
    (2 : ZMod p) ≠ 0 ∧
      IsPrimitiveRoot ((s₀ - 1) / 2) 3 ∧ IsPrimitiveRoot ((-s₀ - 1) / 2) 3 := by
  have cast_ne_zero (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_le_of_lt hnp) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp h))
  have h₂ : (2 : ZMod p) ≠ 0 := cast_ne_zero 2 (by decide) (lt_trans (by decide : 2 < 3) hp)
  have h₃ : (3 : ZMod p) ≠ 0 := cast_ne_zero 3 (by decide) hp
  have hneg : (-s₀) ^ 2 = -3 := by simpa only [neg_sq] using hs₀
  exact ⟨h₂, OddField.primitive_cube_root_of_sq_eq_neg_three h₂ h₃ hs₀,
    OddField.primitive_cube_root_of_sq_eq_neg_three h₂ h₃ hneg⟩

/-- The lifted split equivalence reduces to evaluation at the specified roots
modulo the prime, in the same order. -/
theorem exists_splitEquiv [Fact p.Prime] (hp : 3 < p) (he : 0 < e)
    {s₀ : ZMod p} (hs₀ : s₀ ^ 2 = -3) :
    ∃ s : ZMod (p ^ e), coefficientReduction p e he s = s₀ ∧ s ^ 2 = -3 ∧
      ∃ E : Quadratic.S (p ^ e) ≃+* ZMod (p ^ e) × ZMod (p ^ e),
        (∀ z : Quadratic.S (p ^ e), E z = (z.re + z.im * s, z.re - z.im * s)) ∧
        ∀ z : Quadratic.S (p ^ e),
          let ρ := coefficientReduction p e he
          let z₀ := quadReduction p e he z
          (ρ.prodMap ρ) (E z) = (z₀.re + z₀.im * s₀, z₀.re - z₀.im * s₀) := by
  obtain ⟨s, hred, hs⟩ := exists_lift_neg_three_sq p e hp he s₀ hs₀
  let E := quadSplitEquiv p e hp he s hs
  have hEval (z : Quadratic.S (p ^ e)) : E z = (z.re + z.im * s, z.re - z.im * s) := by
    change (z.re * 1 + z.im * s, z.re * 1 + z.im * (-s)) = _
    simp only [mul_one, sub_eq_add_neg, mul_neg]
  refine ⟨s, hred, hs, E, hEval, ?_⟩
  intro z
  let ρ := coefficientReduction p e he
  let z₀ := quadReduction p e he z
  change (ρ.prodMap ρ) (E z) = _
  rw [hEval]
  change (ρ (z.re + z.im * s), ρ (z.re - z.im * s)) =
    (z₀.re + z₀.im * s₀, z₀.re - z₀.im * s₀)
  simp only [ρ, map_add, map_mul, map_sub, z₀, quadReduction_re, quadReduction_im, hred]

end D5.S3.Algebra.FiniteRings.Telveenus.Split

namespace D5.S3.Algebra.FiniteRings.Telveenus.Unramified

open D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic (f)
open D5.S3.Algebra.FiniteRings.Telveenus.Reduction
open D5.S3.Algebra.FiniteRings.Telveenus.Inert (inert_residue_root quadReduction_ker_card)
open D5.S3.Algebra.FiniteRings.Telveenus.Split (split_residue_roots exists_splitEquiv)

variable {p e : ℕ}

private abbrev CubicTuple (R : Type*) := R × R × R × R

private abbrev evalTuple {R : Type*} [CommRing R] (q : CubicTuple R) (x : R) : R :=
  f q.1 q.2.1 q.2.2.1 x + q.2.2.2

private abbrev Permutes {R : Type*} [CommRing R] (q : CubicTuple R) : Prop :=
  Function.Bijective (evalTuple q)

private abbrev PermutesWithId {R : Type*} [CommRing R] (q : CubicTuple R) : Prop :=
  Function.Bijective (fun x => evalTuple q x + x)

private abbrev Complete {R : Type*} [CommRing R] (q : CubicTuple R) : Prop :=
  Permutes q ∧ PermutesWithId q

section Inert

local instance quadPrimePowerFinite (p e : ℕ) [Fact p.Prime] : Finite (Quadratic.S (p ^ e)) := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero e (Fact.out : p.Prime).ne_zero⟩
  exact Finite.of_equiv _ (QuadraticAlgebra.equivProd (-3 : ZMod (p ^ e)) 0).symm

theorem inert_perm_card [Fact p.Prime] [Fact (¬ IsSquare (-3 : ZMod p))]
    (hp : 3 < p) (he : 0 < e) :
    Nat.card {q : Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) //
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2)} =
      ((p ^ (e - 1)) ^ 2) ^ 3 * (p ^ e) ^ 2 * (p ^ 2 - 1) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : NeZero (p ^ e) := ⟨pow_ne_zero e (NeZero.ne p)⟩
  letI : IsLocalHom (quadReduction p e he) := quadReduction_isLocalHom p e he
  obtain ⟨h₂, hζ⟩ := inert_residue_root hp
  simpa only [quadReduction_ker_card (p := p) he, Quadratic.card (p ^ e), Quadratic.card p] using
    OddLocal.perm_card (quadReduction p e he)
      (quadReduction_surjective p e he) h₂ hζ

theorem inert_perm_zero_leading_card [Fact p.Prime] [Fact (¬ IsSquare (-3 : ZMod p))]
    (hp : 3 < p) (he : 0 < e) :
    Nat.card {q : Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) //
      q.1 = 0 ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2)} =
      ((p ^ (e - 1)) ^ 2) ^ 2 * (p ^ e) ^ 2 * (p ^ 2 - 1) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : NeZero (p ^ e) := ⟨pow_ne_zero e (NeZero.ne p)⟩
  letI : IsLocalHom (quadReduction p e he) := quadReduction_isLocalHom p e he
  obtain ⟨h₂, hζ⟩ := inert_residue_root hp
  simpa only [quadReduction_ker_card (p := p) he, Quadratic.card (p ^ e), Quadratic.card p] using
    OddLocal.perm_zero_leading_card (quadReduction p e he)
      (quadReduction_surjective p e he) h₂ hζ

theorem inert_complete_card [Fact p.Prime] [Fact (¬ IsSquare (-3 : ZMod p))]
    (hp : 3 < p) (he : 0 < e) :
    Nat.card {q : Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) //
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2) ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2 + x)} =
      ((p ^ (e - 1)) ^ 2) ^ 3 * (p ^ e) ^ 2 * (p ^ 2 - 2) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : NeZero (p ^ e) := ⟨pow_ne_zero e (NeZero.ne p)⟩
  letI : IsLocalHom (quadReduction p e he) := quadReduction_isLocalHom p e he
  obtain ⟨h₂, hζ⟩ := inert_residue_root hp
  simpa only [quadReduction_ker_card (p := p) he, Quadratic.card (p ^ e), Quadratic.card p] using
    OddLocal.complete_card (quadReduction p e he)
      (quadReduction_surjective p e he) h₂ hζ

theorem inert_complete_zero_leading_card [Fact p.Prime] [Fact (¬ IsSquare (-3 : ZMod p))]
    (hp : 3 < p) (he : 0 < e) :
    Nat.card {q : Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) //
      q.1 = 0 ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2) ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2 + x)} =
      ((p ^ (e - 1)) ^ 2) ^ 2 * (p ^ e) ^ 2 * (p ^ 2 - 2) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : NeZero (p ^ e) := ⟨pow_ne_zero e (NeZero.ne p)⟩
  letI : IsLocalHom (quadReduction p e he) := quadReduction_isLocalHom p e he
  obtain ⟨h₂, hζ⟩ := inert_residue_root hp
  simpa only [quadReduction_ker_card (p := p) he, Quadratic.card (p ^ e), Quadratic.card p] using
    OddLocal.complete_zero_leading_card (quadReduction p e he)
      (quadReduction_surjective p e he) h₂ hζ

end Inert

section Split

private theorem coefficientReduction_ker_card [Fact p.Prime] (he : 0 < e) :
    Nat.card (RingHom.ker (coefficientReduction p e he)) = p ^ (e - 1) := by
  let ρ := coefficientReduction p e he
  let reduction : ZMod (p ^ e) →+ ZMod p := ρ.toAddMonoidHom
  have hsurj : Function.Surjective reduction := coefficientReduction_surjective p e he
  have hker : Nat.card reduction.ker = Nat.card (RingHom.ker ρ) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
    change z ∈ ρ.toAddMonoidHom.ker ↔ z ∈ RingHom.ker ρ
    exact (AddMonoidHom.mem_ker (f := ρ.toAddMonoidHom)).trans
      (RingHom.mem_ker (f := ρ)).symm
  have hcard := AddSubgroup.card_ker_mul_card_of_surjective (f := reduction) hsurj
  rw [hker, Nat.card_zmod p, Nat.card_zmod (p ^ e)] at hcard
  apply mul_right_cancel₀ (Fact.out : p.Prime).ne_zero
  calc
    Nat.card (RingHom.ker ρ) * p = p ^ e := hcard
    _ = p ^ (e - 1 + 1) := by rw [Nat.sub_add_cancel (Nat.succ_le_of_lt he)]
    _ = p ^ (e - 1) * p := pow_succ _ _

private theorem scalar_cards [Fact p.Prime] (he : 0 < e) (h₂ : (2 : ZMod p) ≠ 0)
    {ζ : ZMod p} (hζ : IsPrimitiveRoot ζ 3) :
    Nat.card {q : CubicTuple (ZMod (p ^ e)) // Permutes q} =
        (p ^ (e - 1)) ^ 3 * p ^ e * (p - 1) ∧
    Nat.card {q : CubicTuple (ZMod (p ^ e)) // q.1 = 0 ∧ Permutes q} =
        (p ^ (e - 1)) ^ 2 * p ^ e * (p - 1) ∧
    Nat.card {q : CubicTuple (ZMod (p ^ e)) // Complete q} =
        (p ^ (e - 1)) ^ 3 * p ^ e * (p - 2) ∧
    Nat.card {q : CubicTuple (ZMod (p ^ e)) // q.1 = 0 ∧ Complete q} =
        (p ^ (e - 1)) ^ 2 * p ^ e * (p - 2) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : NeZero (p ^ e) := ⟨pow_ne_zero e (NeZero.ne p)⟩
  let ρ := coefficientReduction p e he
  letI : IsLocalHom ρ := coefficientReduction_isLocalHom p e he
  have hρ : Function.Surjective ρ := coefficientReduction_surjective p e he
  have hker := coefficientReduction_ker_card (p := p) he
  exact ⟨by simpa only [ρ, hker, Nat.card_zmod] using
      OddLocal.perm_card ρ hρ h₂ hζ,
    by simpa only [ρ, hker, Nat.card_zmod] using
      OddLocal.perm_zero_leading_card ρ hρ h₂ hζ,
    by simpa only [ρ, hker, Nat.card_zmod] using
      OddLocal.complete_card ρ hρ h₂ hζ,
    by simpa only [ρ, hker, Nat.card_zmod] using
      OddLocal.complete_zero_leading_card ρ hρ h₂ hζ⟩

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Apply the ring equivalence to each coefficient and group the two scalar tuples. -/
private def splitTuples (E : R ≃+* S × S) : CubicTuple R ≃ CubicTuple S × CubicTuple S :=
  let coeff := E.toEquiv
  let pair := (coeff.prodCongr coeff).trans (Equiv.prodProdProdComm S S S S)
  let triple := (coeff.prodCongr pair).trans (Equiv.prodProdProdComm S S (S × S) (S × S))
  (coeff.prodCongr triple).trans (Equiv.prodProdProdComm S S (S × S × S) (S × S × S))

private abbrev mapTuple (φ : R →+* S) (q : CubicTuple R) : CubicTuple S :=
  (φ q.1, φ q.2.1, φ q.2.2.1, φ q.2.2.2)

private theorem map_evalTuple (φ : R →+* S) (q : CubicTuple R) (x : R) :
    φ (evalTuple q x) = evalTuple (mapTuple φ q) (φ x) := by
  simp only [evalTuple, mapTuple, f, map_add, map_mul, map_pow]

private theorem bijective_split_iff (E : R ≃+* S × S)
    {g : R → R} {left right : S → S}
    (h : ∀ x, E (g x) = (left (E x).1, right (E x).2)) :
    Function.Bijective g ↔ Function.Bijective left ∧ Function.Bijective right := by
  have hcomm : E.toEquiv ∘ g = Prod.map left right ∘ E.toEquiv := funext h
  rw [← Equiv.comp_bijective g E.toEquiv, hcomm, Equiv.bijective_comp, Prod.map_bijective]

private theorem split_permutes_iff (E : R ≃+* S × S) (q : CubicTuple R) :
    Permutes q ↔ Permutes (splitTuples E q).1 ∧ Permutes (splitTuples E q).2 := by
  apply bijective_split_iff E
  intro x
  exact Prod.ext (map_evalTuple ((RingHom.fst S S).comp E.toRingHom) q x)
    (map_evalTuple ((RingHom.snd S S).comp E.toRingHom) q x)

private theorem split_complete_iff (E : R ≃+* S × S) (q : CubicTuple R) :
    Complete q ↔ Complete (splitTuples E q).1 ∧ Complete (splitTuples E q).2 := by
  have hplus :
      PermutesWithId q ↔
        PermutesWithId (splitTuples E q).1 ∧ PermutesWithId (splitTuples E q).2 := by
    have hmap (φ : R →+* S) (x : R) :
        φ (evalTuple q x + x) = evalTuple (mapTuple φ q) (φ x) + φ x := by
      rw [map_add, map_evalTuple]
    apply bijective_split_iff E
    intro x
    exact Prod.ext (hmap ((RingHom.fst S S).comp E.toRingHom) x)
      (hmap ((RingHom.snd S S).comp E.toRingHom) x)
  exact ((split_permutes_iff E q).and hplus).trans and_and_and_comm

/-- The leading coefficient vanishes in the quadratic ring exactly when it
vanishes in both scalar factors. -/
private theorem split_zero_leading_iff (E : R ≃+* S × S) (q : CubicTuple R) :
    q.1 = 0 ↔ (splitTuples E q).1.1 = 0 ∧ (splitTuples E q).2.1 = 0 := by
  change q.1 = 0 ↔ (E q.1).1 = 0 ∧ (E q.1).2 = 0
  constructor
  · intro h
    have hz : E q.1 = 0 := (congrArg E h).trans (map_zero E)
    exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  · rintro ⟨hl, hr⟩
    exact E.injective ((Prod.ext hl hr).trans (map_zero E).symm)

private theorem card_split (E : R ≃+* S × S)
    {P : CubicTuple R → Prop} {Q : CubicTuple S → Prop}
    (h : ∀ q, P q ↔ Q (splitTuples E q).1 ∧ Q (splitTuples E q).2) :
    Nat.card (Subtype P) = Nat.card (Subtype Q) * Nat.card (Subtype Q) := by
  calc
    _ = Nat.card (Subtype Q × Subtype Q) :=
      Nat.card_congr (((splitTuples E).subtypeEquiv h).trans Equiv.subtypeProdEquivProd)
    _ = _ := Nat.card_prod _ _

private theorem split_cards [Fact p.Prime] (hp : 3 < p) (he : 0 < e)
    (hsquare : IsSquare (-3 : ZMod p)) :
    Nat.card {q : CubicTuple (Quadratic.S (p ^ e)) // Permutes q} =
        ((p ^ (e - 1)) ^ 3 * p ^ e * (p - 1)) ^ 2 ∧
    Nat.card {q : CubicTuple (Quadratic.S (p ^ e)) // q.1 = 0 ∧ Permutes q} =
        ((p ^ (e - 1)) ^ 2 * p ^ e * (p - 1)) ^ 2 ∧
    Nat.card {q : CubicTuple (Quadratic.S (p ^ e)) // Complete q} =
        ((p ^ (e - 1)) ^ 3 * p ^ e * (p - 2)) ^ 2 ∧
    Nat.card {q : CubicTuple (Quadratic.S (p ^ e)) // q.1 = 0 ∧ Complete q} =
        ((p ^ (e - 1)) ^ 2 * p ^ e * (p - 2)) ^ 2 := by
  obtain ⟨s₀, hs₀⟩ := hsquare
  have hs : s₀ ^ 2 = -3 := by simpa only [pow_two] using hs₀.symm
  obtain ⟨_, _, _, E, _, _⟩ := exists_splitEquiv hp he hs
  obtain ⟨h₂, hζleft, hζright⟩ := split_residue_roots hp hs
  obtain ⟨hpl, hpzl, hcl, hczl⟩ := scalar_cards he h₂ hζleft
  obtain ⟨hpr, hpzr, hcr, hczr⟩ := scalar_cards he h₂ hζright
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (card_split E (split_permutes_iff E)).trans
      ((congrArg₂ (· * ·) hpl hpr).trans (pow_two _).symm)
  · have hzero (q : CubicTuple (Quadratic.S (p ^ e))) :
        (q.1 = 0 ∧ Permutes q) ↔
          ((splitTuples E q).1.1 = 0 ∧ Permutes (splitTuples E q).1) ∧
          ((splitTuples E q).2.1 = 0 ∧ Permutes (splitTuples E q).2) := by
      exact ((split_zero_leading_iff E q).and (split_permutes_iff E q)).trans and_and_and_comm
    exact (card_split E hzero).trans
      ((congrArg₂ (· * ·) hpzl hpzr).trans (pow_two _).symm)
  · exact (card_split E (split_complete_iff E)).trans
      ((congrArg₂ (· * ·) hcl hcr).trans (pow_two _).symm)
  · have hzero (q : CubicTuple (Quadratic.S (p ^ e))) :
        (q.1 = 0 ∧ Complete q) ↔
          ((splitTuples E q).1.1 = 0 ∧ Complete (splitTuples E q).1) ∧
          ((splitTuples E q).2.1 = 0 ∧ Complete (splitTuples E q).2) := by
      exact ((split_zero_leading_iff E q).and (split_complete_iff E q)).trans and_and_and_comm
    exact (card_split E hzero).trans
      ((congrArg₂ (· * ·) hczl hczr).trans (pow_two _).symm)

theorem split_perm_card [Fact p.Prime] (hp : 3 < p) (he : 0 < e)
    (hsquare : IsSquare (-3 : ZMod p)) :
    Nat.card {q : Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) //
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2)} =
      ((p ^ (e - 1)) ^ 3 * p ^ e * (p - 1)) ^ 2 :=
  (split_cards hp he hsquare).1

theorem split_perm_zero_leading_card [Fact p.Prime] (hp : 3 < p) (he : 0 < e)
    (hsquare : IsSquare (-3 : ZMod p)) :
    Nat.card {q : Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) //
      q.1 = 0 ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2)} =
      ((p ^ (e - 1)) ^ 2 * p ^ e * (p - 1)) ^ 2 :=
  (split_cards hp he hsquare).2.1

theorem split_complete_card [Fact p.Prime] (hp : 3 < p) (he : 0 < e)
    (hsquare : IsSquare (-3 : ZMod p)) :
    Nat.card {q : Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) //
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2) ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2 + x)} =
      ((p ^ (e - 1)) ^ 3 * p ^ e * (p - 2)) ^ 2 :=
  (split_cards hp he hsquare).2.2.1

theorem split_complete_zero_leading_card [Fact p.Prime] (hp : 3 < p) (he : 0 < e)
    (hsquare : IsSquare (-3 : ZMod p)) :
    Nat.card {q : Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) × Quadratic.S (p ^ e) //
      q.1 = 0 ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2) ∧
      Function.Bijective (fun x => f q.1 q.2.1 q.2.2.1 x + q.2.2.2 + x)} =
      ((p ^ (e - 1)) ^ 2 * p ^ e * (p - 2)) ^ 2 :=
  (split_cards hp he hsquare).2.2.2

end Split

end D5.S3.Algebra.FiniteRings.Telveenus.Unramified
