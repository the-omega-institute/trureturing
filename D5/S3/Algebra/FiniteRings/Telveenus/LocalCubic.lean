/- GID: D5/S3/Algebra/FiniteRings/Telveenus/LocalCubic
   generality: G
   mirror-B: D5/B/S3/Algebra/FiniteRings/Telveenus/LocalCubic
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Algebra.Group.Subgroup.Ker, mathlib/module/Mathlib.Algebra.QuadraticAlgebra.Defs, mathlib/module/Mathlib.Data.Finset.BooleanAlgebra, mathlib/module/Mathlib.Data.Fintype.BigOperators, mathlib/module/Mathlib.Data.Fintype.Card, mathlib/module/Mathlib.Data.Fintype.Prod, mathlib/module/Mathlib.Data.ZMod.Basic, mathlib/module/Mathlib.FieldTheory.Finite.Basic, mathlib/module/Mathlib.RingTheory.LocalRing.ResidueField.Basic, mathlib/module/Mathlib.RingTheory.Nilpotent.Defs, mathlib/module/Mathlib.SetTheory.Cardinal.Finite, mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: Residue-field permutations and unit derivatives characterize bijective cubic evaluation over finite local rings with nonzero nilpotent maximal ideal. -/

import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-! Cubic lifting and coefficient-fiber counts over finite local rings. -/

namespace D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic

variable {R : Type*} [CommRing R]

def f (A B C x : R) : R := A * x ^ 3 + B * x ^ 2 + C * x

def derivative (A B C x : R) : R := 3 * A * x ^ 2 + 2 * B * x + C

theorem f_add_sub (A B C x h : R) :
    f A B C (x + h) - f A B C x =
      h * (derivative A B C x + h * (A * (3 * x + h) + B)) := by
  unfold f derivative
  ring

variable [IsLocalRing R]

/-- On each residue fiber the factor multiplying the input difference has the
same residue as the derivative, so a unit derivative forces injectivity. -/
theorem injective_of_residue_injective_of_derivative_isUnit (A B C : R)
    (hres : Function.Injective
      (f (IsLocalRing.residue R A) (IsLocalRing.residue R B) (IsLocalRing.residue R C)))
    (hunit : ∀ x : R, IsUnit (derivative A B C x)) :
    Function.Injective (f A B C) := by
  let ρ := IsLocalRing.residue R
  change Function.Injective (f (ρ A) (ρ B) (ρ C)) at hres
  intro x y hxy
  have hresxy : ρ x = ρ y := hres (by
    simpa only [f, map_add, map_mul, map_pow] using congrArg (fun z : R => ρ z) hxy)
  let h := y - x
  have hρ : ρ h = 0 := by
    change ρ (y - x) = 0
    rw [map_sub, hresxy, sub_self]
  let factor := derivative A B C x + h * (A * (3 * x + h) + B)
  have hfactor : ρ factor = ρ (derivative A B C x) := by
    change ρ (derivative A B C x + h * (A * (3 * x + h) + B)) = _
    rw [map_add, map_mul, hρ, zero_mul, add_zero]
  have hfactorUnit : IsUnit factor := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit factor).mp
    change ρ factor ≠ 0
    rw [hfactor]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (hunit x)
  have hshift : x + h = y := by
    change x + (y - x) = y
    rw [add_comm x, sub_add_cancel]
  have hzero : h * factor = 0 := calc
    h * factor = f A B C (x + h) - f A B C x := (f_add_sub A B C x h).symm
    _ = 0 := by rw [hshift, hxy, sub_self]
  have hyx : y - x = 0 :=
    hfactorUnit.mul_right_cancel (hzero.trans (zero_mul factor).symm)
  exact (sub_eq_zero.mp hyx).symm

theorem bijective_of_residue_injective_of_derivative_isUnit [Finite R] (A B C : R)
    (hres : Function.Injective
      (f (IsLocalRing.residue R A) (IsLocalRing.residue R B) (IsLocalRing.residue R C)))
    (hunit : ∀ x : R, IsUnit (derivative A B C x)) :
    Function.Bijective (f A B C) := by
  have hinj := injective_of_residue_injective_of_derivative_isUnit A B C hres hunit
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

end D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic

namespace D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Over a finite local ring with nonzero nilpotent maximal ideal, injectivity
of the cubic forces a bijection on the residue field and unit derivatives. -/
theorem residue_bijective_and_derivative_isUnit [Finite R] (A B C : R)
    (hm : IsLocalRing.maximalIdeal R ≠ 0)
    (hnil : IsNilpotent (IsLocalRing.maximalIdeal R))
    (hinj : Function.Injective (f A B C)) :
    Function.Bijective
      (f (IsLocalRing.residue R A) (IsLocalRing.residue R B)
        (IsLocalRing.residue R C)) ∧
      ∀ x : R, IsUnit (derivative A B C x) := by
  let ρ := IsLocalRing.residue R
  let g := f (ρ A) (ρ B) (ρ C)
  have hρ : Function.Surjective ρ := IsLocalRing.residue_surjective
  let : Finite (IsLocalRing.ResidueField R) := Finite.of_surjective ρ hρ
  have hsurj := Finite.surjective_of_injective hinj
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨b, hb⟩ := hρ y
    obtain ⟨a, ha⟩ := hsurj b
    refine ⟨ρ a, ?_⟩
    simpa only [g, f, map_add, map_mul, map_pow] using
      (congrArg (fun z : R => ρ z) ha).trans hb
  change Function.Bijective g ∧ _
  refine ⟨Finite.surjective_iff_bijective.mp hg, ?_⟩
  -- The last nonzero power supplies a nonzero shift annihilating the maximal ideal.
  let m := IsLocalRing.maximalIdeal R
  let n := nilpotencyClass m - 1
  have hstep : nilpotencyClass m = n + 1 :=
    (Nat.sub_add_cancel (pos_nilpotencyClass_iff.mpr hnil)).symm
  have hn : n ≠ 0 := by
    intro hn0
    exact hm (eq_zero_of_nilpotencyClass_eq_one
      (by simpa only [hn0, zero_add] using hstep))
  obtain ⟨hzero, hlast⟩ := nilpotencyClass_eq_succ_iff.mp hstep
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show m ^ n ≠ ⊥ by simpa only [Ideal.zero_eq_bot] using hlast)
  have kill (z : R) (hz : z ∈ m) : t * z = 0 := by
    have hp : t * z ∈ m ^ (n + 1) := by
      rw [pow_succ]
      exact Ideal.mul_mem_mul ht hz
    rw [hzero, Ideal.zero_eq_bot] at hp
    exact Ideal.mem_bot.mp hp
  have htt := kill t (Ideal.pow_le_self hn ht)
  intro x
  apply IsLocalRing.notMem_maximalIdeal.mp
  intro hd
  have he : f A B C (x + t) - f A B C x = 0 := by
    rw [f_add_sub, mul_add, kill _ hd, ← mul_assoc, htt]
    simp
  have hxt := hinj (sub_eq_zero.mp he)
  exact ht0 (add_left_cancel (hxt.trans (add_zero x).symm))

end D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic

namespace D5.S3.Algebra.FiniteRings.Telveenus.ResidueTriples

abbrev Coefficients (p : ℕ) := ZMod p × ZMod p × ZMod p

def eval {p : ℕ} : Coefficients p → ZMod p → ZMod p
  | (A, B, C), x => A * x ^ 3 + B * x ^ 2 + C * x

def derivative {p : ℕ} : Coefficients p → ZMod p → ZMod p
  | (A, B, C), x => 3 * A * x ^ 2 + 2 * B * x + C

def qualifyingTriples (p : ℕ) [NeZero p]
    (candidates : Finset (Coefficients p))
    (value slope : Coefficients p → ZMod p → ZMod p) : Finset (Coefficients p) :=
  candidates.filter fun t =>
    (∀ x y : ZMod p, value t x = value t y → x = y) ∧
      (∀ x : ZMod p, slope t x ≠ 0)

def permTriples (p : ℕ) [NeZero p] : Finset (Coefficients p) :=
  qualifyingTriples p Finset.univ eval derivative

/-- Complete triples satisfy both the original and shifted conditions. -/
def completeTriples (p : ℕ) [NeZero p] : Finset (Coefficients p) :=
  qualifyingTriples p (permTriples p) (fun t x => eval t x + x)
    (fun t x => derivative t x + 1)

/-- The total number of qualifying triples and the number with cubic coefficient zero. -/
def counts {p : ℕ} (triples : Finset (Coefficients p)) : ℕ × ℕ :=
  (triples.card, (triples.filter fun t => t.1 = 0).card)

private theorem f2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by
  simp [ZMod.one_eq_zero_iff]

private theorem f2_nonzero_eq_one {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  have hval_ne_zero : x.val ≠ 0 := by
    intro hval
    apply hx
    exact ZMod.val_injective 2 (hval.trans ZMod.val_zero.symm)
  have hval : x.val = 1 :=
    Nat.le_antisymm (Nat.le_of_lt_succ (ZMod.val_lt x)) (Nat.pos_of_ne_zero hval_ne_zero)
  exact ZMod.val_injective 2 (hval.trans (ZMod.val_one_eq_one_mod 2).symm)

/-- The derivative has values `C` at zero and `A + C` at one. -/
private theorem f2_residue_derivative_iff (t : Coefficients 2) :
    (∀ x, derivative t x ≠ 0) ↔ t.1 = 0 ∧ t.2.2 = 1 := by
  rcases t with ⟨A, B, C⟩
  have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  have hthree : (3 : ZMod 2) = 1 := rfl
  change (∀ x, derivative (A, B, C) x ≠ 0) ↔ A = 0 ∧ C = 1
  constructor
  · intro hderivative
    have hderivative_zero : derivative (A, B, C) 0 = C := by simp [derivative]
    have hderivative_one : derivative (A, B, C) 1 = A + C := by
      simp [derivative, htwo, hthree]
    have hC : C = 1 :=
      f2_nonzero_eq_one (by simpa only [hderivative_zero] using hderivative 0)
    have hA_add_one : A + 1 = 1 :=
      f2_nonzero_eq_one (by
        have hone := hderivative 1
        rw [hderivative_one, hC] at hone
        exact hone)
    have hA : A = 0 := add_right_cancel (hA_add_one.trans (zero_add (1 : ZMod 2)).symm)
    exact ⟨hA, hC⟩
  · rintro ⟨rfl, rfl⟩ x
    simpa [derivative, htwo] using f2_one_ne_zero

theorem f2_permTriples_eq_singleton : permTriples 2 = {(0, 0, 1)} := by
  apply Finset.ext
  intro t
  rw [Finset.mem_singleton]
  simp only [permTriples, qualifyingTriples, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hinjective, hderivative⟩
    rcases t with ⟨A, B, C⟩
    obtain ⟨hA, hC⟩ := (f2_residue_derivative_iff (A, B, C)).mp hderivative
    change A = 0 at hA
    change C = 1 at hC
    have heval_zero : eval (A, B, C) 0 = 0 := by simp [eval]
    have heval_one : eval (A, B, C) 1 = B + 1 := by simp [eval, hA, hC]
    have heval_one_ne_zero : eval (A, B, C) 1 ≠ 0 := by
      intro h
      exact f2_one_ne_zero (hinjective 1 0 (h.trans heval_zero.symm))
    have hB_add_one : B + 1 = 1 :=
      f2_nonzero_eq_one (by simpa only [heval_one] using heval_one_ne_zero)
    have hB : B = 0 := add_right_cancel (hB_add_one.trans (zero_add (1 : ZMod 2)).symm)
    rw [hA, hB, hC]
  · intro ht
    subst t
    refine ⟨?_, (f2_residue_derivative_iff (0, 0, 1)).mpr ⟨rfl, rfl⟩⟩
    intro x y hxy
    simpa [eval] using hxy

theorem f2_perm_counts : counts (permTriples 2) = (1, 1) := by
  simp [counts, f2_permTriples_eq_singleton, Finset.filter_singleton]

local notation "F₃" => ZMod 3

private theorem cube_eq_self (x : F₃) : x ^ 3 = x :=
  ZMod.pow_card x

private theorem derivative_char_three (A B C x : F₃) :
    derivative (A, B, C) x = 2 * B * x + C := by
  have hthree : (3 : F₃) = 0 := ZMod.natCast_self 3
  simp only [derivative, hthree, zero_mul, zero_add]

private theorem derivative_nonzero_iff (A B C : F₃) :
    (∀ x : F₃, derivative (A, B, C) x ≠ 0) ↔ B = 0 ∧ C ≠ 0 := by
  simp only [derivative_char_three]
  constructor
  · intro h
    refine ⟨?_, by simpa only [mul_zero, zero_add] using h 0⟩
    by_contra hB
    have htwo : (2 : F₃) ≠ 0 := by
      intro hzero
      have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff F₃ 3 2).mp hzero
      have hle : 3 ≤ 2 := Nat.le_of_dvd Nat.zero_lt_two hdvd
      omega
    have hcoef : (2 : F₃) * B ≠ 0 := mul_ne_zero htwo hB
    -- A nonconstant affine derivative has a root.
    apply h (-C / (2 * B))
    rw [mul_comm (2 * B), div_mul_cancel₀ _ hcoef, neg_add_cancel]
  · rintro ⟨rfl, hC⟩ x
    simpa only [mul_zero, zero_mul, zero_add] using hC

private theorem eval_zero_quadratic (A C x : F₃) :
    eval (A, 0, C) x = (A + C) * x := by
  simp only [eval, cube_eq_self, zero_mul, add_zero, add_mul]

private theorem mul_injective_iff (s : F₃) :
    (∀ x y : F₃, s * x = s * y → x = y) ↔ s ≠ 0 := by
  constructor
  · intro h hs
    exact zero_ne_one (h 0 1 (by simp only [hs, zero_mul]))
  · intro hs x y hxy
    exact mul_left_cancel₀ hs hxy

private theorem mem_f3_permTriples_iff (A B C : F₃) :
    (A, B, C) ∈ permTriples 3 ↔ B = 0 ∧ C ≠ 0 ∧ A + C ≠ 0 := by
  simp only [permTriples, qualifyingTriples, Finset.mem_filter, Finset.mem_univ,
    true_and, derivative_nonzero_iff]
  constructor
  · rintro ⟨hinj, rfl, hC⟩
    exact ⟨rfl, hC, (mul_injective_iff (A + C)).mp
      (by simpa only [eval_zero_quadratic] using hinj)⟩
  · rintro ⟨rfl, hC, hSlope⟩
    exact ⟨by simpa only [eval_zero_quadratic] using (mul_injective_iff (A + C)).mpr hSlope,
      rfl, hC⟩

private theorem shift_ne_zero_iff (s : F₃) : s + 1 ≠ 0 ↔ s ≠ -1 := by
  apply not_congr
  constructor
  · intro h
    exact add_right_cancel (h.trans (neg_add_cancel (1 : F₃)).symm)
  · rintro rfl
    exact neg_add_cancel _

private theorem mem_f3_completeTriples_iff (A B C : F₃) :
    (A, B, C) ∈ completeTriples 3 ↔
      B = 0 ∧ (C ≠ 0 ∧ C ≠ -1) ∧ (A + C ≠ 0 ∧ A + C ≠ -1) := by
  have shifted :
      ((∀ x y : F₃, eval (A, B, C) x + x = eval (A, B, C) y + y → x = y) ∧
        (∀ x : F₃, derivative (A, B, C) x + 1 ≠ 0)) ↔
      (A, B, C + 1) ∈ permTriples 3 := by
    simp only [permTriples, qualifyingTriples, Finset.mem_filter, Finset.mem_univ, true_and,
      eval, derivative, add_mul, one_mul, add_assoc]
  simp only [completeTriples, qualifyingTriples, Finset.mem_filter]
  rw [shifted, mem_f3_permTriples_iff A B C, mem_f3_permTriples_iff A B (C + 1)]
  simp only [← add_assoc, shift_ne_zero_iff]
  constructor
  · rintro ⟨⟨hB, hC, hSlope⟩, _, hCShift, hSlopeShift⟩
    exact ⟨hB, ⟨hC, hCShift⟩, hSlope, hSlopeShift⟩
  · rintro ⟨hB, ⟨hC, hCShift⟩, hSlope, hSlopeShift⟩
    exact ⟨⟨hB, hC, hSlope⟩, hB, hCShift, hSlopeShift⟩

/-- The change of coordinates sends `(A, 0, C)` to `(C, A + C)`.
The fiber `A = 0` corresponds to the diagonal of the slope pairs. -/
private theorem counts_of_slopes (triples : Finset (Coefficients 3)) (slopes : Finset F₃)
    (h : ∀ t, t ∈ triples ↔ t.2.1 = 0 ∧ t.2.2 ∈ slopes ∧ t.1 + t.2.2 ∈ slopes) :
    counts triples = (slopes.card * slopes.card, slopes.card) := by
  let slopePairs : ↥triples ≃ ↥slopes × ↥slopes :=
    { toFun := fun t =>
        let ht := (h t.val).mp t.property
        (⟨t.val.2.2, ht.2.1⟩, ⟨t.val.1 + t.val.2.2, ht.2.2⟩)
      invFun := fun S =>
        ⟨(S.2.val - S.1.val, 0, S.1.val), (h _).mpr
          ⟨rfl, S.1.property, by simpa only [sub_add_cancel] using S.2.property⟩⟩
      left_inv := by
        rintro ⟨⟨A, B, C⟩, ht⟩
        have hB : B = 0 := ((h (A, B, C)).mp ht).1
        subst B
        apply Subtype.ext
        change (A + C - C, 0, C) = (A, 0, C)
        rw [add_sub_cancel_right]
      right_inv := by
        intro S
        apply Prod.ext
        · apply Subtype.ext
          rfl
        · apply Subtype.ext
          change S.2.val - S.1.val + S.1.val = S.2.val
          exact sub_add_cancel _ _ }
  let diagonal : ↥(triples.filter fun t => t.1 = 0) ≃ ↥slopes :=
    { toFun := fun t =>
        ⟨t.val.2.2, ((h _).mp (Finset.mem_filter.mp t.property).1).2.1⟩
      invFun := fun c =>
        ⟨(0, 0, c.val), Finset.mem_filter.mpr
          ⟨(h _).mpr ⟨rfl, c.property, by simpa only [zero_add] using c.property⟩, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨A, B, C⟩, ht⟩
        have hA : A = 0 := (Finset.mem_filter.mp ht).2
        have hB : B = 0 := ((h (A, B, C)).mp (Finset.mem_filter.mp ht).1).1
        subst A
        subst B
        rfl
      right_inv := by
        intro c
        rfl }
  apply Prod.ext
  · change triples.card = slopes.card * slopes.card
    simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_congr slopePairs
  · change (triples.filter fun t => t.1 = 0).card = slopes.card
    simpa only [Fintype.card_coe] using Fintype.card_congr diagonal

theorem f3_perm_counts : counts (permTriples 3) = (4, 2) := by
  let slopes : Finset F₃ := ({0} : Finset F₃)ᶜ
  have hcard : slopes.card = 2 := by
    change (({0} : Finset F₃)ᶜ).card = 2
    rw [Finset.card_compl, ZMod.card, Finset.card_singleton]
  have hcounts := counts_of_slopes (permTriples 3) slopes (by
    rintro ⟨A, B, C⟩
    simpa only [slopes, Finset.mem_compl, Finset.mem_singleton] using
      mem_f3_permTriples_iff A B C)
  rw [hcounts, hcard]

theorem f3_complete_counts : counts (completeTriples 3) = (1, 1) := by
  let slopes : Finset F₃ := ({0, -1} : Finset F₃)ᶜ
  have hdistinct : (0 : F₃) ∉ ({-1} : Finset F₃) := by
    simpa only [Finset.mem_singleton] using
      (neg_ne_zero.mpr (one_ne_zero : (1 : F₃) ≠ 0)).symm
  have hcard : slopes.card = 1 := by
    change (({0, -1} : Finset F₃)ᶜ).card = 1
    rw [Finset.card_compl, ZMod.card, Finset.card_insert_of_notMem hdistinct,
      Finset.card_singleton]
  have hcounts := counts_of_slopes (completeTriples 3) slopes (by
    rintro ⟨A, B, C⟩
    simpa only [slopes, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] using
      mem_f3_completeTriples_iff A B C)
  rw [hcounts, hcard]

end D5.S3.Algebra.FiniteRings.Telveenus.ResidueTriples

namespace D5.S3.Algebra.FiniteRings.Telveenus.Fibers

variable {A B : Type*} [AddGroup A] [AddGroup B]

/-- Subtracting a chosen lift of the residue sends its fiber to the kernel. -/
noncomputable def residueFiberEquivKer
    (f : A →+ B) (hf : Function.Surjective f) (r : B) :
    {x : A // f x = r} ≃ f.ker := by
  let lift : A := (hf r).choose
  have hlift : f lift = r := (hf r).choose_spec
  refine
    { toFun := fun x => ⟨x.val - lift, ?_⟩
      invFun := fun k => ⟨k.val + lift, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply AddMonoidHom.mem_ker.mpr
    rw [map_sub, x.property, hlift, sub_self]
  · change f (k.val + lift) = r
    rw [map_add, AddMonoidHom.mem_ker.mp k.property, zero_add, hlift]
  · intro x
    apply Subtype.ext
    change x.val - lift + lift = x.val
    exact sub_add_cancel _ _
  · intro k
    apply Subtype.ext
    change k.val + lift - lift = k.val
    exact add_sub_cancel_right _ _

/-- In a finite domain, every residue fiber has as many elements as the kernel. -/
theorem card_residueFiber_eq_card_ker
    (f : A →+ B) (hf : Function.Surjective f) (r : B) :
    Nat.card {x : A // f x = r} = Nat.card f.ker :=
  Nat.card_congr (residueFiberEquivKer f hf r)

end D5.S3.Algebra.FiniteRings.Telveenus.Fibers

namespace D5.S3.Algebra.FiniteRings.Telveenus.Fibers

variable {A B : Type*} [AddGroup A] [AddGroup B]

/-- A triple lifting into `T` is a residue triple in `T` and a lift of each coordinate. -/
def tripleLiftEquiv (f : A →+ B) (T : Finset (B × B × B)) :
    {x : A × A × A // (f x.1, f x.2.1, f x.2.2) ∈ T} ≃
      (Σ r : ↥T, {a : A // f a = r.val.1} ×
        {a : A // f a = r.val.2.1} × {a : A // f a = r.val.2.2}) where
  toFun x :=
    ⟨⟨(f x.val.1, f x.val.2.1, f x.val.2.2), x.property⟩,
      (⟨x.val.1, rfl⟩, ⟨x.val.2.1, rfl⟩, ⟨x.val.2.2, rfl⟩)⟩
  invFun := by
    rintro ⟨⟨⟨b₁, b₂, b₃⟩, hb⟩, ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩⟩⟩
    change f a₁ = b₁ at h₁
    change f a₂ = b₂ at h₂
    change f a₃ = b₃ at h₃
    refine ⟨(a₁, a₂, a₃), ?_⟩
    change (f a₁, f a₂, f a₃) ∈ T
    rw [h₁, h₂, h₃]
    exact hb
  left_inv := by
    rintro ⟨⟨a₁, a₂, a₃⟩, ha⟩
    rfl
  right_inv := by
    rintro ⟨⟨⟨b₁, b₂, b₃⟩, hb⟩, ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩⟩⟩
    change f a₁ = b₁ at h₁
    change f a₂ = b₂ at h₂
    change f a₃ = b₃ at h₃
    subst b₁
    subst b₂
    subst b₃
    rfl

theorem card_triple_lifts [Fintype A] (f : A →+ B) (hf : Function.Surjective f)
    (T : Finset (B × B × B)) :
    Nat.card {x : A × A × A // (f x.1, f x.2.1, f x.2.2) ∈ T} =
      T.card * (Nat.card f.ker) ^ 3 := by
  classical
  rw [Nat.card_congr (tripleLiftEquiv f T), Nat.card_sigma]
  simp only [Nat.card_prod, card_residueFiber_eq_card_ker f hf, Finset.sum_const,
    nsmul_eq_mul, Nat.cast_id, Finset.card_univ, Fintype.card_coe, pow_succ (Nat.card f.ker) 2,
    pow_two, Nat.mul_assoc]

/-- Fixing the first lift to zero leaves the fibers of the second and third coordinates. -/
def zeroFirstTripleLiftEquiv [DecidableEq B] (f : A →+ B) (T : Finset (B × B × B)) :
    {x : A × A × A // (f x.1, f x.2.1, f x.2.2) ∈ T ∧ x.1 = 0} ≃
      (Σ r : ↥(T.filter fun r => r.1 = 0),
        {a : A // f a = r.val.2.1} × {a : A // f a = r.val.2.2}) where
  toFun x :=
    ⟨⟨(f x.val.1, f x.val.2.1, f x.val.2.2),
        Finset.mem_filter.mpr ⟨x.property.1, (congrArg f x.property.2).trans f.map_zero⟩⟩,
      (⟨x.val.2.1, rfl⟩, ⟨x.val.2.2, rfl⟩)⟩
  invFun := by
    rintro ⟨⟨⟨b₁, b₂, b₃⟩, hb⟩, ⟨⟨a₂, h₂⟩, ⟨a₃, h₃⟩⟩⟩
    have h₁ : b₁ = 0 := (Finset.mem_filter.mp hb).2
    change f a₂ = b₂ at h₂
    change f a₃ = b₃ at h₃
    refine ⟨(0, a₂, a₃), ?_, rfl⟩
    change (f 0, f a₂, f a₃) ∈ T
    rw [h₂, h₃, f.map_zero, ← h₁]
    exact (Finset.mem_filter.mp hb).1
  left_inv := by
    rintro ⟨⟨a₁, a₂, a₃⟩, ha⟩
    have h₁ : a₁ = 0 := ha.2
    subst a₁
    rfl
  right_inv := by
    rintro ⟨⟨⟨b₁, b₂, b₃⟩, hb⟩, ⟨⟨a₂, h₂⟩, ⟨a₃, h₃⟩⟩⟩
    have h₁ : b₁ = 0 := (Finset.mem_filter.mp hb).2
    change f a₂ = b₂ at h₂
    change f a₃ = b₃ at h₃
    subst b₂
    subst b₃
    refine Sigma.ext (Subtype.ext ?_) ?_
    · change (f 0, f a₂, f a₃) = (b₁, f a₂, f a₃)
      rw [f.map_zero, h₁]
    · rfl

/-- Here `T.filter (fun r => r.1 = 0)` is the set of allowable residues with first coordinate zero. -/
theorem card_zero_first_triple_lifts [Fintype A] [DecidableEq B]
    (f : A →+ B) (hf : Function.Surjective f) (T : Finset (B × B × B)) :
    Nat.card {x : A × A × A // (f x.1, f x.2.1, f x.2.2) ∈ T ∧ x.1 = 0} =
      (T.filter fun r => r.1 = 0).card * (Nat.card f.ker) ^ 2 := by
  classical
  rw [Nat.card_congr (zeroFirstTripleLiftEquiv f T), Nat.card_sigma]
  simp only [Nat.card_prod, card_residueFiber_eq_card_ker f hf, Finset.sum_const,
    nsmul_eq_mul, Nat.cast_id, Finset.card_univ, Fintype.card_coe, pow_two]

end D5.S3.Algebra.FiniteRings.Telveenus.Fibers

namespace D5.S3.Algebra.FiniteRings.Telveenus.Fibers
theorem finite_quadratic_power (p e : ℕ) (hp : p ≠ 0) :
    Finite (QuadraticAlgebra (ZMod (p ^ e)) (-3) 0) := by
  letI : NeZero (p ^ e : ℕ) := ⟨pow_ne_zero _ hp⟩
  exact Finite.of_equiv _ (QuadraticAlgebra.equivProd (-3 : ZMod (p ^ e)) 0).symm

/-- The residue test ignores the constant, so each zero-leading lift admits every constant. -/
theorem card_zero_leading_lifts {R S : Type*} [CommRing R] [CommRing S]
    [Finite R] [DecidableEq S] (π : R →+* S) (hπ : Function.Surjective π)
    (T : Finset (S × S × S)) {Q : R × R × R × R → Prop}
    (hQ : ∀ q, Q q ↔ (π q.1, π q.2.1, π q.2.2.1) ∈ T) :
    Nat.card {q // q.1 = 0 ∧ Q q} =
      Nat.card R * ((T.filter fun r => r.1 = 0).card * (Nat.card (RingHom.ker π)) ^ 2) := by
  letI : Fintype R := Fintype.ofFinite R
  let P (t : R × R × R) : Prop := (π t.1, π t.2.1, π t.2.2) ∈ T ∧ t.1 = 0
  let join : (R × R × R) × R ≃ R × R × R × R :=
    ((Equiv.prodAssoc R R R).symm.prodCongr (Equiv.refl R)).trans
      ((Equiv.prodAssoc (R × R) R R).trans (Equiv.prodAssoc R R (R × R)))
  have hjoin (x : (R × R × R) × R) : P x.1 ↔ (join x).1 = 0 ∧ Q (join x) := by
    rw [hQ (join x)]
    change ((π x.1.1, π x.1.2.1, π x.1.2.2) ∈ T ∧ x.1.1 = 0) ↔
      (x.1.1 = 0 ∧ (π x.1.1, π x.1.2.1, π x.1.2.2) ∈ T)
    exact and_comm
  have hsurj : Function.Surjective π.toAddMonoidHom := hπ
  have hlifts : Nat.card (Subtype P) =
      (T.filter fun r => r.1 = 0).card * (Nat.card π.toAddMonoidHom.ker) ^ 2 := by
    with_unfolding_all
      exact Fibers.card_zero_first_triple_lifts π.toAddMonoidHom hsurj T
  have hker : Nat.card π.toAddMonoidHom.ker = Nat.card (RingHom.ker π) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
    change z ∈ π.toAddMonoidHom.ker ↔ z ∈ RingHom.ker π
    exact (AddMonoidHom.mem_ker (f := π.toAddMonoidHom)).trans (RingHom.mem_ker (f := π)).symm
  calc
    _ = Nat.card (Subtype P × R) := Nat.card_congr
      ((join.subtypeEquiv hjoin).symm.trans Equiv.prodSubtypeFstEquivSubtypeProd)
    _ = _ := by rw [Nat.card_prod, mul_comm (Nat.card (Subtype P)), hlifts, hker]

/-- Recover the unrestricted count from the exact-degree count and the zero-leading count. -/
theorem card_leading_partition {R : Type*} [Zero R] [Finite R]
    (Q : R × R × R × R → Prop) :
    Nat.card (Subtype Q) =
      Nat.card {q // q.1 ≠ 0 ∧ Q q} + Nat.card {q // q.1 = 0 ∧ Q q} := by
  classical
  let Z (q : R × R × R × R) : Prop := q.1 = 0
  let flatten (P : R × R × R × R → Prop) : {q : Subtype Q // P q.val} ≃ {q // P q ∧ Q q} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter Q P).trans
      (Equiv.subtypeEquivRight fun _ => and_comm)
  have h := Nat.card_congr (Equiv.sumCompl (fun q : Subtype Q => Z q.val))
  rw [Nat.card_sum, Nat.card_congr (flatten Z), Nat.card_congr (flatten fun q => ¬ Z q)] at h
  exact h.symm.trans (Nat.add_comm _ _)

end D5.S3.Algebra.FiniteRings.Telveenus.Fibers
