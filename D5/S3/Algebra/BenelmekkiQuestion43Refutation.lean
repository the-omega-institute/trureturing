/- GID: D5/S3/Algebra/BenelmekkiQuestion43Refutation
   generality: I
   mirror-B: D5/B/S3/Algebra/BenelmekkiQuestion43Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Algebra/BenelmekkiQuestion43Refutation.claim; result=D5/S3/Algebra/BenelmekkiQuestion43Refutation.result; claim=D5/S3/Algebra/BenelmekkiQuestion43Refutation.claim
   digest: An exponent-primitive element of a Puiseux algebra over F₇ is atomic and admits unbounded lengths of nonunit products. -/

module

public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benelmekki–Boulayat–Tamoussit Question 4.3

In the algebra over the field of seven elements on the additive monoid generated
by one third and the nonnegative inverse powers of two, the same element is a
product of three irreducibles and a product of arbitrarily many nonunits.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Algebra.BenelmekkiQuestion43Refutation

public noncomputable section

open AddMonoidAlgebra
open scoped NNRat

/-- Every common additive divisor of the support exponents is an additive unit. -/
def ExponentPrimitive {K S : Type*} [Semiring K] [AddCommMonoid S]
    (f : AddMonoidAlgebra K S) : Prop :=
  ∀ d : S, (∀ s ∈ f.coeff.support, ∃ t : S, s = d + t) → IsAddUnit d

/-- An atomic element is a unit or a finite product of irreducibles. -/
def AtomicElement {R : Type*} [Monoid R] (f : R) : Prop :=
  IsUnit f ∨ ∃ l : List R, l.prod = f ∧ ∀ g ∈ l, Irreducible g

/-- The lengths of all finite products of nonunits equal to the element are bounded. -/
def BoundedNonunitProducts {R : Type*} [Monoid R] (f : R) : Prop :=
  ∃ N : ℕ, ∀ l : List R, l.prod = f → (∀ g ∈ l, ¬ IsUnit g) → l.length ≤ N

private def EquivalenceOnNonzeroNonunits (K S : Type) [Field K] [AddCommMonoid S] : Prop :=
  ∀ f : AddMonoidAlgebra K S, f ≠ 0 → ¬ IsUnit f → ExponentPrimitive f →
    (AtomicElement f ↔ BoundedNonunitProducts f)

/-- Question 4.3 asks about the universal equivalence for Puiseux monoids and
for reduced monoids. A negative answer to both negates this disjunction.
Each equivalence is on the domain of the source's BF-property, the nonzero nonunits. -/
def claim : Prop :=
  (∀ (K : Type) [Field K] (S : AddSubmonoid ℚ), (∀ s : S, 0 ≤ (s : ℚ)) →
    EquivalenceOnNonzeroNonunits K S) ∨
  (∀ (K S : Type) [Field K] [AddCommMonoid S] [IsCancelAdd S] [IsAddTorsionFree S],
    (∀ s : S, IsAddUnit s → s = 0) → EquivalenceOnNonzeroNonunits K S)

private def dyadicRat (n : ℕ) : ℚ := 1 / 2 ^ n

private def exponents : AddSubmonoid ℚ :=
  AddSubmonoid.closure ({1 / 3} ∪ Set.range dyadicRat)

private def third : exponents :=
  ⟨1 / 3, AddSubmonoid.subset_closure (Or.inl rfl)⟩

private def dyadic (n : ℕ) : exponents :=
  ⟨dyadicRat n, AddSubmonoid.subset_closure (Or.inr ⟨n, rfl⟩)⟩

private theorem exponent_form (x : exponents) :
    ∃ a b n : ℕ, (x : ℚ) = (a : ℚ) / 3 + (b : ℚ) / 2 ^ n := by
  obtain ⟨x, hx⟩ := x
  change ∃ a b n : ℕ, x = (a : ℚ) / 3 + (b : ℚ) / 2 ^ n
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨n, rfl⟩
    · have he : x = 1 / 3 := hx
      exact ⟨1, 0, 0, by norm_num [he]⟩
    · exact ⟨0, 1, n, by simp [dyadicRat]⟩
  | zero => exact ⟨0, 0, 0, by norm_num⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, n, rfl⟩ := hx
    obtain ⟨c, d, m, rfl⟩ := hy
    refine ⟨a + c, b * 2 ^ m + d * 2 ^ n, n + m, ?_⟩
    push_cast
    rw [pow_add]
    field_simp
    ring

private theorem exponent_nonneg (x : exponents) : 0 ≤ (x : ℚ) := by
  obtain ⟨a, b, n, hx⟩ := exponent_form x
  rw [hx]
  positivity

private theorem exponent_eq_zero_of_add_eq_zero {x y : exponents} (h : x + y = 0) :
    x = 0 := by
  have hsum : (x : ℚ) + (y : ℚ) = 0 := congrArg Subtype.val h
  exact Subtype.ext (show (x : ℚ) = 0 by
    linarith [exponent_nonneg x, exponent_nonneg y])

private theorem third_indecomposable {x y : exponents} (h : x + y = third) :
    x = 0 ∨ y = 0 := by
  obtain ⟨a, b, n, hx⟩ := exponent_form x
  obtain ⟨c, d, m, hy⟩ := exponent_form y
  have total : (x : ℚ) + (y : ℚ) = 1 / 3 := congrArg Subtype.val h
  have hb : 0 ≤ (b : ℚ) / 2 ^ n := by positivity
  have hd : 0 ≤ (d : ℚ) / 2 ^ m := by positivity
  have hac : a + c ≤ 1 := by
    have : (a : ℚ) + (c : ℚ) ≤ 1 := by linarith [hx, hy]
    exact_mod_cast this
  have hac_ne : a + c ≠ 0 := by
    intro hzero
    have ha : a = 0 := by omega
    have hc : c = 0 := by omega
    simp [ha] at hx
    simp [hc] at hy
    have hDyadic : (1 : ℚ) / 3 = ((b : ℚ) * 2 ^ m + (d : ℚ) * 2 ^ n) / 2 ^ (n + m) := by
      rw [← total, hx, hy, pow_add]
      field_simp
    have hcast : (2 : ℚ) ^ (n + m) = 3 * ((b : ℚ) * 2 ^ m + (d : ℚ) * 2 ^ n) := by
      field_simp at hDyadic
      linarith
    have hint : 2 ^ (n + m) = 3 * (b * 2 ^ m + d * 2 ^ n) := by
      exact_mod_cast hcast
    have hdiv : 3 ∣ (2 : ℕ) ^ (n + m) := ⟨_, hint⟩
    exact (by decide : ¬ (3 : ℕ) ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hdiv)
  have hac_one : a + c = 1 := by omega
  have hcast : (a : ℚ) + (c : ℚ) = 1 := by exact_mod_cast hac_one
  have hdyadic_zero : (b : ℚ) / 2 ^ n = 0 ∧ (d : ℚ) / 2 ^ m = 0 := by
    constructor <;> linarith [hx, hy]
  have hzero : a = 0 ∨ c = 0 := by omega
  rcases hzero with ha | hc
  · left
    apply Subtype.ext
    simp [hx, ha, hdyadic_zero.1]
  · right
    apply Subtype.ext
    simp [hy, hc, hdyadic_zero.2]

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private instance : IsCancelAdd exponents :=
  Function.Injective.isCancelAdd (fun x : ↥exponents => (x : ℚ)) Subtype.val_injective
    (fun _ _ => rfl)

private instance : IsAddTorsionFree exponents where
  eq_of_nsmul_eq_nsmul_of_addCommute {n} hn {x y} _ h := by
    apply Subtype.ext
    have he : n • (x : ℚ) = n • (y : ℚ) := congrArg Subtype.val h
    simp only [nsmul_eq_mul] at he
    exact mul_left_cancel₀ (by exact_mod_cast hn) he

private theorem exponents_reduced (x : exponents) (hx : IsAddUnit x) : x = 0 := by
  obtain ⟨y, hy, _⟩ := isAddUnit_iff_exists.mp hx
  exact exponent_eq_zero_of_add_eq_zero hy

local notation "A" => AddMonoidAlgebra (ZMod 7) exponents

private def exponentValue (x : exponents) : ℚ≥0 := ⟨x, exponent_nonneg x⟩

private theorem exponentValue_injective : Function.Injective exponentValue :=
  fun _ _ h => Subtype.ext (congrArg (fun y : ℚ≥0 => (y : ℚ)) h)

private abbrev degree (f : A) : ℚ≥0 := f.supDegree exponentValue

private theorem degree_one : degree (1 : A) = 0 := by
  change (single 0 (1 : ZMod 7)).supDegree exponentValue = 0
  rw [supDegree_single_ne_zero (D := exponentValue) 0 one_ne_zero]
  rfl

private theorem degree_mul {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) :
    degree (f * g) = degree f + degree g :=
  supDegree_mul exponentValue_injective (fun _ _ => rfl)
    (mul_ne_zero ((leadingCoeff_ne_zero exponentValue_injective).2 hf)
      ((leadingCoeff_ne_zero exponentValue_injective).2 hg)) hf hg

private theorem isUnit_of_degree_zero {f : A} (hf : f ≠ 0) (hd : degree f = 0) :
    IsUnit f := by
  have hzero {x : exponents} (hx : x ≠ 0) : f.coeff x = 0 := by
    apply coeff_eq_zero_of_not_le_supDegree (D := exponentValue)
    rw [show f.supDegree exponentValue = 0 from hd]
    exact fun h => hx (exponentValue_injective (le_antisymm h bot_le))
  have he : f = single 0 (f.coeff 0) := by
    ext x
    by_cases hx : x = 0
    · subst x
      simp
    · simp [hzero hx, Ne.symm hx]
  have hc : f.coeff 0 ≠ 0 := by
    intro hz
    exact hf (by simpa [hz] using he)
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hc).map (singleZeroRingHom (R := ZMod 7) (M := exponents))

private theorem not_isUnit_of_degree_ne_zero {f : A} (hd : degree f ≠ 0) : ¬ IsUnit f := by
  intro hu
  obtain ⟨g, hmul, _⟩ := isUnit_iff_exists.mp hu
  have hg : g ≠ 0 := by
    intro he
    simp [he] at hmul
  have he := degree_mul hu.ne_zero hg
  rw [hmul, degree_one] at he
  have hsum := congrArg (fun x : ℚ≥0 => (x : ℚ)) he
  change 0 = (degree f : ℚ) + (degree g : ℚ) at hsum
  have hf : 0 ≤ (degree f : ℚ) := (degree f).property
  have hg' : 0 ≤ (degree g : ℚ) := (degree g).property
  exact hd (Subtype.ext ((add_eq_zero_iff_of_nonneg hf hg').mp hsum.symm).1)

private theorem irreducible_of_degree_third {f : A} (hd : degree f = exponentValue third) :
    Irreducible f := by
  have hd0 : degree f ≠ 0 := by
    rw [hd]
    intro h
    have he : (1 : ℚ) / 3 = 0 := congrArg Subtype.val h
    norm_num at he
  have hf : f ≠ 0 := by
    intro h
    exact hd0 (h ▸ rfl)
  refine ⟨not_isUnit_of_degree_ne_zero hd0, fun g k he => ?_⟩
  have hg : g ≠ 0 := by
    intro h
    exact hf (by simp [he, h])
  have hk : k ≠ 0 := by
    intro h
    exact hf (by simp [he, h])
  obtain ⟨x, _, hx⟩ := exists_supDegree_mem_support exponentValue hg
  obtain ⟨y, _, hy⟩ := exists_supDegree_mem_support exponentValue hk
  have hsum := degree_mul hg hk
  change degree (g * k) = g.supDegree exponentValue + k.supDegree exponentValue at hsum
  rw [← he, hd, hx, hy] at hsum
  rcases third_indecomposable (exponentValue_injective hsum.symm) with h | h
  · exact Or.inl (isUnit_of_degree_zero hg (hx.trans (congrArg exponentValue h)))
  · exact Or.inr (isUnit_of_degree_zero hk (hy.trans (congrArg exponentValue h)))

private theorem degree_binomial {x : exponents} (hx : 0 < (x : ℚ)) {c : ZMod 7}
    (hc : c ≠ 0) : degree (1 + single x c : A) = exponentValue x := by
  have hs := supDegree_single_ne_zero (D := exponentValue) x hc
  have hlt : (1 : A).supDegree exponentValue < (single x c).supDegree exponentValue := by
    rw [show (1 : A).supDegree exponentValue = 0 from degree_one, hs]
    exact hx
  exact (supDegree_add_eq_right hlt).trans hs

private def f : A := 1 - single (dyadic 0) 1

private theorem f_degree : degree f = exponentValue (dyadic 0) := by
  rw [f, sub_eq_add_neg, ← single_neg]
  exact degree_binomial (by norm_num [dyadic, dyadicRat]) (by decide)

private theorem f_primitive : ExponentPrimitive f := by
  have hx : dyadic 0 ≠ 0 := by
    intro he
    have hz : dyadicRat 0 = 0 := congrArg Subtype.val he
    norm_num [dyadicRat] at hz
  have hmem : 0 ∈ f.coeff.support := by
    rw [Finsupp.mem_support_iff]
    simp [f, coeff_sub, hx]
  intro d hd
  obtain ⟨t, ht⟩ := hd 0 hmem
  rw [exponent_eq_zero_of_add_eq_zero ht.symm]
  exact isAddUnit_zero

private theorem cubic_product :
    ((1 - single third 1) * (1 - single third 2) * (1 - single third 4) : A) = f := by
  let a : A := single third 1
  let b : A := single third 2
  let c : A := single third 4
  have h₁ : a + b + c = 0 := by
    dsimp [a, b, c]
    rw [← single_add, ← single_add, show (1 + 2 + 4 : ZMod 7) = 0 by decide, single_zero]
  have h₂ : a * b + a * c + b * c = 0 := by
    dsimp [a, b, c]
    simp only [single_mul_single, ← single_add,
      show (1 * 2 + 1 * 4 + 2 * 4 : ZMod 7) = 0 by decide, single_zero]
  have h₃ : (third + third) + third = dyadic 0 := by
    apply Subtype.ext
    change (1 : ℚ) / 3 + 1 / 3 + 1 / 3 = dyadicRat 0
    norm_num [dyadicRat]
  change (1 - a) * (1 - b) * (1 - c) = f
  calc
    _ = 1 - (a + b + c) + (a * b + a * c + b * c) - a * b * c := by ring
    _ = f := by
      rw [h₁, h₂, sub_zero, add_zero]
      simp [a, b, c, single_mul_single, h₃, f, show (2 * 4 : ZMod 7) = 1 by decide]

private theorem f_atomic : AtomicElement f := by
  refine Or.inr ⟨[1 - single third 1, 1 - single third 2, 1 - single third 4], ?_, ?_⟩
  · simpa only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] using cubic_product
  · intro g hg
    have hx : 0 < (third : ℚ) := by norm_num [third]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    all_goals
      apply irreducible_of_degree_third
      rw [sub_eq_add_neg, ← single_neg]
      exact degree_binomial hx (by decide)

private theorem dyadic_add_self (n : ℕ) : dyadic (n + 1) + dyadic (n + 1) = dyadic n := by
  apply Subtype.ext
  change dyadicRat (n + 1) + dyadicRat (n + 1) = dyadicRat n
  unfold dyadicRat
  rw [pow_succ]
  ring

private theorem dyadic_pos (n : ℕ) : 0 < (dyadic n : ℚ) :=
  div_pos one_pos (pow_pos (by norm_num) n)

private theorem dyadic_products (n : ℕ) :
    ∃ l : List A, l.length = n ∧
      (1 - single (dyadic n) 1) * l.prod = f ∧ ∀ g ∈ l, ¬ IsUnit g := by
  induction n with
  | zero => exact ⟨[], rfl, by simp [f], by simp⟩
  | succ n ih =>
    obtain ⟨l, hl, hp, hu⟩ := ih
    refine ⟨(1 + single (dyadic (n + 1)) 1) :: l, by simp [hl], ?_, ?_⟩
    · rw [List.prod_cons, ← mul_assoc,
        mul_comm (1 - single (dyadic (n + 1)) 1) (1 + single (dyadic (n + 1)) 1),
        ← sq_sub_sq, one_pow, pow_two, single_mul_single, one_mul, dyadic_add_self, hp]
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · apply not_isUnit_of_degree_ne_zero
        rw [degree_binomial (dyadic_pos (n + 1)) one_ne_zero]
        exact ne_of_gt (dyadic_pos (n + 1))
      · exact hu g hg

private theorem f_not_bounded : ¬ BoundedNonunitProducts f := by
  rintro ⟨N, hN⟩
  obtain ⟨l, hl, hp, hu⟩ := dyadic_products N
  have hhead : ¬ IsUnit (1 - single (dyadic N) 1 : A) := by
    apply not_isUnit_of_degree_ne_zero
    rw [sub_eq_add_neg, ← single_neg, degree_binomial (dyadic_pos N) (by decide)]
    exact ne_of_gt (dyadic_pos N)
  have hb := hN ((1 - single (dyadic N) 1) :: l) (by simpa only [List.prod_cons] using hp)
    (by simpa only [List.forall_mem_cons] using And.intro hhead hu)
  simp [hl] at hb

/-- The universal equivalence in Question 4.3 is false in both source classes.
The same witness works over the field with seven elements. -/
theorem result : ¬ claim := by
  intro h
  have hd : degree f ≠ 0 := by
    rw [f_degree]
    intro he
    have hz : dyadicRat 0 = 0 := congrArg Subtype.val he
    norm_num [dyadicRat] at hz
  have hf : f ≠ 0 := by
    intro he
    exact hd (he ▸ rfl)
  have hfailure : ¬ EquivalenceOnNonzeroNonunits (ZMod 7) exponents :=
    fun he => f_not_bounded ((he f hf (not_isUnit_of_degree_ne_zero hd) f_primitive).mp f_atomic)
  rcases h with h | h
  · exact hfailure (h (ZMod 7) exponents exponent_nonneg)
  · have hReduced := @h (ZMod 7) (↥exponents) (inferInstance : Field (ZMod 7))
      (inferInstance : AddCommMonoid ↥exponents) (inferInstance : IsCancelAdd ↥exponents)
      (inferInstance : IsAddTorsionFree ↥exponents) exponents_reduced
    exact hfailure hReduced

end

end D5.S3.Algebra.BenelmekkiQuestion43Refutation
