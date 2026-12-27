/- GID: D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/BlockInflation/ScaleSets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The scales at which a rule commutes with block inflation form a divisor-closed monoid. -/

import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Int.Cast.Pi
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Linarith

/-!
# The scale law and the set of scales

A configuration is a function `x : V → A`, where the lattice `V` is `ℤ` or `ι → ℤ` and `A` is any
alphabet. `inflate b x` replaces every cell of `x` by a block of side `b` with the same symbol.
A rule `F` satisfies the scale law at `b` when `b` steps of `F` on the inflated configuration give
the inflated result of one step: `F^b (I_b x) = I_b (F x)`.

* `scaleSet F` is the monoid of all scales `b ≥ 1` at which the law holds.
* `mul_mem_scaleSet_iff`: when `b` is a scale, `b * c` is a scale if and only if `c` is one.
* `scaleSet_trichotomy`: the scales are 1 alone, or all powers of one integer `g ≥ 2`, or they
  contain two multiplicatively independent integers.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets

variable {V A ι : Type*}

/-- Inflation by `b`: the cell `v` of `inflate b x` carries the symbol of `x` at `⌊v / b⌋`. On
`V = ℤ` and `V = ι → ℤ` the division is the floor division, taken in every coordinate. -/
def inflate [Div V] [NatCast V] (b : ℕ) (x : V → A) : V → A :=
  fun v => x (v / (b : V))

/-- The scale law at `b`: `F^b ∘ I_b = I_b ∘ F`. -/
def ScaleLaw [Div V] [NatCast V] (F : (V → A) → V → A) (b : ℕ) : Prop :=
  ∀ x, F^[b] (inflate b x) = inflate b (F x)

/-- Multiplicative independence of `a` and `b`: only the trivial powers agree. -/
def MultIndep (a b : ℕ) : Prop :=
  ∀ m n : ℕ, a ^ m = b ^ n → m = 0 ∧ n = 0

/-- The two facts about floor division by positive integers on which the calculus of scales rests.
They hold on `ℤ` and on `ι → ℤ`. -/
class IsBlockLattice (V : Type*) [Div V] [NatCast V] : Prop where
  /-- Dividing by `b` and then by `c` is dividing by `b * c`. -/
  div_div_natCast : ∀ (v : V) (b c : ℕ), v / (b : V) / (c : V) = v / ((b * c : ℕ) : V)
  /-- Every cell is the image of some cell of its block. -/
  exists_div_eq : ∀ (v : V) (b : ℕ), 1 ≤ b → ∃ w : V, w / (b : V) = v

instance : IsBlockLattice ℤ where
  div_div_natCast v b c := by
    rw [Int.ediv_ediv_of_nonneg (Int.natCast_nonneg b), Nat.cast_mul]
  exists_div_eq v b hb :=
    ⟨v * b, Int.mul_ediv_cancel v (by exact_mod_cast (show b ≠ 0 by omega))⟩

instance : IsBlockLattice (ι → ℤ) where
  div_div_natCast v b c := by
    funext i
    exact IsBlockLattice.div_div_natCast (v i) b c
  exists_div_eq v b hb := by
    choose w hw using fun i => IsBlockLattice.exists_div_eq (v i) b hb
    exact ⟨w, funext hw⟩

variable [Div V] [NatCast V]

/-- The law at `b` gives `F^(b c) ∘ I_b = I_b ∘ F^c`. -/
private theorem ScaleLaw.iterate {F : (V → A) → V → A} {b : ℕ} (h : ScaleLaw F b) (c : ℕ)
    (x : V → A) : F^[b * c] (inflate b x) = inflate b (F^[c] x) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, h,
      Function.iterate_succ_apply']

variable [IsBlockLattice V]

private theorem inflate_inflate (b c : ℕ) (x : V → A) :
    inflate b (inflate c x) = inflate (b * c) x := by
  funext v
  simp only [inflate, IsBlockLattice.div_div_natCast]

private theorem inflate_injective {b : ℕ} (hb : 1 ≤ b) :
    Function.Injective (inflate b : (V → A) → V → A) := by
  intro x y h
  funext v
  obtain ⟨w, rfl⟩ := IsBlockLattice.exists_div_eq v b hb
  exact congrFun h w

private theorem ScaleLaw.mul {F : (V → A) → V → A} {b c : ℕ} (hb : ScaleLaw F b)
    (hc : ScaleLaw F c) : ScaleLaw F (b * c) := by
  intro x
  rw [← inflate_inflate, hb.iterate, hc, inflate_inflate]

private theorem ScaleLaw.of_mul {F : (V → A) → V → A} {b c : ℕ} (hb1 : 1 ≤ b)
    (hb : ScaleLaw F b) (hbc : ScaleLaw F (b * c)) : ScaleLaw F c := by
  intro x
  apply inflate_injective hb1
  rw [← hb.iterate, inflate_inflate, hbc, ← inflate_inflate]

private theorem scaleLaw_one (F : (V → A) → V → A) : ScaleLaw F 1 := by
  have h1 : ∀ x : V → A, inflate 1 x = x := by
    intro x
    apply inflate_injective (A := A) (le_refl 1)
    rw [inflate_inflate, one_mul]
  intro x
  rw [h1, h1, Function.iterate_one]

/-- The scales of a rule: the integers `b ≥ 1` at which the scale law holds. They contain 1 and
are closed under multiplication, so they form a submonoid of the natural numbers. -/
def scaleSet (F : (V → A) → V → A) : Submonoid ℕ where
  carrier := {b | 1 ≤ b ∧ ScaleLaw F b}
  one_mem' := ⟨le_rfl, scaleLaw_one F⟩
  mul_mem' hb hc := ⟨Nat.mul_pos hb.1 hc.1, hb.2.mul hc.2⟩

/-- **Products and quotients of scales.** When `b` is a scale of the rule `F`, the product `b * c`
is a scale if and only if `c` is one. -/
theorem mul_mem_scaleSet_iff {F : (V → A) → V → A} {b c : ℕ} (hb : b ∈ scaleSet F) :
    b * c ∈ scaleSet F ↔ c ∈ scaleSet F :=
  ⟨fun hbc => ⟨Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact absurd hbc.1 (by simp)),
    hb.2.of_mul hb.1 hbc.2⟩, mul_mem hb⟩

/-- **The shape of the set of scales.** For every rule on `V → A`, over any alphabet and in any
dimension, the only scale is 1, or the scales are all powers of one integer `g ≥ 2`, or there are
two multiplicatively independent scales. -/
theorem scaleSet_trichotomy (F : (V → A) → V → A) :
    scaleSet F = ⊥ ∨ (∃ g, 2 ≤ g ∧ scaleSet F = Submonoid.powers g) ∨
      ∃ a ∈ scaleSet F, ∃ b ∈ scaleSet F, 2 ≤ a ∧ 2 ≤ b ∧ MultIndep a b := by
  classical
  by_cases h1 : scaleSet F = ⊥
  · exact Or.inl h1
  by_cases h3 : ∃ a ∈ scaleSet F, ∃ b ∈ scaleSet F, 2 ≤ a ∧ 2 ≤ b ∧ MultIndep a b
  · exact Or.inr (Or.inr h3)
  refine Or.inr (Or.inl ?_)
  have hex : ∃ g, g ∈ scaleSet F ∧ 2 ≤ g := by
    by_contra hno
    push Not at hno
    refine h1 ((Submonoid.eq_bot_iff_forall _).2 fun b hb => ?_)
    have := hno b hb
    have := hb.1
    omega
  obtain ⟨hgS, hg2⟩ := Nat.find_spec hex
  have hmin : ∀ b ∈ scaleSet F, 2 ≤ b → Nat.find hex ≤ b := fun b hb hb2 =>
    Nat.find_min' hex ⟨hb, hb2⟩
  generalize Nat.find hex = g at hgS hg2 hmin
  refine ⟨g, hg2, le_antisymm ?_ (Submonoid.powers_le.2 hgS)⟩
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hb
    by_cases hb1 : b = 1
    · exact hb1 ▸ one_mem _
    have hb2 : 2 ≤ b := by have := hb.1; omega
    have hdep : ¬ MultIndep b g := fun h => h3 ⟨b, hb, g, hgS, hb2, hg2, h⟩
    obtain ⟨m, n, hmn, hne⟩ : ∃ m n : ℕ, b ^ m = g ^ n ∧ ¬(m = 0 ∧ n = 0) := by
      simpa [MultIndep] using hdep
    have hm : m ≠ 0 := by
      rintro rfl
      refine hne ⟨rfl, ?_⟩
      by_contra hn
      have := Nat.one_lt_pow hn (show 1 < g by omega)
      rw [← hmn, pow_zero] at this
      omega
    have hle : m ≤ n := by
      have h1 : g ^ m ≤ g ^ n := hmn ▸ Nat.pow_le_pow_left (hmin b hb hb2) m
      exact (Nat.pow_le_pow_iff_right (by omega)).1 h1
    have hdvd : g ∣ b := (Nat.pow_dvd_pow_iff hm).1 (hmn ▸ pow_dvd_pow g hle)
    obtain ⟨c, rfl⟩ := hdvd
    have hc : c ∈ scaleSet F := (mul_mem_scaleSet_iff hgS).1 hb
    have hlt : c < g * c := by
      have := hc.1
      nlinarith
    exact mul_mem (Submonoid.mem_powers g) (ih c hlt hc)

end D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
