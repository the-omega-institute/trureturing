/- GID: D5/S3/Combinatorics/GroupActions/AffinePairs/LoadStabilisers
   generality: I
   mirror-B: D5/B/S3/Combinatorics/GroupActions/AffinePairs/LoadStabilisers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Affine maps that preserve the binary load or a binary coordinate, and extremal pairs. -/

import D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Maps that preserve the load, and pairs of extremal load

The words have `n` digits in the field with four elements.

* `load_invariant_iff`: an invertible affine map over the field preserves the load of all pairs iff
  it permutes the coordinates.
* `im_invariant_iff`: an invertible affine map over the field preserves the second binary coordinate
  of every digit iff it is a translation by a word with digits `0` and `1`.
* `constant_difference_extremes`: on the orbit of the pairs with a nonzero constant difference, one
  pair has load `0` and two pairs have load `3 n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.GroupActions.AffinePairs.LoadStabilisers

open MulAction QuadraticAlgebra
open DifferenceOrbits DigitLoad
open D5.S3.Quantum.Algebra.AffineWalsh

variable {ι : Type*} [Fintype ι]

private theorem digitLoad_eq_zero (u v : Scalar) :
    digitLoad u v = 0 ↔ (u = 0 ∨ u = ω + 1) ∧ v = 0 := by
  revert u v; decide +kernel

private theorem digitLoad_eq_three (u v : Scalar) :
    digitLoad u v = 3 ↔ (u = 1 ∨ u = ω) ∧ v = ω + 1 := by
  revert u v; decide +kernel

private theorem digitLoad_le (u v : Scalar) : digitLoad u v ≤ 3 := by
  revert u v; decide +kernel

private theorem load_eq_zero (p : (ι → Scalar) × (ι → Scalar)) :
    load p = 0 ↔ ∀ i, (p.1 i = 0 ∨ p.1 i = ω + 1) ∧ p.2 i = 0 := by
  simp only [load, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, digitLoad_eq_zero]

private theorem load_eq_max (p : (ι → Scalar) × (ι → Scalar)) :
    load p = 3 * Fintype.card ι ↔ ∀ i, (p.1 i = 1 ∨ p.1 i = ω) ∧ p.2 i = ω + 1 := by
  have h : 3 * Fintype.card ι = ∑ _i : ι, 3 := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [load, h, Finset.sum_eq_sum_iff_of_le fun i _ => digitLoad_le _ _]
  simp only [Finset.mem_univ, true_implies, digitLoad_eq_three]

/-- The loads of `(0, v)` and `(0, ω • v)` add up to `2` iff one digit of `v` is `1` and all other
digits are `0`. -/
private theorem eq_single_of_load [DecidableEq ι] (v : ι → Scalar) :
    load (0, v) + load (0, (ω : Scalar) • v) = 2 ↔ ∃ i, v = Pi.single i 1 := by
  have hsum : load (0, v) + load (0, (ω : Scalar) • v) =
      ∑ i, (digitLoad 0 (v i) + digitLoad 0 (ω * v i)) := by
    rw [Finset.sum_add_distrib]; rfl
  have key : ∀ a : Scalar, digitLoad 0 a + digitLoad 0 (ω * a) = 0 ∧ a = 0 ∨
      digitLoad 0 a + digitLoad 0 (ω * a) = 2 ∧ a = 1 ∨
      digitLoad 0 a + digitLoad 0 (ω * a) = 3 ∧ a ≠ 0 := by decide +kernel
  rw [hsum]
  constructor
  · intro hv
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      rw [Finset.sum_eq_zero fun i _ => ?_] at hv
      · exact absurd hv (by decide)
      · rw [h i]; decide +kernel
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hv
    have h1 : ∑ k ∈ Finset.univ.erase i, (digitLoad 0 (v k) + digitLoad 0 (ω * v k)) = 0 ∧
        v i = 1 := by
      rcases key (v i) with ⟨-, h⟩ | ⟨h, h'⟩ | ⟨h, -⟩
      · exact absurd h hi
      · exact ⟨by omega, h'⟩
      · omega
    refine ⟨i, funext fun k => ?_⟩
    rcases eq_or_ne k i with rfl | hk
    · rw [Pi.single_eq_same, h1.2]
    · rw [Pi.single_eq_of_ne hk]
      have h2 := Finset.sum_eq_zero_iff.1 h1.1 k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
      rcases key (v k) with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · omega
      · omega
  · rintro ⟨i, rfl⟩
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]; decide +kernel
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk]; decide +kernel
    · intro h
      exact absurd (Finset.mem_univ i) h

/-- Let `g` be a map `w ↦ h w + t` on words, where `h` is an invertible linear map over the field
with four elements. The map preserves the load of every pair of words iff it is a permutation of the
coordinates. It is not enough that `h` is additive. The map that exchanges the two bits of every
digit is additive and preserves every load. -/
theorem load_invariant_iff (g : Equiv.Perm (ι → Scalar))
    (hg : g ∈ affineGroup ((ι → Scalar) ≃ₗ[Scalar] (ι → Scalar)) (ι → Scalar)) :
    (∀ x y, load (g x, g y) = load (x, y)) ↔ ∃ σ : Equiv.Perm ι, ∀ w, g w = w ∘ σ := by
  classical
  obtain ⟨h, t, e⟩ := hg
  replace e : ∀ w, g w = h w + t := e
  constructor
  · intro hl
    have ht : t = 0 := by
      have h0 : load (g 0, g 0) = 0 := by
        rw [hl, load_eq_zero]
        exact fun i => ⟨Or.inl rfl, rfl⟩
      have h1 : g 0 = 0 := funext fun i => ((load_eq_zero _).1 h0 i).2
      rwa [e, map_zero, zero_add] at h1
    subst ht
    have hq : ∀ v, load (0, h v) = load (0, v) := fun v => by
      have h1 := hl 0 v
      rwa [e, e, map_zero, add_zero, add_zero] at h1
    have hs : ∀ j, ∃ i, h (Pi.single j 1) = Pi.single i 1 := fun j => by
      rw [← eq_single_of_load, hq, ← map_smul, hq, eq_single_of_load]
      exact ⟨j, rfl⟩
    choose τ hτ using hs
    have hinj : Function.Injective τ := fun j k hjk => by
      have h1 : (Pi.single j 1 : ι → Scalar) = Pi.single k 1 :=
        h.injective ((hτ j).trans (hjk ▸ (hτ k).symm))
      by_contra hne
      have h2 := congrFun h1 j
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h2
      exact one_ne_zero h2
    let σ : Equiv.Perm ι := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
    have h3 : ∀ j (a : Scalar), h (Pi.single j a) = Pi.single (σ j) a := fun j a => by
      have h4 : ∀ k, (Pi.single k a : ι → Scalar) = a • Pi.single k 1 := fun k => by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h4, h4, map_smul, hτ]; rfl
    refine ⟨σ.symm, fun w => ?_⟩
    rw [e, add_zero]
    conv_lhs => rw [← Finset.univ_sum_single w, map_sum]
    simp only [h3]
    rw [← Equiv.sum_comp σ.symm]
    simp only [Equiv.apply_symm_apply]
    exact Finset.univ_sum_single (w ∘ σ.symm)
  · rintro ⟨σ, hσ⟩ x y
    rw [hσ, hσ]
    exact Equiv.sum_comp σ fun i => digitLoad (x i) (y i)

omit [Fintype ι] in
/-- Let `g` be a map `w ↦ h w + t` on words, where `h` is an invertible linear map over the field
with four elements. The map preserves the coordinate `im` of every digit of every word iff it is a
translation by a word whose digits are `0` and `1`. For words with `n` digits there are `2 ^ n` such
maps. It is not enough that `h` is additive. The map that sends every digit `a + b * ω` to
`(a + b) + b * ω` is additive and preserves `im`. -/
theorem im_invariant_iff :
    (∀ g ∈ affineGroup ((ι → Scalar) ≃ₗ[Scalar] (ι → Scalar)) (ι → Scalar),
      (∀ w i, (g w i).im = (w i).im) ↔
        ∃ t : ι → Scalar, (∀ i, t i = 0 ∨ t i = 1) ∧ ∀ w, g w = w + t) ∧
    (Finite ι → Nat.card {g : Equiv.Perm (ι → Scalar) //
      g ∈ affineGroup ((ι → Scalar) ≃ₗ[Scalar] (ι → Scalar)) (ι → Scalar) ∧
        ∀ w i, (g w i).im = (w i).im} = 2 ^ Nat.card ι) := by
  have h01 : ∀ a : Scalar, a.im = 0 ↔ a = 0 ∨ a = 1 := by decide +kernel
  have main : ∀ g ∈ affineGroup ((ι → Scalar) ≃ₗ[Scalar] (ι → Scalar)) (ι → Scalar),
      (∀ w i, (g w i).im = (w i).im) ↔
        ∃ t : ι → Scalar, (∀ i, t i = 0 ∨ t i = 1) ∧ ∀ w, g w = w + t := by
    rintro g ⟨h, t, e⟩
    replace e : ∀ w, g w = h w + t := e
    constructor
    · intro hi
      have ht : ∀ i, (t i).im = 0 := fun i => by
        have h1 := hi 0 i
        rwa [e, map_zero, zero_add] at h1
      have him : ∀ w i, (h w i).im = (w i).im := fun w i => by
        have h1 := hi w i
        rwa [e, Pi.add_apply, im_add, ht, add_zero] at h1
      have key : ∀ a b : Scalar, (ω * a).im = (ω * b).im → a.im = b.im → a = b := by
        decide +kernel
      refine ⟨t, fun i => (h01 _).1 (ht i), fun w => ?_⟩
      rw [e]
      refine congrArg (· + t) (funext fun i => key _ _ ?_ (him w i))
      have h1 := him ((ω : Scalar) • w) i
      rwa [map_smul] at h1
    · rintro ⟨t', ht, e'⟩ w i
      rw [e', Pi.add_apply, im_add, (h01 _).2 (ht i), add_zero]
  refine ⟨main, fun _ => ?_⟩
  let f : (ι → ZMod 2) → {g : Equiv.Perm (ι → Scalar) //
      g ∈ affineGroup ((ι → Scalar) ≃ₗ[Scalar] (ι → Scalar)) (ι → Scalar) ∧
        ∀ w i, (g w i).im = (w i).im} :=
    fun b => ⟨Equiv.addRight fun i => (⟨b i, 0⟩ : Scalar),
      ⟨1, _, fun w => by rw [one_smul]; rfl⟩, fun w i => by
        change (w i + (⟨b i, 0⟩ : Scalar)).im = (w i).im
        rw [im_add, add_zero]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro b b' h
      funext i
      have h1 := congrFun (congrArg (fun g => (g.1 : Equiv.Perm (ι → Scalar)) 0) h) i
      have h2 : (0 : Scalar) + ⟨b i, 0⟩ = 0 + ⟨b' i, 0⟩ := h1
      rw [zero_add, zero_add] at h2
      exact congrArg QuadraticAlgebra.re h2
    · rintro ⟨g, hg, h⟩
      obtain ⟨t, ht, e⟩ := (main g hg).1 h
      refine ⟨fun i => (t i).re, Subtype.ext (Equiv.ext fun w => ?_)⟩
      rw [e]
      exact congrArg (w + ·) (funext fun i => QuadraticAlgebra.ext rfl ((h01 _).2 (ht i)).symm)
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fun, Nat.card_zmod]

/-- Let all digits of `x - y` be equal to the same nonzero element. On the orbit of `(x, y)` under
the maps `w ↦ u • w + t` with a scalar `u ≠ 0`, the load is `0` only at the pair whose digits are
`(ω + 1, 0)`. It is `3 * n` exactly at the pair whose digits are `(1, ω + 1)` and at the pair whose
digits are `(ω, ω + 1)`. -/
theorem constant_difference_extremes (x y : ι → Scalar) (u : Scalarˣ)
    (h : x - y = fun _ => (u : Scalar)) :
    {p ∈ orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y) | load p = 0} =
      {(fun _ => ω + 1, 0)} ∧
    {p ∈ orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y) | load p = 3 * Fintype.card ι} =
      {(fun _ => 1, fun _ => ω + 1), (fun _ => ω, fun _ => ω + 1)} := by
  have hmem : ∀ p : (ι → Scalar) × (ι → Scalar),
      p ∈ orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y) ↔
        ∃ v : Scalarˣ, ∀ i, p.1 i = p.2 i + v := by
    rintro ⟨x', y'⟩
    rw [mem_orbit_pair_iff, h]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v * u, fun i => (sub_eq_iff_eq_add'.1 (congrFun hv i).symm)⟩
    · rintro ⟨v, hv⟩
      refine ⟨v * u⁻¹, funext fun i => ?_⟩
      change ((v * u⁻¹ : Scalarˣ) : Scalar) * u = x' i - y' i
      rw [Units.val_mul, Units.inv_mul_cancel_right]
      exact (sub_eq_iff_eq_add'.2 (hv i)).symm
  have hunit : ∀ a : Scalar, a ≠ 0 → ∃ v : Scalarˣ, (v : Scalar) = a := fun a ha =>
    ⟨Units.mk0 a ha, rfl⟩
  constructor
  · ext ⟨x', y'⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, hmem, load_eq_zero]
    constructor
    · rintro ⟨⟨v, hv⟩, h0⟩
      refine ⟨funext fun i => ((h0 i).1.resolve_left ?_), funext fun i => (h0 i).2⟩
      rw [hv i, (h0 i).2, zero_add]
      exact v.ne_zero
    · rintro ⟨rfl, rfl⟩
      obtain ⟨v, hv⟩ := hunit (ω + 1) (by decide +kernel)
      exact ⟨⟨v, fun _ => by rw [hv]; exact (zero_add _).symm⟩, fun _ => ⟨Or.inr rfl, rfl⟩⟩
  · ext ⟨x', y'⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, hmem,
      load_eq_max]
    constructor
    · rintro ⟨⟨v, hv⟩, h3⟩
      have key : ∀ a : Scalar, a ≠ 0 →
          (ω + 1 + a = 1 ∨ ω + 1 + a = ω ∨ ¬ (ω + 1 + a = 1 ∨ ω + 1 + a = ω)) := by decide +kernel
      have hx : ∀ i, x' i = ω + 1 + (v : Scalar) := fun i => by rw [hv i, (h3 i).2]
      have hy : y' = fun _ => ω + 1 := funext fun i => (h3 i).2
      rcases key v v.ne_zero with h | h | h
      · exact Or.inl ⟨funext fun i => (hx i).trans h, hy⟩
      · exact Or.inr ⟨funext fun i => (hx i).trans h, hy⟩
      · exact Or.inl ⟨funext fun i => absurd (hx i ▸ (h3 i).1) h, hy⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · obtain ⟨v, hv⟩ := hunit ω (by decide +kernel)
        have h1 : (1 : Scalar) = ω + 1 + ω := by decide +kernel
        exact ⟨⟨v, fun _ => h1.trans (congrArg (ω + 1 + ·) hv.symm)⟩, fun _ => ⟨Or.inl rfl, rfl⟩⟩
      · obtain ⟨v, hv⟩ := hunit 1 (by decide +kernel)
        have h1 : (ω : Scalar) = ω + 1 + 1 := by decide +kernel
        exact ⟨⟨v, fun _ => h1.trans (congrArg (ω + 1 + ·) hv.symm)⟩, fun _ => ⟨Or.inr rfl, rfl⟩⟩

end D5.S3.Combinatorics.GroupActions.AffinePairs.LoadStabilisers
