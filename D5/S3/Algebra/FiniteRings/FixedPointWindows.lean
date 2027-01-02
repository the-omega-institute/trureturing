/- GID: D5/S3/Algebra/FiniteRings/FixedPointWindows
   generality: G
   mirror-B: D5/B/S3/Algebra/FiniteRings/FixedPointWindows
   mirror-E: none(waiver:symbolic-fixed-point-count)
   anchors: []
   utility: none
   digest: Coordinatewise affine maps with a fixed point in a window, counted by its shadows. -/

import D5.S3.Algebra.AxiswiseAffineIdempotents
import Mathlib.Algebra.Field.Basic
import Mathlib.Order.Restriction
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination

/-!
# Fixed points in a window

A coordinatewise affine map over a field is the identity on the axes that carry a fixed
point with slope one. On each remaining axis the slope and the unique fixed value determine
the map. The maps with a fixed point in a window therefore correspond to a set of axes,
slopes other than one on these axes, and a point of the shadow of the window on them.
-/

set_option autoImplicit false

namespace D5.S3.Algebra.FiniteRings.FixedPointWindows

open AxiswiseAffineIdempotents

variable {I K : Type*} [Field K]

/-- Moving axes, slopes other than one on them, and a point of the shadow of the window. -/
private abbrev Code (W : Set (I → K)) : Type _ :=
  Σ J : Finset I, (J → {a : K // a ≠ 1}) × (J.restrict '' W : Set (J → K))

open Classical in
/-- The map that is the identity off `J` and has slope `a` and fixed value `u` on `J`. -/
private noncomputable def decode {J : Finset I} (a : J → {a : K // a ≠ 1}) (u : J → K) :
    I → K × K :=
  fun i => if h : i ∈ J then ((a ⟨i, h⟩ : K), (1 - a ⟨i, h⟩) * u ⟨i, h⟩) else (1, 0)

private theorem mem_iff_slope {J : Finset I} (a : J → {a : K // a ≠ 1}) (u : J → K) (i : I) :
    i ∈ J ↔ (decode a u i).1 ≠ 1 := by
  by_cases h : i ∈ J
  · simpa [decode, h] using (a ⟨i, h⟩).2
  · simp [decode, h]

private theorem act_decode {J : Finset I} (a : J → {a : K // a ≠ 1}) (x : I → K) :
    act (decode a (J.restrict x)) x = x := by
  funext i
  by_cases h : i ∈ J
  · simp only [act, decode, h, dite_true, Finset.restrict]
    ring
  · simp [act, decode, h]

private noncomputable def toMap (W : Set (I → K)) (c : Code W) :
    {P : I → K × K // ∃ x ∈ W, act P x = x} :=
  ⟨decode c.2.1 c.2.2, by
    obtain ⟨J, a, _, x, hx, rfl⟩ := c
    exact ⟨x, hx, act_decode a x⟩⟩

private theorem toMap_injective (W : Set (I → K)) : Function.Injective (toMap W) := by
  rintro ⟨J, a, u, hu⟩ ⟨J', a', u', hu'⟩ h
  replace h : decode a u = decode a' u' := congrArg Subtype.val h
  obtain rfl : J = J' := by
    ext i
    rw [mem_iff_slope a u, mem_iff_slope a' u', h]
  have slope : a = a' := by
    funext i
    simpa [decode, Subtype.ext_iff] using congrArg Prod.fst (congrFun h i)
  subst slope
  have value : u = u' := by
    funext i
    have he := congrArg Prod.snd (congrFun h i)
    simp only [decode, i.2, dite_true] at he
    exact mul_left_cancel₀ (sub_ne_zero.mpr (a i).2.symm) he
  subst value
  rfl

private theorem toMap_surjective [Finite I] (W : Set (I → K)) :
    Function.Surjective (toMap W) := by
  classical
  have := Fintype.ofFinite I
  rintro ⟨P, x, hx, h⟩
  refine ⟨⟨Finset.univ.filter fun i => (P i).1 ≠ 1, fun i => ⟨(P i).1, (Finset.mem_filter.mp i.2).2⟩,
    Finset.restrict _ x, x, hx, rfl⟩, Subtype.ext (funext fun i => ?_)⟩
  have hi : (P i).1 * x i + (P i).2 = x i := congrFun h i
  by_cases ha : (P i).1 = 1
  · have hb : (P i).2 = 0 := by simpa [ha] using hi
    simp [toMap, decode, ha, Prod.ext_iff, hb]
  · refine Prod.ext (by simp [toMap, decode, ha]) ?_
    simp only [toMap, decode, Finset.mem_filter, Finset.mem_univ, true_and, ha, ne_eq,
      not_false_eq_true, dite_true, Finset.restrict]
    linear_combination -hi

/-- Over a finite field with `q` elements, the coordinatewise affine maps with a fixed point
in `W` number `(q - 1) ^ |J|` times the size of the shadow of `W` on `J`, summed over all
sets `J` of axes. -/
theorem card_fixedPoint_in_window [Fintype I] [Fintype K] (W : Set (I → K)) :
    Nat.card {P : I → K × K // ∃ x ∈ W, act P x = x} =
      ∑ J : Finset I, (Fintype.card K - 1) ^ J.card * (J.restrict '' W).ncard := by
  classical
  rw [← Nat.card_eq_of_bijective (toMap W) ⟨toMap_injective W, toMap_surjective W⟩,
    Nat.card_sigma]
  refine Finset.sum_congr rfl fun J _ => ?_
  have slopes : Nat.card {a : K // a ≠ 1} = Fintype.card K - 1 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun a : K => a = 1)]
  rw [Nat.card_prod, Nat.card_fun, slopes, Nat.card_eq_fintype_card (α := J), Fintype.card_coe,
    Set.ncard_def, Nat.card_coe_set_eq]
  rfl

end D5.S3.Algebra.FiniteRings.FixedPointWindows
