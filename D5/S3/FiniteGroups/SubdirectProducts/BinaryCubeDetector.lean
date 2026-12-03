/- GID: D5/S3/FiniteGroups/SubdirectProducts/BinaryCubeDetector
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/SubdirectProducts/BinaryCubeDetector
   mirror-E: none(waiver:pure-group-theory)
   anchors: []
   utility: none
   digest: Two overlapping pair projections turn universal binary cancellation into a character. -/

import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.FinCases

/-! A subgroup of the cube is represented as a subgroup of `B × B × B`,
with coordinates `t.1`, `t.2.1`, `t.2.2`. Only the first-third and
second-third pair projections are required. No finite simple group or
conjugacy-class data enter these statements. -/

set_option autoImplicit false

namespace D5.S3.FiniteGroups.SubdirectProducts.BinaryCubeDetector

open Finset

variable {B : Type*} [Group B]

/-- Independent lifts and their product force multiplicativity of a cancelling readout. -/
theorem cancellation_to_additive (T : Subgroup (B × B × B)) (f : B → ZMod 2)
    (h13 : Function.Surjective (fun t : T => (t.val.1, t.val.2.2)))
    (h23 : Function.Surjective (fun t : T => (t.val.2.1, t.val.2.2)))
    (hcancel : ∀ t ∈ T, f t.1 + f t.2.1 + f t.2.2 = 0) :
    ∀ u v, f (u * v) = f u + f v := by
  have h1 : f 1 = 0 := by
    simpa only [Prod.fst_one, Prod.snd_one, ZModModule.add_self, zero_add] using
      hcancel 1 T.one_mem
  intro u v
  obtain ⟨a, ha⟩ := h23 (1, u)
  obtain ⟨b, hb⟩ := h13 (1, v)
  have ha2 : a.val.2.1 = 1 := congrArg Prod.fst ha
  have ha3 : a.val.2.2 = u := congrArg Prod.snd ha
  have hb1 : b.val.1 = 1 := congrArg Prod.fst hb
  have hb3 : b.val.2.2 = v := congrArg Prod.snd hb
  have hx := hcancel a.val a.property
  have hy := hcancel b.val b.property
  have hxy := hcancel (a.val * b.val) (T.mul_mem a.property b.property)
  simp only [ha2, ha3, h1, add_zero] at hx
  simp only [hb1, hb3, h1, zero_add] at hy
  have hx' : f a.val.1 = f u := by
    simpa using (eq_neg_of_add_eq_zero_left hx)
  have hy' : f b.val.2.1 = f v := by
    simpa using (eq_neg_of_add_eq_zero_left hy)
  simp only [Prod.fst_mul, Prod.snd_mul, ha2, hb1, ha3, hb3,
    mul_one, one_mul, hx', hy'] at hxy
  simpa [add_comm] using (eq_neg_of_add_eq_zero_right hxy)

private theorem character_support_card [Finite B] (f : B → ZMod 2)
    (hn : f ≠ 0) (hm : ∀ u v, f (u * v) = f u + f v) :
    2 * Nat.card {x // f x = 1} = Nat.card B := by
  classical
  have h1 : f 1 = 0 := by
    simpa only [one_mul, add_eq_left] using (hm 1 1).symm
  let := Fintype.ofFinite B
  let χ : B →* Multiplicative (ZMod 2) :=
    { toFun := fun x => Multiplicative.ofAdd (f x)
      map_one' := h1
      map_mul' := hm }
  have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  obtain ⟨a, ha⟩ : ∃ a, f a ≠ 0 := by
    by_contra h
    apply hn
    funext x
    exact not_not.mp (not_exists.mp h x)
  have ha1 : f a = 1 := (hcases (f a)).resolve_left ha
  have hsurj : Function.Surjective χ := by
    intro c
    rcases hcases (Multiplicative.toAdd c) with hc | hc
    · exact ⟨1, h1.trans hc.symm⟩
    · exact ⟨a, ha1.trans hc.symm⟩
  have he := MonoidHom.card_fiber_eq_of_mem_range χ
    (x := (1 : Multiplicative (ZMod 2))) (y := Multiplicative.ofAdd 1)
    ⟨1, χ.map_one⟩ ⟨a, ha1⟩
  change #{x | f x = 0} = #{x | f x = 1} at he
  have hk : Nat.card χ.ker = Nat.card {x // f x = 1} := by
    change Nat.card {x // f x = 0} = Nat.card {x // f x = 1}
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using he
  have hc := Subgroup.card_ker_mul_card_of_surjective hsurj
  rw [hk] at hc
  simpa [Nat.card_eq_fintype_card, Nat.mul_comm] using hc

/-- An unbalanced nonzero binary readout detects a tuple in any such subgroup. -/
theorem exists_detected_tuple [Finite B] (T : Subgroup (B × B × B))
    (f : B → ZMod 2)
    (h13 : Function.Surjective (fun t : T => (t.val.1, t.val.2.2)))
    (h23 : Function.Surjective (fun t : T => (t.val.2.1, t.val.2.2)))
    (hn : f ≠ 0)
    (hcard : 2 * Nat.card {x // f x = 1} ≠ Nat.card B) :
    ∃ t ∈ T, f t.1 + f t.2.1 + f t.2.2 ≠ 0 := by
  classical
  by_contra h
  push Not at h
  exact hcard (character_support_card f hn
    (cancellation_to_additive T f h13 h23 h))

end D5.S3.FiniteGroups.SubdirectProducts.BinaryCubeDetector
