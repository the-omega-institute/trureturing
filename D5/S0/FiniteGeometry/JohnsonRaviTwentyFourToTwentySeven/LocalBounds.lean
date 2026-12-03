/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LocalBounds
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LocalBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local score bounds from the difference set, Turán's theorem, and omitted shifts. -/

import D5.S0.FiniteGeometry.JohnsonRaviElevenShiftMaximum
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Local score bounds from the difference set, Turán's theorem, and omitted shifts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven

open Finset Module
open scoped BigOperators Pointwise

private theorem ternary_span_singleton {V : Type*} [AddCommGroup V] [Module F V]
    {v x : V} (hx : x ∈ Submodule.span F {v}) : x = 0 ∨ x = v ∨ x = -v := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have ha : a = 0 ∨ a = 1 ∨ a = -1 :=
    (by decide +kernel : ∀ a : F, a = 0 ∨ a = 1 ∨ a = -1) a
  rcases ha with rfl | rfl | rfl <;> simp

private theorem quotient_injOn_of_missing_difference {V : Type*}
    [AddCommGroup V] [Module F V] [DecidableEq V] (B : Finset V)
    {v : V} (hv : v ∉ B - B) :
    Set.InjOn (Submodule.span F {v}).mkQ B := by
  intro x hx y hy hxy
  have hline : x - y ∈ Submodule.span F {v} :=
    (Submodule.Quotient.eq _).mp hxy
  rcases ternary_span_singleton hline with h | h | h
  · exact sub_eq_zero.mp h
  · exact (hv (Finset.mem_sub.mpr ⟨x, hx, y, hy, h⟩)).elim
  · exact (hv (Finset.mem_sub.mpr ⟨y, hy, x, hx,
      by rw [← neg_sub, h, neg_neg]⟩)).elim

private theorem card_image_sub_le {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [DecidableEq V] [DecidableEq W]
    (q : V →ₗ[F] W) (B : Finset V) :
    (B.image q - B.image q).card ≤ (B - B).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := q) (s := B - B))
  intro w hw
  obtain ⟨_, hx, _, hy, rfl⟩ := Finset.mem_sub.mp hw
  obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨x - y, Finset.mem_sub.mpr ⟨x, hxB, y, hyB, rfl⟩,
    map_sub q x y⟩

universe u

/-- Ten points in a finite ternary vector space determine at least 27 differences. -/
private theorem card_sub_self_ge_twentyseven {V : Type u} [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] (B : Finset V) (hB : 10 ≤ B.card) :
    27 ≤ (B - B).card := by
  classical
  suffices descent : ∀ d : ℕ, ∀ (W : Type u) [AddCommGroup W] [Module F W]
      [Fintype W] [DecidableEq W] (C : Finset W),
      finrank F W = d → 10 ≤ C.card → 27 ≤ (C - C).card by
    exact descent _ V B rfl hB
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro W _ _ _ _ C hdim hC
    have hcard : Fintype.card W = 3 ^ d := by
      rw [Module.card_eq_pow_finrank (K := F), hdim, ZMod.card]
    have hdim3 : 3 ≤ d := by
      by_contra! hd
      have hcap := C.card_le_univ
      rw [hcard] at hcap
      have hpow := Nat.pow_le_pow_right (n := 3) (by decide) (show d ≤ 2 by omega)
      norm_num at hpow
      omega
    by_contra! hdiff
    have hlarge : 27 ≤ Fintype.card W := by
      rw [hcard]
      exact Nat.pow_le_pow_right (n := 3) (by decide) hdim3
    have hne : C - C ≠ univ := by
      intro h
      rw [h, Finset.card_univ] at hdiff
      omega
    obtain ⟨v, _, hv⟩ := Finset.not_subset.mp (fun h => hne (eq_univ_iff_forall.mpr
      fun x => h (mem_univ x)))
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < C.card)
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hv (Finset.mem_sub.mpr ⟨x, hx, x, hx, sub_self x⟩)
    let L : Submodule F W := Submodule.span F {v}
    let : Finite (W ⧸ L) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective L)
    let : Fintype (W ⧸ L) := Fintype.ofFinite _
    let : Module.Finite F W := Module.Finite.of_finite
    have hq := L.finrank_quotient_add_finrank
    rw [show finrank F L = 1 from finrank_span_singleton hv0, hdim] at hq
    have himage : (C.image L.mkQ).card = C.card :=
      Finset.card_image_iff.mpr (quotient_injOn_of_missing_difference C hv)
    by_cases hd : d = 3
    · have hquot : Fintype.card (W ⧸ L) = 9 := by
        rw [Module.card_eq_pow_finrank (K := F), ZMod.card,
          show finrank F (W ⧸ L) = 2 by omega]
        decide
      have hcap := (C.image L.mkQ).card_le_univ
      omega
    · have hlower := ih _ (by omega : finrank F (W ⧸ L) < d) (W ⧸ L)
        (C.image L.mkQ) rfl (himage ▸ hC)
      exact (not_le_of_gt hdiff) (hlower.trans (card_image_sub_le L.mkQ C))

private def allowedGraph {V : Type*} [AddCommGroup V] [DecidableEq V]
    (S B : Finset V) (hneg : ∀ a ∈ S, -a ∈ S) : SimpleGraph B where
  Adj x y := x ≠ y ∧ (y.val - x.val) ∈ S
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, by simpa only [neg_sub] using hneg _ h.2⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

private instance {V : Type*} [AddCommGroup V] [DecidableEq V]
    (S B : Finset V) (hneg : ∀ a ∈ S, -a ∈ S) :
    DecidableRel (allowedGraph S B hneg).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private theorem allowedGraph_cliqueFree {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] (S B : Finset V) (hS : S.card < 27) (hzero : 0 ∈ S)
    (hneg : ∀ a ∈ S, -a ∈ S) : (allowedGraph S B hneg).CliqueFree 10 := by
  intro C hC
  obtain ⟨hclique, hsize⟩ := (SimpleGraph.isNClique_iff (allowedGraph S B hneg)).mp hC
  let U := C.map ⟨Subtype.val, Subtype.val_injective⟩
  have hU : 10 ≤ U.card := by simp [U, hsize]
  have hsub : U - U ⊆ S := by
    intro a ha
    obtain ⟨y, hy, x, hx, rfl⟩ := Finset.mem_sub.mp ha
    obtain ⟨y, hyC, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_map.mp hx
    by_cases heq : x = y
    · subst y
      simpa only [sub_self] using hzero
    · exact (hclique hxC hyC heq).2
  exact (not_le_of_gt hS) ((card_sub_self_ge_twentyseven U hU).trans (card_le_card hsub))

private theorem shiftTripleCount_eq_card_add_twice_edges {V : Type*} [AddCommGroup V]
    [DecidableEq V] (S B : Finset V) (hzero : 0 ∈ S)
    (hneg : ∀ a ∈ S, -a ∈ S) :
    shiftTripleCount S B = B.card + 2 * (allowedGraph S B hneg).edgeFinset.card := by
  classical
  let G := allowedGraph S B hneg
  let : DecidableRel G.Adj := inferInstanceAs (DecidableRel (allowedGraph S B hneg).Adj)
  let T := ((S.erase 0) ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2
  let f (d : G.Dart) : T :=
    ⟨(d.snd.val - d.fst.val, d.fst.val, d.snd.val), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (fun he => d.adj.1 (Subtype.ext he.symm)),
          d.adj.2⟩, Finset.mem_product.mpr ⟨d.fst.property, d.snd.property⟩⟩,
        sub_add_cancel _ _⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro d d' h
      apply SimpleGraph.Dart.ext
      apply Prod.ext
      · exact Subtype.ext (congrArg (fun p : T => p.val.2.1) h)
      · exact Subtype.ext (congrArg (fun p : T => p.val.2.2) h)
    · rintro ⟨⟨a, x, y⟩, hp⟩
      obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hxy⟩ := Finset.mem_product.mp hm
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      obtain ⟨ha0, haS⟩ := Finset.mem_erase.mp ha
      have hsub : y - x = a := eq_sub_of_add_eq hs |>.symm
      let d : G.Dart := ⟨(⟨x, hx⟩, ⟨y, hy⟩),
        ⟨fun he => ha0 (by
          have hxy' : x = y := congrArg Subtype.val he
          change a = 0
          rw [← hsub, hxy', sub_self]), by
          change y - x ∈ S
          rwa [hsub]⟩⟩
      exact ⟨d, Subtype.ext (Prod.ext hsub rfl)⟩
  have hT := Fintype.card_congr (Equiv.ofBijective f hf)
  rw [Fintype.card_coe, SimpleGraph.dart_card_eq_twice_card_edges] at hT
  have hsum := Finset.sum_erase_add S (shiftCount B) hzero
  rw [shiftCount_zero, ← shiftTripleCount_eq_sum_shiftCount,
    ← shiftTripleCount_eq_sum_shiftCount] at hsum
  change T.card + B.card = _ at hsum
  change shiftTripleCount S B = B.card + 2 * G.edgeFinset.card
  omega

private theorem turan_nine_occupancy (m : Fin 28) :
    m.val + 2 * ((m.val ^ 2 - (m.val % 9) ^ 2) * 8 / 18 + (m.val % 9).choose 2) =
      m.val ^ 2 - 2 * omittedMin m.val := by
  revert m
  decide +kernel

/-- The upper bound for zero-containing, negation-closed 25-shift sets at occupancy at most 27. -/
theorem twentyfive_small_occupancy_upper {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] (S B : Finset V) (hS : S.card = 25) (hzero : 0 ∈ S)
    (hneg : ∀ a ∈ S, -a ∈ S) (hB : B.card ≤ 27) :
    shiftTripleCount S B ≤ B.card ^ 2 - 2 * omittedMin B.card := by
  have hfree : (allowedGraph S B hneg).CliqueFree (9 + 1) :=
    allowedGraph_cliqueFree S B (by omega) hzero hneg
  have hT := hfree.card_edgeFinset_le
  rw [Fintype.card_coe, SimpleGraph.turanNumber_eq] at hT
  rw [shiftTripleCount_eq_card_add_twice_edges S B hzero hneg]
  have h := turan_nine_occupancy ⟨B.card, by omega⟩
  dsimp only at h
  omega

/-- The omitted-shift upper bound on a 27-shift score in a rank-four ternary fiber. -/
private theorem twentyseven_rankFour_upper {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] (hV : finrank F V = 4)
    (S B : Finset V) (hS : S.card = 27) :
    shiftTripleCount S B ≤ B.card ^ 2 - 54 * omittedOverlapMin 81 B.card := by
  have hcard : Fintype.card V = 81 := by
    rw [Module.card_eq_pow_finrank (K := F), hV, ZMod.card]
    decide
  have h := shiftTripleCount_add_omittedOverlapMin_le S B
  rw [hcard, hS] at h
  omega

private theorem rankFour_occupancy_formula (m : Fin 82) :
    m.val ^ 2 - 54 * omittedOverlapMin 81 m.val =
      27 * (m.val - m.val % 27) + (m.val % 27) ^ 2 := by
  revert m
  decide +kernel

/-- The same rank-four fiber bound in the residue form used in Problem 7.1. -/
theorem twentyseven_rankFour_residue_upper {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] (hV : finrank F V = 4)
    (S B : Finset V) (hS : S.card = 27) :
    shiftTripleCount S B ≤ 27 * (B.card - B.card % 27) + (B.card % 27) ^ 2 := by
  have hcap := B.card_le_univ
  rw [Module.card_eq_pow_finrank (K := F), ZMod.card, hV] at hcap
  change B.card ≤ 81 at hcap
  have h := rankFour_occupancy_formula ⟨B.card, by omega⟩
  exact (twentyseven_rankFour_upper hV S B hS).trans_eq h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
