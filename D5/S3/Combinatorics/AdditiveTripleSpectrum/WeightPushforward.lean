/- GID: D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights]
   utility: none
   digest: An injective image pushes ordered difference weights forward by summing over difference fibers. -/

import D5.S3.Combinatorics.AdditiveTripleSpectrum.DifferenceWeights
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Group.Hom.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.AdditiveTripleSpectrum

section Differences

variable {G H : Type*} [AddGroup G] [AddGroup H] [DecidableEq G] [DecidableEq H]

private def pairDifference (p : G × G) : G := p.2 - p.1

/-- The possible differences of an ordered pair from a finite set. -/
def differenceSupport (T : Finset G) : Finset G :=
  (T ×ˢ T).image pairDifference

/-- Push the ordered-pair count through an additive map injective on the input set. -/
theorem differenceWeight_image_eq_sum (T : Finset G) (L : G →+ H)
    (hinj : Set.InjOn L (↑T : Set G)) (a : H) :
    differenceWeight (T.image L) a =
      ∑ d ∈ (differenceSupport T).filter (fun d => L d = a), differenceWeight T d := by
  let pairs := (T ×ˢ T).filter (fun p => L (pairDifference p) = a)
  have hcard : pairs.card = differenceWeight (T.image L) a := by
    unfold differenceWeight
    refine Finset.card_bij (fun p _ => (L p.1, L p.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpT, hpEq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hpT
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_image_of_mem L hx
      · exact Finset.mem_image_of_mem L hy
      · simpa only [pairDifference, map_sub] using hpEq
    · intro p hp q hq hpq
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      exact Prod.ext (hinj hp₁ hq₁ (congrArg Prod.fst hpq))
        (hinj hp₂ hq₂ (congrArg Prod.snd hpq))
    · intro p hp
      obtain ⟨hpT, hpEq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hpT
      obtain ⟨x, hxT, hxEq⟩ := Finset.mem_image.mp hx
      obtain ⟨y, hyT, hyEq⟩ := Finset.mem_image.mp hy
      refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxT, hyT⟩, ?_⟩,
        Prod.ext hxEq hyEq⟩
      simpa only [pairDifference, Prod.fst, Prod.snd, map_sub, hxEq, hyEq] using hpEq
  have hm : Set.MapsTo pairDifference (↑pairs : Set (G × G))
      (↑((differenceSupport T).filter (fun d => L d = a)) : Set G) := by
    intro p hp
    obtain ⟨hpT, hpEq⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpT, hpEq⟩
  rw [← hcard, Finset.card_eq_sum_card_fiberwise hm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdEq := (Finset.mem_filter.mp hd).2
  have hf : pairs.filter (fun p => pairDifference p = d) =
      (T ×ˢ T).filter (fun p => p.2 - p.1 = d) := by
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨hpa, hpd⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpa).1, hpd⟩
    · intro hp
      obtain ⟨hpT, hpd⟩ := Finset.mem_filter.mp hp
      have heq : pairDifference p = d := hpd
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, heq ▸ hdEq⟩, heq⟩
  exact congrArg Finset.card hf

/-- Shifts outside the image of the difference support have weight zero. -/
theorem differenceWeight_image_eq_zero (T : Finset G) (L : G →+ H)
    (hinj : Set.InjOn L (↑T : Set G)) {a : H}
    (ha : a ∉ (differenceSupport T).image L) :
    differenceWeight (T.image L) a = 0 := by
  rw [differenceWeight_image_eq_sum T L hinj a]
  exact Finset.sum_eq_zero fun d hd => False.elim <|
    ha (Finset.mem_image.mpr ⟨d, (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩)

omit [DecidableEq H] in
/-- Zero is isolated among the differences exactly when the map is injective
on the underlying points. -/
theorem injOn_iff_no_nonzero_difference_sent_to_zero (T : Finset G) (L : G →+ H) :
    Set.InjOn L (↑T : Set G) ↔
      ∀ d ∈ differenceSupport T, L d = 0 → d = 0 := by
  constructor
  · intro hinj d hd hzero
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    have hxy : L p.2 = L p.1 :=
      sub_eq_zero.mp (by simpa only [pairDifference, map_sub] using hzero)
    exact sub_eq_zero.mpr (hinj hy hx hxy)
  · intro h x hx y hy hxy
    have hmem : y - x ∈ differenceSupport T :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
    exact (sub_eq_zero.mp (h (y - x) hmem (by rw [map_sub, hxy, sub_self]))).symm

theorem zero_mem_differenceSupport {T : Finset G} (hT : T.Nonempty) :
    0 ∈ differenceSupport T := by
  obtain ⟨x, hx⟩ := hT
  exact Finset.mem_image.mpr ⟨(x, x), Finset.mem_product.mpr ⟨hx, hx⟩, sub_self x⟩

end Differences

/-- Translating both points of an ordered difference preserves its weight. -/
theorem differenceWeight_translate {G : Type*} [AddCommGroup G] [DecidableEq G]
    (T : Finset G) (b a : G) :
    differenceWeight (T.image (fun x => b + x)) a = differenceWeight T a := by
  unfold differenceWeight
  apply Eq.symm
  refine Finset.card_bij (fun p _ => (b + p.1, b + p.2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpT, hpEq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hpT
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy⟩,
      (add_sub_add_left_eq_sub _ _ _).trans hpEq⟩
  · intro p _ q _ hpq
    exact Prod.ext (add_left_cancel (congrArg Prod.fst hpq))
      (add_left_cancel (congrArg Prod.snd hpq))
  · intro p hp
    obtain ⟨hpT, hpEq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hpT
    obtain ⟨x, hxT, hxEq⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hyT, hyEq⟩ := Finset.mem_image.mp hy
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxT, hyT⟩, ?_⟩,
      Prod.ext hxEq hyEq⟩
    change y - x = a
    simpa only [← hxEq, ← hyEq, add_sub_add_left_eq_sub] using hpEq

end D5.S3.Combinatorics.AdditiveTripleSpectrum
