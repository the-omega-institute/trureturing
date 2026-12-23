/- GID: D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowRounding
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowRounding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.GroupTheory.Coset.Card]
   utility: none
   digest: Majority on cosets bounds the edits needed to obtain a periodic generator set. -/

import D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowStability
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Majority rounding and the finite double-count of translation losses. -/

set_option autoImplicit false

namespace CirculantRainbow

open Finset
open scoped BigOperators Pointwise

variable {n : ℕ} [NeZero n]

/-- The number of generators in the coset through x. -/
noncomputable def cosetCount (S : Finset (ZMod n)) (H : AddSubgroup (ZMod n)) (x : ZMod n) : ℕ :=
  Nat.card {b : H // x + (b : ZMod n) ∈ S}

/-- The union of cosets with strictly more than half their elements in S. -/
noncomputable def majority (S : Finset (ZMod n)) (H : AddSubgroup (ZMod n)) : Finset (ZMod n) :=
  univ.filter (fun x => Nat.card H < 2 * cosetCount S H x)

private theorem mem_majority (S : Finset (ZMod n)) (H : AddSubgroup (ZMod n)) (x : ZMod n) :
    x ∈ majority S H ↔ Nat.card H < 2 * cosetCount S H x := by
  simp [majority]

omit [NeZero n] in
private theorem cosetCount_add (S : Finset (ZMod n)) (H : AddSubgroup (ZMod n))
    (x : ZMod n) (a : H) : cosetCount S H (x + a) = cosetCount S H x := by
  apply Nat.card_congr
  refine
    { toFun := fun b => ⟨a + b.val, by simpa [add_assoc] using b.prop⟩
      invFun := fun b => ⟨b.val - a, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change x + (a : ZMod n) + ((b.val : ZMod n) - a) ∈ S
    rw [show x + (a : ZMod n) + ((b.val : ZMod n) - a) = x + b.val by abel]
    exact b.prop
  · intro b
    apply Subtype.ext
    simp
  · intro b
    apply Subtype.ext
    simp

omit [NeZero n] in
private theorem cosetCount_neg (S : Finset (ZMod n)) (H : AddSubgroup (ZMod n))
    (hs : ∀ x ∈ S, -x ∈ S) (x : ZMod n) :
    cosetCount S H (-x) = cosetCount S H x := by
  apply Nat.card_congr
  refine
    { toFun := fun b => ⟨-b.val, ?_⟩
      invFun := fun b => ⟨-b.val, ?_⟩
      left_inv := by intro b; apply Subtype.ext; simp
      right_inv := by intro b; apply Subtype.ext; simp }
  · simpa [neg_add, add_comm] using hs _ b.prop
  · simpa [neg_add, add_comm] using hs _ b.prop

/-- The majority set is translation-invariant under H and inverse-closed if S is. -/
theorem majority_invariant (S : Finset (ZMod n)) (H : AddSubgroup (ZMod n))
    (hs : ∀ x ∈ S, -x ∈ S) :
    (∀ a ∈ H, translate (majority S H) a = majority S H) ∧
    (∀ x ∈ majority S H, -x ∈ majority S H) := by
  constructor
  · intro a ha
    ext x
    rw [mem_translate, mem_majority, mem_majority]
    have he := cosetCount_add S H x ⟨-a, H.neg_mem ha⟩
    simp [sub_eq_add_neg, he]
  · intro x hx
    rw [mem_majority, cosetCount_neg S H hs]
    exact (mem_majority S H x).mp hx

/-- Cardinality of the symmetric difference. -/
def editCount (S T : Finset (ZMod n)) : ℕ :=
  (S \ T).card + (T \ S).card

/-- Summing pointwise majority errors over all translates by H gives the
factor-two average-loss bound, without selecting coset representatives. -/
theorem majority_edit_bound (S : Finset (ZMod n)) (H : AddSubgroup (ZMod n)) :
    let : Fintype H := Fintype.ofFinite H
    Nat.card H * editCount S (majority S H) ≤
      2 * ∑ b : H, shiftLoss S (-(b : ZMod n)) := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let T := majority S H
  let E := (S \ T) ∪ (T \ S)
  let M (x : ZMod n) := (univ.filter (fun b : H => ¬(x ∈ S ↔ x + (b : ZMod n) ∈ S))).card
  have hcount (x : ZMod n) :
      cosetCount S H x = (univ.filter (fun b : H => x + (b : ZMod n) ∈ S)).card := by
    rw [cosetCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hE : E.card = editCount S T := by
    exact card_union_of_disjoint (disjoint_of_subset_right sdiff_subset sdiff_disjoint)
  have hpoint (x : ZMod n) (hx : x ∈ E) : Nat.card H ≤ 2 * M x := by
    rcases mem_union.mp hx with hx' | hx'
    · obtain ⟨hxS, hxT⟩ := mem_sdiff.mp hx'
      have h := not_lt.mp (fun h => hxT ((mem_majority S H x).mpr h))
      have hsum := card_filter_add_card_filter_not (s := (univ : Finset H))
        (fun b : H => x + (b : ZMod n) ∈ S)
      rw [← hcount x, card_univ, ← Nat.card_eq_fintype_card] at hsum
      have he : M x = (univ.filter (fun b : H => x + (b : ZMod n) ∉ S)).card := by
        simp [M, hxS]
      omega
    · obtain ⟨hxT, hxS⟩ := mem_sdiff.mp hx'
      have h := (mem_majority S H x).mp hxT
      have he : M x = cosetCount S H x := by
        rw [hcount]
        simp [M, hxS]
      omega
  let P := (E ×ˢ (univ : Finset H)).filter
    (fun p => ¬(p.1 ∈ S ↔ p.1 + (p.2 : ZMod n) ∈ S))
  let Q := ((univ : Finset (ZMod n)) ×ˢ (univ : Finset H)).filter
    (fun p => p.1 ∉ S ∧ p.1 + (p.2 : ZMod n) ∈ S)
  let reverse (p : ZMod n × H) : ZMod n × H := (p.1 + p.2, -p.2)
  let orient (p : ZMod n × H) := if p.1 ∈ S then reverse p else p
  let recover (p : ZMod n × H) := if p.1 ∈ T then p else reverse p
  have hrev (p : ZMod n × H) : reverse (reverse p) = p := by
    simp [reverse]
  have hT (x : ZMod n) (b : H) : x + (b : ZMod n) ∈ T ↔ x ∈ T := by
    simp only [T, mem_majority, cosetCount_add]
  have horient (p : ZMod n × H) (hp : p ∈ P) : orient p ∈ Q := by
    have hbad := (mem_filter.mp hp).2
    by_cases hS : p.1 ∈ S
    · have hn : p.1 + (p.2 : ZMod n) ∉ S := by simpa [hS] using hbad
      simp [orient, hS, reverse, Q, hn]
    · have hy : p.1 + (p.2 : ZMod n) ∈ S := by simpa [hS] using hbad
      simp [orient, hS, Q, hy]
  have hrecover (p : ZMod n × H) (hp : p ∈ P) : recover (orient p) = p := by
    have hE' : p.1 ∈ E := (mem_product.mp (mem_filter.mp hp).1).1
    by_cases hS : p.1 ∈ S
    · have hn : p.1 ∉ T := by
        simpa [E, hS] using hE'
      have hny : p.1 + (p.2 : ZMod n) ∉ T := fun h => hn ((hT p.1 p.2).mp h)
      have he : (reverse p).1 ∉ T := hny
      simp [orient, hS, recover, he, hrev]
    · have hy : p.1 ∈ T := by
        simpa [E, hS] using hE'
      simp [orient, hS, recover, hy]
  have hPQ : P.card ≤ Q.card := by
    apply card_le_card_of_injOn orient horient
    intro p hp q hq hh
    rw [← hrecover p hp, ← hrecover q hq, hh]
  have hP : P.card = ∑ x ∈ E, M x := by
    rw [card_eq_sum_ones]
    rw [sum_finset_product P E (fun x => univ.filter
      (fun b : H => ¬(x ∈ S ↔ x + (b : ZMod n) ∈ S))) (by
        intro p
        simp [P])]
    simp [M]
  have hQ : Q.card = ∑ b : H, shiftLoss S (-(b : ZMod n)) := by
    rw [card_eq_sum_ones]
    rw [sum_finset_product_right Q (univ : Finset H)
      (fun b => translate S (-(b : ZMod n)) \ S) (by
        intro p
        simp [Q, mem_translate, and_comm])]
    simp [shiftLoss]
  calc
    Nat.card H * editCount S T = ∑ _x ∈ E, Nat.card H := by
      simp [hE, Nat.mul_comm]
    _ ≤ ∑ x ∈ E, 2 * M x := sum_le_sum hpoint
    _ = 2 * P.card := by rw [← mul_sum, hP]
    _ ≤ 2 * Q.card := Nat.mul_le_mul_left _ hPQ
    _ = _ := by rw [hQ]

omit [NeZero n] in
/-- Translation-invariant finite subsets have cardinality divisible by |H|. -/
theorem card_dvd_of_invariant (T : Finset (ZMod n)) (H : AddSubgroup (ZMod n))
    (hT : ∀ a ∈ H, translate T a = T) : Nat.card H ∣ T.card := by
  classical
  let Q : Set (ZMod n ⧸ H) := (T : Set (ZMod n)).image QuotientAddGroup.mk
  have hc := Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H Q)
  have hp : QuotientAddGroup.mk ⁻¹' Q = (T : Set (ZMod n)) := by
    dsimp [Q]
    rw [QuotientAddGroup.preimage_image_mk]
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨a, ha⟩
      have hm : x ∈ translate T (-(a : ZMod n)) := by
        rw [mem_translate, sub_neg_eq_add]
        exact ha
      rwa [hT _ (H.neg_mem a.prop)] at hm
    · intro hx
      exact ⟨0, by simpa using hx⟩
  rw [hp, Nat.card_prod] at hc
  have ht : Nat.card (T : Set (ZMod n)) = T.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  rw [ht] at hc
  exact ⟨_, hc⟩

#print axioms majority_edit_bound
#print axioms majority_invariant
#print axioms card_dvd_of_invariant

end CirculantRainbow
