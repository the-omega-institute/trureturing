/- GID: D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPairs
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPairs
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.ZMod.Basic]
   utility: none
   digest: Disjoint inverse-class pairs among two-step representations in a cyclic group. -/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel

/-! Ordered two-step representations and their disjoint inverse-class packings. -/

set_option autoImplicit false

namespace CirculantRainbow

open Finset

variable {n : ℕ} [NeZero n]

/-- First coordinates of ordered representations of a shift by two generators. -/
def representations (S : Finset (ZMod n)) (t : ZMod n) : Finset (ZMod n) :=
  S.filter (fun x => t - x ∈ S)

/-- The union of the two inverse classes used by a representation. -/
def pairSupport (t x : ZMod n) : Finset (ZMod n) :=
  {x, -x, t - x, -(t - x)}

omit [NeZero n] in
private theorem neg_mem_pairSupport (t x z : ZMod n) (hz : z ∈ pairSupport t x) :
    -z ∈ pairSupport t x := by
  simp only [pairSupport, mem_insert, mem_singleton] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl <;> simp

omit [NeZero n] in
private theorem card_pairSupport (t x : ZMod n) : (pairSupport t x).card ≤ 4 := by
  unfold pairSupport
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)))

private theorem card_double_fiber (t : ZMod n) :
    ((univ : Finset (ZMod n)).filter (fun x => x + x = t)).card ≤ 2 := by
  classical
  let f (x : ZMod n) : Bool := decide (x.val + x.val < n)
  calc
    _ ≤ (univ : Finset Bool).card := by
      apply card_le_card_of_injOn f (by simp [Set.MapsTo])
      intro x hx y hy hxy
      have hx' : x + x = t := (mem_filter.mp hx).2
      have hy' : y + y = t := (mem_filter.mp hy).2
      apply ZMod.val_injective n
      by_cases hlt : x.val + x.val < n
      · have hlt' : y.val + y.val < n := by simpa [f, hlt] using hxy.symm
        have h1 := ZMod.val_add_of_lt hlt
        have h2 := ZMod.val_add_of_lt hlt'
        rw [hx'] at h1
        rw [hy'] at h2
        omega
      · have hlt' : ¬ y.val + y.val < n := by simpa [f, hlt] using hxy.symm
        have h1 := ZMod.val_add_val_of_le (Nat.le_of_not_gt hlt)
        have h2 := ZMod.val_add_val_of_le (Nat.le_of_not_gt hlt')
        rw [hx'] at h1
        rw [hy'] at h2
        omega
    _ = 2 := by decide

omit [NeZero n] in
private theorem exists_disjoint_supports (t : ZMod n) (U : Finset (ZMod n)) :
    ∃ M ⊆ U, (M : Set (ZMod n)).Pairwise
      (fun x y => Disjoint (pairSupport t x) (pairSupport t y)) ∧
      U.card ≤ 8 * M.card := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hU : U.Nonempty
    · obtain ⟨x, hx⟩ := hU
      let B := pairSupport t x ∪ (pairSupport t x).image (fun z => t - z)
      have hxB : x ∈ B := mem_union_left _ (by simp [pairSupport])
      have hB : B.card ≤ 8 := by
        have h := card_pairSupport t x
        have hi := card_image_le (s := pairSupport t x) (f := fun z => t - z)
        have hu := card_union_le (pairSupport t x) ((pairSupport t x).image (fun z => t - z))
        dsimp [B]
        omega
      have hsub : U \ B ⊂ U :=
        Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun h => by
          have hx' : x ∈ U \ B := by rw [h]; exact hx
          exact (mem_sdiff.mp hx').2 hxB⟩
      obtain ⟨M, hMU, hpair, hcard⟩ := ih (U \ B) hsub
      have hxM : x ∉ M := fun h => (mem_sdiff.mp (hMU h)).2 hxB
      have hdisj (y : ZMod n) (hy : y ∈ M) :
          Disjoint (pairSupport t x) (pairSupport t y) := by
        have hyB := (mem_sdiff.mp (hMU hy)).2
        apply disjoint_left.mpr
        intro z hz hz'
        simp only [pairSupport, mem_insert, mem_singleton] at hz'
        have hny (h : y ∈ pairSupport t x) : False := hyB (mem_union_left _ h)
        have hnty (h : t - y ∈ pairSupport t x) : False := by
          apply hyB
          apply mem_union_right
          exact mem_image.mpr ⟨t - y, h, by abel⟩
        rcases hz' with rfl | rfl | rfl | rfl
        · exact hny hz
        · exact hny (by simpa using neg_mem_pairSupport t x _ hz)
        · exact hnty hz
        · exact hnty (by simpa using neg_mem_pairSupport t x _ hz)
      refine ⟨insert x M, insert_subset hx (hMU.trans sdiff_subset), ?_, ?_⟩
      · rw [coe_insert, Set.pairwise_insert]
        exact ⟨hpair, fun y hy _ => ⟨hdisj y hy, (hdisj y hy).symm⟩⟩
      · rw [card_insert_of_notMem hxM]
        have hu := card_le_card_sdiff_add_card (s := U) (t := B)
        omega
    · have h := not_nonempty_iff_eq_empty.mp hU
      subst U
      exact ⟨∅, by simp, by simp, by simp⟩

/-- Inclusion-exclusion in the ambient cyclic group gives a lower bound for every shift. -/
theorem card_representations_lower (S : Finset (ZMod n)) (t : ZMod n) :
    2 * S.card ≤ n + (representations S t).card := by
  classical
  let T := S.image (fun x => t - x)
  have hT : T.card = S.card := by
    apply card_image_of_injective
    intro a b h
    exact sub_right_inj.mp h
  have hR : representations S t = S ∩ T := by
    ext x
    simp only [representations, mem_filter, mem_inter, T, mem_image]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hx, t - x, hy, by abel⟩
    · rintro ⟨hx, y, hy, he⟩
      refine ⟨hx, ?_⟩
      rw [← he]
      simpa using hy
  have h := card_inter_add_card_union S T
  have hu := card_le_univ (S ∪ T)
  rw [ZMod.card] at hu
  rw [← hR, hT] at h
  omega

/-- At most two ordered representations of a nonzero shift use only one inverse class.
The remaining representations admit a disjoint selection with packing factor eight. -/
theorem exists_pair_packing (S : Finset (ZMod n)) (t : ZMod n) (ht : t ≠ 0) :
    ∃ M ⊆ representations S t,
      (∀ x ∈ M, x ≠ t - x ∧ x ≠ -(t - x)) ∧
      (M : Set (ZMod n)).Pairwise
        (fun x y => Disjoint (pairSupport t x) (pairSupport t y)) ∧
      (representations S t).card ≤ 8 * M.card + 2 := by
  classical
  let U := (representations S t).filter (fun x => x + x ≠ t)
  let E := (representations S t).filter (fun x => x + x = t)
  have hE : E.card ≤ 2 :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (card_double_fiber t)
  have hsum : E.card + U.card = (representations S t).card :=
    card_filter_add_card_filter_not (s := representations S t) (fun x => x + x = t)
  obtain ⟨M, hM, hp, hc⟩ := exists_disjoint_supports t U
  refine ⟨M, hM.trans (filter_subset _ _), ?_, hp, by omega⟩
  intro x hx
  have h := (mem_filter.mp (hM hx)).2
  constructor
  · intro he
    apply h
    calc
      x + x = x + (t - x) := congrArg (x + ·) he
      _ = t := by abel
  · intro he
    apply ht
    have hh : x + (t - x) = 0 := eq_neg_iff_add_eq_zero.mp he
    simpa using (show t = x + (t - x) by abel).trans hh

#print axioms card_representations_lower
#print axioms exists_pair_packing

end CirculantRainbow
