/- GID: D5/S3/Combinatorics/Graph/SeymourSharpness/OddReverseCapacity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SeymourSharpness/OddReverseCapacity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A strict forward excess at every odd reverse capacity endpoint. -/

module

public import D5.S3.Combinatorics.Graph.SeymourSharpness.Construction.Neighborhoods
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

compile_only_with_mathlib

/-!
# Odd reverse capacity endpoints

Exact second neighborhoods use the original relation and exclude the root and
all first neighbors. At the odd reverse capacity endpoint, saturation forces
the predecessor set to be a regular tournament. Ambient two-step paths then
force a strict forward second-degree excess at an actual predecessor.

The two private supplier proofs are adapted from Tyler B. Hughes,
seymour-second-neighborhood, revision
67ecfee75947bed15c546b46633d8f12f3a05b07, Apache-2.0.
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Full license and attribution: docs/reports/licenses/seymour-second-neighborhood/.
The regular tournament fact is Guo–Kang–Zwaneveld, arXiv:2603.29626v1,
Lemma 2.2. The ports retire when the repository's own pinned Mathlib supplies
equivalent declarations with the same predicate correspondence.
-/

@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace D5.S3.Combinatorics.Graph.SeymourSharpness
open Omega.Combinatorics.Graph.SeymourSharpness
open Finset

variable {V : Type*} [Fintype V]

/-- Faithful relation/filter port of Hughes's internal arc bound. -/
private lemma arc_bound (R : V → V → Prop) [DecidableRel R]
    (ha : ∀ ⦃x y⦄, R x y → ¬ R y x) (S : Finset V) :
    2 * ∑ u ∈ S, (S.filter (R u)).card ≤ S.card * (S.card - 1) := by
  classical
  simp_rw [Finset.card_filter]
  have hcomm : ∑ u ∈ S, ∑ w ∈ S, (if R u w then 1 else 0) =
      ∑ u ∈ S, ∑ w ∈ S, (if R w u then 1 else 0) := Finset.sum_comm
  have htwo : 2 * ∑ u ∈ S, ∑ w ∈ S, (if R u w then 1 else 0) =
      ∑ u ∈ S, ∑ w ∈ S, ((if R u w then 1 else 0) + (if R w u then 1 else 0)) := by
    rw [two_mul]
    conv_lhs => rhs; rw [hcomm]
    simp_rw [← Finset.sum_add_distrib]
  rw [htwo]
  have hbound : ∑ u ∈ S, ∑ w ∈ S,
      ((if R u w then 1 else 0) + (if R w u then 1 else 0)) ≤
      ∑ u ∈ S, ∑ w ∈ S, (if u ≠ w then 1 else 0) := by
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro w _
    by_cases heq : u = w
    · subst w; simp [show ¬ R u u from fun h => ha h h]
    · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases h1 : R u w
      · simp [h1, ha h1]
      · by_cases h2 : R w u <;> simp [h1, h2]
  refine hbound.trans_eq ?_
  have hinner : ∀ u ∈ S, ∑ w ∈ S, (if u ≠ w then 1 else 0) = S.card - 1 := by
    intro u hu
    rw [← Finset.card_filter]
    have : S.filter (fun w => u ≠ w) = S.erase u := by
      ext w; simp [ne_comm, and_comm]
    rw [this, Finset.card_erase_of_mem hu]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

/-- Hughes's regular tournament supplier, with ExactSecond as the predicate. -/
private lemma tournament_second (R : V → V → Prop) [DecidableRel R]
    (ha : ∀ ⦃x y⦄, R x y → ¬ R y x)
    (ht : ∀ x y, x ≠ y → R x y ∨ R y x) {h : ℕ}
    (hr : ∀ x, (univ.filter (R x)).card = h) (v w : V) :
    ExactSecond R v w ↔ R w v := by
  classical
  constructor
  · rintro ⟨hne, hna, _⟩
    exact (ht v w hne.symm).resolve_left hna
  · intro hwv
    have hne : w ≠ v := by rintro rfl; exact ha hwv hwv
    have hna : ¬ R v w := ha hwv
    refine ⟨hne, hna, ?_⟩
    by_contra hno
    push Not at hno
    have hsub : insert v (univ.filter (R v)) ⊆ univ.filter (R w) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and]
      rcases mem_insert.mp hx with rfl | hxu
      · exact hwv
      · have hvx : R v x := (mem_filter.mp hxu).2
        have hwx_ne : w ≠ x := by rintro rfl; exact hna hvx
        exact (ht w x hwx_ne).resolve_right (hno x hvx)
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [show ¬ R v v from fun h => ha h h]),
      hr v, hr w] at hc
    omega

/-- Equality in the reverse capacity bound determines the actual predecessor relation. -/
private lemma endpoint_structure (R : V → V → Prop)
    (ha : ∀ ⦃x y⦄, R x y → ¬ R y x) (h : ℕ)
    (hin : ∀ x, outDegree (Function.swap R) x = 2*h+1)
    (v : V) (hv : secondDegree (Function.swap R) v = h+1) :
    let S := univ.filter (fun x => R x v)
    let U := univ.filter (ExactSecond (Function.swap R) v)
    (∀ s ∈ S, (S.filter (fun x => R x s)).card = h) ∧
    (∀ s ∈ S, (S.filter (R s)).card = h) ∧
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → R s t ∨ R t s) ∧
    (∀ u ∈ U, ∀ s ∈ S, R u s) := by
  classical
  dsimp only
  let S := univ.filter (fun x => R x v)
  let U := univ.filter (ExactSecond (Function.swap R) v)
  have hS : S.card = 2*h+1 := by
    simpa [outDegree, Nat.card_eq_fintype_card, S, Function.swap_def] using hin v
  have hU : U.card = h+1 := by
    simpa [secondDegree, Nat.card_eq_fintype_card, U] using hv
  have enters (s : V) (hs : s ∈ S) :
      univ.filter (fun x => R x s) ⊆ (S.filter (fun x => R x s)) ∪ U := by
    intro x hx
    have hxs := (mem_filter.mp hx).2
    by_cases hxS : x ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hxS,hxs⟩)
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      have hsv : R s v := (mem_filter.mp hs).2
      refine ⟨?_, ?_, s, hsv, hxs⟩
      · rintro rfl; exact ha hsv hxs
      · simpa [S] using hxS
  have hlo (s : V) (hs : s ∈ S) : h ≤ (S.filter (fun x => R x s)).card := by
    have hc := (card_le_card (enters s hs)).trans (card_union_le _ _)
    have hc' : (univ.filter (fun x => R x s)).card = 2*h+1 := by
      simpa [outDegree, Nat.card_eq_fintype_card, Function.swap_def] using hin s
    omega
  have hbound := arc_bound (Function.swap R) (fun _ _ hxy => ha hxy) S
  have hsum : (∑ s ∈ S, (S.filter (fun x => R x s)).card) = S.card*h := by
    have hlo' := Finset.sum_le_sum (s := S) (f := fun _ => h)
      (g := fun s => (S.filter (fun x => R x s)).card) hlo
    simp only [sum_const, smul_eq_mul] at hlo'
    change 2 * (∑ s ∈ S, (S.filter (fun x => R x s)).card) ≤ _ at hbound
    rw [hS] at *
    have hsub : 2*h+1-1 = 2*h := by omega
    rw [hsub] at hbound
    nlinarith
  have hi (s : V) (hs : s ∈ S) : (S.filter (fun x => R x s)).card = h := by
    by_contra hn
    have hh : h < (S.filter (fun x => R x s)).card := by have := hlo s hs; omega
    have hc := Finset.sum_lt_sum hlo ⟨s,hs,hh⟩
    simp only [sum_const, smul_eq_mul] at hc
    omega
  have hpair (s : V) (hs : s ∈ S) :
      (S.filter (R s)).card + (S.filter (fun x => R x s)).card ≤ S.card-1 := by
    have hd : Disjoint (S.filter (R s)) (S.filter (fun x => R x s)) := by
      apply disjoint_left.mpr
      intro x hx hy
      exact ha (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have hsub : (S.filter (R s)) ∪ (S.filter (fun x => R x s)) ⊆ S.erase s := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact mem_erase.mpr ⟨by rintro rfl; exact ha (mem_filter.mp hx).2 (mem_filter.mp hx).2,
          (mem_filter.mp hx).1⟩
      · exact mem_erase.mpr ⟨by rintro rfl; exact ha (mem_filter.mp hx).2 (mem_filter.mp hx).2,
          (mem_filter.mp hx).1⟩
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hd, card_erase_of_mem hs] at hc
    exact hc
  have ho_le (s : V) (hs : s ∈ S) : (S.filter (R s)).card ≤ h := by
    have := hpair s hs
    rw [hi s hs, hS] at this
    omega
  have hcomm : (∑ s ∈ S, (S.filter (R s)).card) =
      ∑ s ∈ S, (S.filter (fun x => R x s)).card := by
    simp_rw [card_filter]
    exact sum_comm
  have ho (s : V) (hs : s ∈ S) : (S.filter (R s)).card = h := by
    by_contra hn
    have hh : (S.filter (R s)).card < h := by have := ho_le s hs; omega
    have hc := Finset.sum_lt_sum ho_le ⟨s,hs,hh⟩
    simp only [sum_const, smul_eq_mul] at hc
    omega
  refine ⟨hi, ho, ?_, ?_⟩
  · intro s hs t ht hst
    have heq : (S.filter (R s)) ∪ (S.filter (fun x => R x s)) = S.erase s := by
      apply eq_of_subset_of_card_le
      · intro x hx
        rcases mem_union.mp hx with hx | hx
        all_goals exact mem_erase.mpr ⟨by rintro rfl; exact ha (mem_filter.mp hx).2 (mem_filter.mp hx).2,
          (mem_filter.mp hx).1⟩
      · have hc := card_union_le (S.filter (R s)) (S.filter (fun x => R x s))
        have hd : Disjoint (S.filter (R s)) (S.filter (fun x => R x s)) := by
          apply disjoint_left.mpr
          intro x hx hy
          exact ha (mem_filter.mp hx).2 (mem_filter.mp hy).2
        rw [card_union_of_disjoint hd, ho s hs, hi s hs, card_erase_of_mem hs, hS]
        omega
    have ht' : t ∈ (S.filter (R s)) ∪ (S.filter (fun x => R x s)) := by
      rw [heq]; exact mem_erase.mpr ⟨hst.symm,ht⟩
    simpa only [mem_union, mem_filter, ht, true_and] using ht'
  · intro u hu s hs
    have hc' : (univ.filter (fun x => R x s)).card = 2*h+1 := by
      simpa [outDegree, Nat.card_eq_fintype_card, Function.swap_def] using hin s
    have heq := eq_of_subset_of_card_le (enters s hs) (show
        ((S.filter (fun x => R x s)) ∪ U).card ≤
          (univ.filter (fun x => R x s)).card from by
      calc
        _ ≤ (S.filter (fun x => R x s)).card + U.card := card_union_le _ _
        _ = _ := by rw [hi s hs, hU, hc']; omega)
    have : u ∈ univ.filter (fun x => R x s) := by rw [heq]; exact mem_union_right _ hu
    exact (mem_filter.mp this).2

end D5.S3.Combinatorics.Graph.SeymourSharpness
