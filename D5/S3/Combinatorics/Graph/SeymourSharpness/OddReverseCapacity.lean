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
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push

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

compile_only_with_mathlib

@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace D5.S3.Combinatorics.Graph.SeymourSharpness
open Omega.Combinatorics.Graph.SeymourSharpness
open Finset

variable {V : Type*}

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
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.nsmul_eq_mul]

/-- Hughes's regular tournament supplier, with ExactSecond as the predicate. -/
private lemma tournament_second (R : V → V → Prop) (S : Finset V)
    (ha : ∀ ⦃x y⦄, R x y → ¬ R y x)
    (ht : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y ∨ R y x) {h : ℕ}
    (hr : ∀ x ∈ S, (S.filter (R x)).card = h)
    (v : V) (hv : v ∈ S) (w : V) (hw : w ∈ S) :
    (w ≠ v ∧ ¬ R v w ∧ ∃ u ∈ S, R v u ∧ R u w) ↔ R w v := by
  classical
  constructor
  · rintro ⟨hne, hna, _⟩
    exact (ht v hv w hw hne.symm).resolve_left hna
  · intro hwv
    have hne : w ≠ v := by rintro rfl; exact ha hwv hwv
    have hna : ¬ R v w := ha hwv
    refine ⟨hne, hna, ?_⟩
    by_contra hno
    push Not at hno
    have hsub : insert v (S.filter (R v)) ⊆ S.filter (R w) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hxu
      · exact mem_filter.mpr ⟨hv, hwv⟩
      · have hvx : R v x := (mem_filter.mp hxu).2
        have hxS := (mem_filter.mp hxu).1
        have hwx_ne : w ≠ x := by rintro rfl; exact hna hvx
        exact mem_filter.mpr ⟨hxS,
          (ht w hw x hxS hwx_ne).resolve_right (hno x hxS hvx)⟩
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [show ¬ R v v from fun h => ha h h]),
      hr v hv, hr w hw] at hc
    omega

/-- Equality in the reverse capacity bound determines the actual predecessor relation. -/
private lemma endpoint_structure [Fintype V] (R : V → V → Prop)
    (ha : ∀ ⦃x y⦄, R x y → ¬ R y x) (h : ℕ)
    (hin : ∀ x, outDegree (Function.swap R) x = 2 * h + 1)
    (v : V) (hv : secondDegree (Function.swap R) v = h + 1) :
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
  have hS : S.card = 2 * h + 1 := by
    simpa [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype,
      S, Function.swap_def] using hin v
  have hU : U.card = h + 1 := by
    simpa [secondDegree, Nat.card_eq_fintype_card, Fintype.card_subtype, U] using hv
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
    have hc' : (univ.filter (fun x => R x s)).card = 2 * h + 1 := by
      simpa [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Function.swap_def] using hin s
    omega
  have hbound := arc_bound (Function.swap R) (fun _ _ hxy => ha hxy) S
  have hsum : (∑ s ∈ S, (S.filter (fun x => R x s)).card) = S.card * h := by
    have hlo' := Finset.sum_le_sum (s := S) (f := fun _ => h)
      (g := fun s => (S.filter (fun x => R x s)).card) hlo
    simp only [sum_const, Nat.nsmul_eq_mul] at hlo'
    change 2 * (∑ s ∈ S, (S.filter (fun x => R x s)).card) ≤ _ at hbound
    rw [hS] at *
    have hsub : 2 * h + 1-1 = 2 * h := by omega
    rw [hsub] at hbound
    nlinarith
  have hi (s : V) (hs : s ∈ S) : (S.filter (fun x => R x s)).card = h := by
    by_contra hn
    have hh : h < (S.filter (fun x => R x s)).card := by have := hlo s hs; omega
    have hc := Finset.sum_lt_sum hlo ⟨s,hs,hh⟩
    simp only [sum_const, Nat.nsmul_eq_mul] at hc
    omega
  have hpair (s : V) (hs : s ∈ S) :
      (S.filter (R s)).card + (S.filter (fun x => R x s)).card ≤ S.card - 1 := by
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
    simp only [sum_const, Nat.nsmul_eq_mul] at hc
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
    rcases mem_union.mp ht' with hst | hts
    · exact Or.inl (mem_filter.mp hst).2
    · exact Or.inr (mem_filter.mp hts).2
  · intro u hu s hs
    have hc' : (univ.filter (fun x => R x s)).card = 2 * h + 1 := by
      simpa [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Function.swap_def] using hin s
    have heq := eq_of_subset_of_card_le (enters s hs) (show
        ((S.filter (fun x => R x s)) ∪ U).card ≤
          (univ.filter (fun x => R x s)).card from by
      calc
        _ ≤ (S.filter (fun x => R x s)).card + U.card := card_union_le _ _
        _ = _ := by rw [hi s hs, hU, hc']; omega)
    have : u ∈ univ.filter (fun x => R x s) := by rw [heq]; exact mem_union_right _ hu
    exact (mem_filter.mp this).2

/-- In any finite regular orientation of odd degree at least three, a reverse
capacity endpoint has an actual predecessor with strictly larger forward exact
second degree. The first and second degrees refer to the same relation. -/
theorem odd_reverse_capacity [Finite V] (R : V → V → Prop)
    (ha : ∀ ⦃x y⦄, R x y → ¬ R y x) (h : ℕ) (hh : 1 ≤ h)
    (hout : ∀ x, outDegree R x = 2 * h + 1)
    (hin : ∀ x, outDegree (Function.swap R) x = 2 * h + 1)
    (v : V) (hv : secondDegree (Function.swap R) v = h + 1) :
    ∃ s, R s v ∧ 2 * h + 1 < secondDegree R s := by
  classical
  letI := Fintype.ofFinite V
  let S := univ.filter (fun x => R x v)
  let U := univ.filter (ExactSecond (Function.swap R) v)
  let O := univ.filter (R v)
  have hS : S.card = 2 * h + 1 := by
    simpa [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype,
      S, Function.swap_def] using hin v
  have hO : O.card = 2 * h + 1 := by
    simpa [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype, O] using hout v
  obtain ⟨hi,ho,ht,hUS⟩ := endpoint_structure R ha h hin v hv
  change (∀ s ∈ S, (S.filter (fun x => R x s)).card = h) at hi
  change (∀ s ∈ S, (S.filter (R s)).card = h) at ho
  change (∀ s ∈ S, ∀ t ∈ S, s ≠ t → R s t ∨ R t s) at ht
  change (∀ u ∈ U, ∀ s ∈ S, R u s) at hUS
  have hnotvS : v ∉ S := by simp [S,show ¬ R v v from fun hvv => ha hvv hvv]
  have hnotvO : v ∉ O := by simp [O,show ¬ R v v from fun hvv => ha hvv hvv]
  have hOS : Disjoint O S := by
    apply disjoint_left.mpr
    intro x hx hy
    exact ha (mem_filter.mp hx).2 (mem_filter.mp hy).2
  by_contra hno
  push Not at hno
  have hbad (s : V) (hs : s ∈ S) : secondDegree R s ≤ 2 * h + 1 :=
    hno s (mem_filter.mp hs).2
  have local_closure (s : V) (hs : s ∈ S) :
      let A := univ.filter (R s)
      let B := univ.filter (ExactSecond R s)
      let Q := A \ S
      Q.card = h + 1 ∧ v ∈ Q ∧ Q.erase v ⊆ O ∧
        ∀ z, z ∉ S → (z ∈ A ∨ z ∈ B) → z = v ∨ z ∈ O := by
    let A := univ.filter (R s)
    let B := univ.filter (ExactSecond R s)
    let Q := A \ S
    let I := S.filter (fun t => R t s)
    have hA : A.card = 2 * h + 1 := by
      simpa [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype, A] using hout s
    have hB : B.card ≤ 2 * h + 1 := by
      simpa [secondDegree, Nat.card_eq_fintype_card, Fintype.card_subtype, B] using hbad s hs
    have hI : I.card = h := hi s hs
    have hAS : A ∩ S = S.filter (R s) := by ext x; simp [A,and_comm]
    have hQ : Q.card = h + 1 := by
      have hc := card_inter_add_card_sdiff A S
      rw [hAS,ho s hs,hA] at hc
      change h + Q.card = 2 * h + 1 at hc
      omega
    have hvQ : v ∈ Q := mem_sdiff.mpr ⟨by simp [A,(mem_filter.mp hs).2],hnotvS⟩
    have hIB : I ⊆ B := by
      intro t htI
      obtain ⟨htS,hts⟩ := mem_filter.mp htI
      obtain ⟨hne,hna,u,hu,hsu,hut⟩ :=
        (tournament_second R S ha ht ho s hs t htS).mpr hts
      exact mem_filter.mpr ⟨mem_univ _,hne,hna,u,hsu,hut⟩
    have hOB : O \ Q ⊆ B := by
      intro z hz
      obtain ⟨hzO,hzQ⟩ := mem_sdiff.mp hz
      have hzS : z ∉ S := fun hzS => disjoint_left.mp hOS hzO hzS
      have hna : ¬ R s z := by
        intro hsz
        exact hzQ (mem_sdiff.mpr ⟨by simp [A,hsz],hzS⟩)
      have hne : z ≠ s := by
        rintro rfl
        exact disjoint_left.mp hOS hzO hs
      exact mem_filter.mpr ⟨mem_univ _,hne,hna,v,(mem_filter.mp hs).2,(mem_filter.mp hzO).2⟩
    have hd : Disjoint I (O \ Q) := by
      apply disjoint_left.mpr
      intro z hzI hzO
      exact disjoint_left.mp hOS (mem_sdiff.mp hzO).1 (mem_filter.mp hzI).1
    have hsub : I ∪ (O \ Q) ⊆ B := union_subset hIB hOB
    have hcap := (card_le_card hsub).trans hB
    rw [card_union_of_disjoint hd,hI] at hcap
    have hOQ : O ∩ Q ⊆ Q.erase v := by
      intro z hz
      obtain ⟨hzO,hzQ⟩ := mem_inter.mp hz
      exact mem_erase.mpr ⟨by rintro rfl; exact hnotvO hzO,hzQ⟩
    have hint := card_le_card hOQ
    rw [card_erase_of_mem hvQ,hQ] at hint
    have hpart := card_inter_add_card_sdiff O Q
    rw [hO] at hpart
    have hdiff : (O \ Q).card = h + 1 := by omega
    have hinter : (O ∩ Q).card = h := by omega
    have hfull : B = I ∪ (O \ Q) := by
      apply (eq_of_subset_of_card_le hsub ?_).symm
      rw [card_union_of_disjoint hd,hI,hdiff]
      omega
    have hQO : Q.erase v ⊆ O := by
      have heq : O ∩ Q = Q.erase v := eq_of_subset_of_card_le hOQ (by
        rw [card_erase_of_mem hvQ,hQ,hinter]; omega)
      intro z hz
      exact (mem_inter.mp (heq.symm ▸ hz)).1
    refine ⟨hQ,hvQ,hQO,?_⟩
    intro z hzS hz
    rcases hz with hzA | hzB
    · by_cases hzv : z = v
      · exact Or.inl hzv
      · exact Or.inr (hQO (mem_erase.mpr ⟨hzv,mem_sdiff.mpr ⟨hzA,hzS⟩⟩))
    · change z ∈ B at hzB
      rw [hfull] at hzB
      rcases mem_union.mp hzB with hzI | hzO
      · exact (hzS (mem_filter.mp hzI).1).elim
      · exact Or.inr (mem_sdiff.mp hzO).1
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨hQ,hvQ,hQO,hclose⟩ := local_closure s hs
  let Q := (univ.filter (R s)) \ S
  change Q.card = h + 1 at hQ
  change v ∈ Q at hvQ
  change Q.erase v ⊆ O at hQO
  have hQt : 0 < (Q.erase v).card := by rw [card_erase_of_mem hvQ,hQ]; omega
  obtain ⟨t,htQ⟩ := card_pos.mp hQt
  have htO : t ∈ O := hQO htQ
  have hst : R s t := (mem_filter.mp (mem_sdiff.mp (mem_erase.mp htQ).2).1).2
  have htS : t ∉ S := (mem_sdiff.mp (mem_erase.mp htQ).2).2
  have htU : t ∉ U := by
    intro htU
    exact ha hst (hUS t htU s hs)
  have hclosed : univ.filter (R t) ⊆ O.erase t := by
    intro z hz
    have htz : R t z := (mem_filter.mp hz).2
    have hzS : z ∉ S := by
      intro hzS
      have hzv : R z v := (mem_filter.mp hzS).2
      have htv : ¬ R t v := by simpa [S] using htS
      have hne : t ≠ v := by rintro rfl; exact hnotvO htO
      exact htU (mem_filter.mpr ⟨mem_univ _,hne,htv,z,hzv,htz⟩)
    have hreach : z ∈ univ.filter (R s) ∨ z ∈ univ.filter (ExactSecond R s) := by
      by_cases hsz : R s z
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hsz⟩)
      · refine Or.inr (mem_filter.mpr ⟨mem_univ _,?_,hsz,t,hst,htz⟩)
        rintro rfl
        exact ha hst htz
    have hzO : z ∈ O := by
      rcases hclose z hzS hreach with rfl | hzO
      · exact (ha (mem_filter.mp htO).2 htz).elim
      · exact hzO
    exact mem_erase.mpr ⟨by rintro rfl; exact ha htz htz,hzO⟩
  have hc := card_le_card hclosed
  have htdegree : (univ.filter (R t)).card = 2 * h + 1 := by
    simpa [outDegree,Nat.card_eq_fintype_card, Fintype.card_subtype] using hout t
  rw [htdegree,card_erase_of_mem htO,hO] at hc
  omega

end D5.S3.Combinatorics.Graph.SeymourSharpness
