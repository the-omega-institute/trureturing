/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9PureInvariantCut
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cancellation along a transverse axis excludes a flip-invariant six-fibre majority. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DirectionalCutCapacity

/-! The cubic incidence equation gives a cut bound when a coordinate
involution preserves the cut. The bound spends all five units of joint
deficit on the majority, where two opposite-colour paths require six. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureInvariantCut

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask maskFlip)
open Q9SevenPureNumericalProfile (Counts Admissible mixed exposed)

open Q9DirectionalCutCapacity (capacity cut_bound exits)

/-- An invariant axis contributes zero to the cut capacity. The other
three axes contribute at most one full direction total each. -/
theorem chosen_le_opposite_add_direction {K : Counts} {pure : Bool → Finset Mask}
    (h : Admissible K pure) (c : Bool) (S : Finset Mask) (a : Fin 4)
    (ha : ∀ p ∈ S, maskFlip p a ∈ S) :
    (∑ p ∈ S, K.chosen c p) ≤ (∑ p ∈ S, K.opposite c p) + K.direction c := by
  let R := (univ : Finset (Fin 4)).erase a
  have hcard : R.card = 3 := by simp [R, card_erase_of_mem (mem_univ a)]
  have hs : exits S a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    exact he (ha p hp)
  have hz : capacity K c S a = 0 := by simp [capacity, hs]
  have hsum : (∑ i : Fin 4, capacity K c S i) ≤ 3 * K.direction c := by
    have hsplit := sum_erase_add (s := (univ : Finset (Fin 4))) (capacity K c S) (mem_univ a)
    rw [hz, Nat.add_zero] at hsplit
    rw [← hsplit]
    calc
      _ ≤ ∑ _i ∈ R, K.direction c := sum_le_sum (fun _ _ => min_le_left _ _)
      _ = _ := by simp [hcard, nsmul_eq_mul]
  have hc := cut_bound h c S
  omega

def jointCap (pure : Bool → Finset Mask) (p : Mask) : ℕ :=
  if p ∈ mixed pure then 21 else 29

private theorem joint_le_cap {K : Counts} {pure : Bool → Finset Mask}
    (h : Admissible K pure) (he : ∀ c, ∀ p ∈ pure c, exposed pure p) (p : Mask) :
    K.joint p ≤ jointCap pure p := by
  by_cases hp : p ∈ mixed pure
  · simpa [jointCap, hp] using (h.mixed_cap p hp).1
  · have hs : p ∈ pure false ∨ p ∈ pure true := by
      by_contra hn
      exact hp (mem_sdiff.mpr ⟨mem_univ _, fun hm => hn (mem_union.mp hm)⟩)
    rcases hs with hs | hs
    · simpa [jointCap, hp] using (h.exposed_pure false p hs (he false p hs)).1
    · simpa [jointCap, hp] using (h.exposed_pure true p hs (he true p hs)).1

private theorem joint_sum {K : Counts} {pure : Bool → Finset Mask} (h : Admissible K pure) :
    (∑ p : Mask, K.joint p) = 387 := by
  have ha := h.chosen_sum false
  have hb := h.chosen_sum true
  have hc := h.opposite_sum false
  have hd := h.opposite_sum true
  have hs := h.direction_sum
  simp only [Counts.joint, Counts.total, Counts.totalChosen, Counts.totalOpposite,
    sum_add_distrib]
  omega

/-- With seven exposed pure fibres and nine mixed fibres, the pointwise
deficit sums to five. The two bank totals determine the sum independently of the placement. -/
theorem joint_deficit_sum {K : Counts} {pure : Bool → Finset Mask} (h : Admissible K pure)
    (he : ∀ c, ∀ p ∈ pure c, exposed pure p) (hm : (mixed pure).card = 9) :
    (∑ p : Mask, (jointCap pure p - K.joint p)) = 5 := by
  have hcomp : (((univ : Finset Mask) \ mixed pure).card) = 7 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hm]
  have hCaps : (∑ p : Mask, jointCap pure p) = 392 := by
    have hleft : (univ : Finset Mask).filter (fun p => p ∈ mixed pure) = mixed pure := by
      ext p
      simp
    have hright : (univ : Finset Mask).filter (fun p => p ∉ mixed pure) =
        univ \ mixed pure := by
      ext p
      simp
    simp [jointCap, sum_ite, hleft, hright, hm, hcomp]
  have hpoint (p : Mask) : (jointCap pure p - K.joint p) + K.joint p = jointCap pure p :=
    Nat.sub_add_cancel (joint_le_cap h he p)
  have hsum : (∑ p : Mask, ((jointCap pure p - K.joint p) + K.joint p)) = 392 := by
    simpa only [hpoint] using hCaps
  rw [sum_add_distrib, joint_sum h] at hsum
  omega

/-- Two opposite-colour length-two paths with distinct majority ends
exclude a flip-invariant majority. The paths may share the mixed midpoint. -/
theorem no_invariant_majority {K : Counts} {pure : Bool → Finset Mask}
    (h : Admissible K pure) (he : ∀ c, ∀ p ∈ pure c, exposed pure p)
    (hdis : Disjoint (pure false) (pure true)) (hM : (mixed pure).card = 9)
    (hA : (pure true).card = 6)
    (a : Fin 4) (ha : ∀ p ∈ pure true, maskFlip p a ∈ pure true)
    {z p q r s : Mask} (hz : z ∈ pure false) (hp : p ∈ pure true) (hq : q ∈ pure true)
    (hpq : p ≠ q) (hr : r ∈ mixed pure) (hs : s ∈ mixed pure)
    (hrz : ∃ i : Fin 4, maskFlip r i = z) (hrp : ∃ i : Fin 4, maskFlip r i = p)
    (hsz : ∃ i : Fin 4, maskFlip s i = z) (hsq : ∃ i : Fin 4, maskFlip s i = q) : False := by
  let A := pure true
  let D (v : Mask) := jointCap pure v - K.joint v
  have ht := joint_deficit_sum h he hM
  change (∑ v : Mask, D v) = 5 at ht
  have hAm (v : Mask) (hv : v ∈ A) : v ∉ mixed pure :=
    fun hm => (mem_sdiff.mp hm).2 (mem_union_right _ hv)
  have hAineq (v : Mask) (hv : v ∈ A) :
      7 ≤ K.chosen true v + 2 * D v - K.opposite true v := by
    have hj := (h.exposed_pure true v hv (he true v hv)).1
    have hz : K.chosen false v = 0 := h.pure_empty true v hv
    have hcap := h.total_cap v
    simp only [Counts.joint, Counts.total, Counts.totalChosen, Counts.totalOpposite,
      hz, Nat.zero_add] at hj hcap
    simp only [D, jointCap, ite_eq_right (hAm v hv), Counts.joint, Counts.total, Counts.totalChosen,
      Counts.totalOpposite, hz, Nat.zero_add]
    omega
  have hsumA : 42 + (∑ v ∈ A, K.opposite true v) ≤
      (∑ v ∈ A, K.chosen true v) + 2 * (∑ v ∈ A, D v) := by
    have hall : (∑ v ∈ A, (7 + K.opposite true v)) ≤
        ∑ v ∈ A, (K.chosen true v + 2 * D v) :=
      sum_le_sum (fun v hv => by have := hAineq v hv; omega)
    have hAc : A.card = 6 := hA
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hAc, ← mul_sum] at hall
    omega
  have hflow := chosen_le_opposite_add_direction h true A a ha
  have hlower := h.direction_lower false
  have hdir := h.direction_sum
  have hspent : 5 ≤ ∑ v ∈ A, D v := by omega
  have hzero (v : Mask) (hv : v ∉ A) : D v = 0 := by
    have hadd : D v + (∑ t ∈ A, D t) ≤ ∑ t : Mask, D t := by
      rw [← sum_insert hv]
      exact sum_le_sum_of_subset (subset_univ _)
    omega
  have hzA : z ∉ A := fun hz' => disjoint_left.mp hdis hz hz'
  have hzM : z ∉ mixed pure := by simp [mixed, hz]
  have hjZ := joint_le_cap h he z
  have hjR := joint_le_cap h he r
  have hjS := joint_le_cap h he s
  have hR := (h.midpoint_cap z hz p hp r hr hrz hrp).2
  have hS := (h.midpoint_cap z hz q hq s hs hsz hsq).2
  have hdZ := hzero z hzA
  have hdR := hzero r (fun ha' => hAm r ha' hr)
  have hdS := hzero s (fun ha' => hAm s ha' hs)
  simp only [D, jointCap, ite_eq_right hzM, ite_eq_left hr, ite_eq_left hs] at hdZ hdR hdS
  simp only [jointCap, ite_eq_right hzM, ite_eq_left hr, ite_eq_left hs] at hjZ hjR hjS
  have hdP : 3 ≤ D p := by simp only [D, jointCap, ite_eq_right (hAm p hp)]; omega
  have hdQ : 3 ≤ D q := by simp only [D, jointCap, ite_eq_right (hAm q hq)]; omega
  have hpairs : D p + D q ≤ ∑ t : Mask, D t := by
    simpa only [sum_pair hpq] using
      (sum_le_sum_of_subset (f := D) (subset_univ ({p, q} : Finset Mask)))
  omega


private def singletonLayout (A : Finset Mask) : Bool → Finset Mask
  | false => {0}
  | true => A

private def invariantMajorities : Finset (Finset Mask) :=
  {{3, 5, 6, 11, 13, 14}, {3, 5, 7, 11, 13, 15}}

/-- The normalized layouts with these two flip-invariant majorities admit
no cubic incidence profile. Both use the mixed midpoint with mask one. -/
theorem no_invariant_layout {A : Finset Mask} (hA : A ∈ invariantMajorities)
    {K : Counts} (h : Admissible K (singletonLayout A)) : False := by
  simp only [invariantMajorities, mem_insert, mem_singleton] at hA
  rcases hA with rfl | rfl <;>
    exact no_invariant_majority h
      (by unfold exposed; decide +kernel) (by decide) (by decide) (by decide)
      3 (by decide) (z := 0) (p := 3) (q := 5) (r := 1) (s := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureInvariantCut
