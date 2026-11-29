/- GID: $D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureFibreBudget
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Closed stars and pure subsets constrain the joint occupancy budget. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureFibreCapacity

/-! Joint occupancy bounds for eight pure fibres in the transverse four-cube. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q flip)

def interiors (P : Finset (Q 4)) : Finset (Q 4) :=
  P.filter fun p => ∀ i : Fin 4, flip p i ∈ P

private theorem sum_le_cap (J : Q 4 → ℕ) (S : Finset (Q 4)) (cap : ℕ)
    (h : ∀ p ∈ S, J p ≤ cap) : (∑ p ∈ S, J p) ≤ S.card * cap := by
  calc
    _ ≤ ∑ _p ∈ S, cap := sum_le_sum h
    _ = _ := by simp

/-- A full chosen bank at an interior would exhaust the transverse capacity
of its neighbours and leave too little joint occupancy elsewhere. -/
private theorem no_full_chosen_interior (P : Finset (Q 4)) (hP : P.card = 8)
    (chosen opposite : Q 4 → ℕ) (c : Q 4) (hc : c ∈ interiors P)
    (hTotal : (∑ p : Q 4, (2 * chosen p + opposite p)) = 387)
    (hLocal : ∀ p : Q 4, chosen p + opposite p ≤ 17)
    (hPure : ∀ p ∈ P, 2 * chosen p + opposite p ≤ 32)
    (hMixed : ∀ p ∉ P, 2 * chosen p + opposite p ≤ 21)
    (hOut : chosen c = 16 → 48 ≤ ∑ i : Fin 4, opposite (flip c i)) :
    chosen c ≠ 16 := by
  classical
  let N : Finset (Q 4) := univ.image (BalancedCriticalSpectrum.flip c)
  let S : Finset (Q 4) := insert c N
  let J (p : Q 4) := 2 * chosen p + opposite p
  have hflipInj : Function.Injective (flip c) := by
    intro i j h
    by_contra hne
    have hi := congrFun h i
    cases hci : c i <;> simp [BalancedCriticalSpectrum.flip, hci, hne] at hi
  have hN : N.card = 4 := by
    change (univ.image (BalancedCriticalSpectrum.flip c)).card = 4
    rw [card_image_of_injective _ hflipInj]
    decide
  have hcN : c ∉ N := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    have he := congrFun hi i
    cases hci : c i <;> simp [BalancedCriticalSpectrum.flip, hci] at he
  have hS : S.card = 5 := by simp [S, hcN, hN]
  have hSP : S ⊆ P := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact (mem_filter.mp hc).1
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hc).2 i
  have hR : (P \ S).card = 3 := by rw [card_sdiff_of_subset hSP, hP, hS]
  have hM : (univ \ P).card = 8 := by
    rw [card_sdiff_of_subset (subset_univ P), card_univ, hP]
    decide
  intro h16
  have hout := hOut h16
  rw [← sum_image (fun _ _ _ _ h => hflipInj h)] at hout
  change 48 ≤ ∑ p ∈ N, opposite p at hout
  have hNlocal := sum_le_cap (fun p => chosen p + opposite p) N 17 (fun p _ => hLocal p)
  simp only [sum_add_distrib, hN] at hNlocal
  have hNJ : (∑ p ∈ N, J p) ≤ 88 := by
    simp only [J, sum_add_distrib, ← mul_sum]
    omega
  have hRJ := sum_le_cap J (P \ S) 32 (fun p hp => hPure p (mem_sdiff.mp hp).1)
  have hMJ := sum_le_cap J (univ \ P) 21 (fun p hp => hMixed p (mem_sdiff.mp hp).2)
  rw [hR] at hRJ
  rw [hM] at hMJ
  have hPS := sum_sdiff (f := J) hSP
  have hPM := sum_sdiff (f := J) (subset_univ P)
  have hce : J c ≤ 32 := hPure c ((mem_filter.mp hc).1)
  change (∑ p ∈ P \ S, J p) + (∑ p ∈ insert c N, J p) = ∑ p ∈ P, J p at hPS
  rw [sum_insert hcN] at hPS
  have hsum : (∑ p ∈ univ \ P, J p) + (∑ p ∈ P, J p) = 387 :=
    hPM.trans hTotal
  omega

/-- The joint occupancy budgets leave only fifteen units of deficit below
the local caps. Two disjoint opposite-colour edges require sixteen. -/
private theorem no_two_disjoint_opposite_edges (P : Finset (Q 4)) (hP : P.card = 8)
    (colour : Q 4 → Bool) (J chosen : Q 4 → ℕ)
    (hTotal : (∑ p : Q 4, J p) = 387)
    (hMixed : ∀ p ∉ P, J p ≤ 21)
    (hExposed : ∀ p ∈ P, p ∉ interiors P → J p ≤ 29)
    (hInterior : ∀ p ∈ interiors P, J p ≤ 30)
    (h17 : ∀ p, J p ≤ chosen p + 17)
    (hEdge : ∀ p q, p ∈ P → q ∈ P → hammingDist p q = 1 →
      colour p ≠ colour q → chosen p + chosen q ≤ 16)
    {a b c d : Q 4} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : hammingDist a b = 1) (hcd : hammingDist c d = 1)
    (habColour : colour a ≠ colour b) (hcdColour : colour c ≠ colour d)
    (hDis : Disjoint ({a, b} : Finset (Q 4)) {c, d}) : False := by
  classical
  let I := interiors P
  have hIP : I ⊆ P := filter_subset _ _
  have hFlip (p : Q 4) (hp : p ∈ I) (i : Fin 4) : flip p i ∈ P :=
    (mem_filter.mp hp).2 i
  have hIcard : I.card ≤ 2 :=
    (Q9SevenPureFibreCapacity.interior_card_bounds P I hIP hFlip).2 hP.le
  have hMixedCard : (univ \ P).card = 8 := by
    rw [card_sdiff_of_subset (subset_univ P), card_univ, hP,
      (show Fintype.card (Q 4) = 16 by decide)]
  have hMixedSum : (∑ p ∈ univ \ P, J p) ≤ 168 := by
    simpa only [hMixedCard] using
      sum_le_cap J (univ \ P) 21 (fun p hp => hMixed p (mem_sdiff.mp hp).2)
  have hAll : (∑ p ∈ univ \ P, J p) + (∑ p ∈ P, J p) = 387 :=
    (sum_sdiff (f := J) (subset_univ P)).trans hTotal

  let E := ({a, b} : Finset (Q 4)) ∪ {c, d}
  let R := P \ E
  have habNe : a ≠ b := by rintro rfl; simp at hab
  have hcdNe : c ≠ d := by rintro rfl; simp at hcd
  have hEsub : E ⊆ P := union_subset
    (insert_subset ha (singleton_subset_iff.mpr hb))
    (insert_subset hc (singleton_subset_iff.mpr hd))
  have hEcard : E.card = 4 := by
    change (({a, b} : Finset (Q 4)) ∪ {c, d}).card = 4
    rw [card_union_of_disjoint hDis, card_pair habNe, card_pair hcdNe]
  have hEsum : (∑ p ∈ E, J p) = (J a + J b) + (J c + J d) := by
    have haNot : a ∉ ({b} : Finset (Q 4)) := by simpa only [mem_singleton] using habNe
    have hcNot : c ∉ ({d} : Finset (Q 4)) := by simpa only [mem_singleton] using hcdNe
    change (∑ p ∈ ({a, b} : Finset (Q 4)) ∪ {c, d}, J p) = _
    rw [sum_union hDis, sum_insert haNot, sum_insert hcNot, sum_singleton, sum_singleton]
  have hRcard : R.card = 4 := by
    change (P \ E).card = 4
    rw [card_sdiff_of_subset hEsub, hP, hEcard]
  have hPure : (∑ p ∈ R, J p) + (∑ p ∈ E, J p) = ∑ p ∈ P, J p :=
    sum_sdiff (f := J) hEsub
  have hRsum : 119 ≤ ∑ p ∈ R, J p := by
    have habCap := hEdge a b ha hb hab habColour
    have hcdCap := hEdge c d hc hd hcd hcdColour
    have ha17 := h17 a
    have hb17 := h17 b
    have hc17 := h17 c
    have hd17 := h17 d
    omega
  let H := R ∩ I
  have hHR : H ⊆ R := inter_subset_left
  have hHcard : H.card ≤ 2 := (card_le_card (inter_subset_right : H ⊆ I)).trans hIcard
  have hHigh := sum_le_cap J H 30 (fun p hp => hInterior p (mem_inter.mp hp).2)
  have hLow := sum_le_cap J (R \ H) 29 (fun p hp => by
    obtain ⟨hpR, hpH⟩ := mem_sdiff.mp hp
    exact hExposed p (mem_sdiff.mp hpR).1 (fun hpI => hpH (mem_inter.mpr ⟨hpR, hpI⟩)))
  have hCount := card_sdiff_add_card_eq_card hHR
  have hSum := sum_sdiff (f := J) hHR
  omega

private theorem pure_subset_joint_lower_bound (P : Finset (Q 4)) (hP : P.card = 8)
    (J : Q 4 → ℕ) (hTotal : (∑ r : Q 4, J r) = 387)
    (hMixed : ∀ r ∉ P, J r ≤ 21)
    (hExposed : ∀ r ∈ P, r ∉ interiors P → J r ≤ 29)
    (hInterior : ∀ r ∈ interiors P, J r ≤ 30)
    (E : Finset (Q 4)) (hEP : E ⊆ P) :
    387 ≤ (∑ r ∈ E, J r) + 29 * (8 - E.card) + 170 := by
  classical
  let R := P \ E
  let I := R ∩ interiors P
  have hIR : I ⊆ R := inter_subset_left
  have hR : R.card = 8 - E.card := by
    rw [show R = P \ E from rfl, card_sdiff_of_subset hEP, hP]
  have hI : I.card ≤ 2 := by
    apply (card_le_card (inter_subset_right : I ⊆ interiors P)).trans
    exact (Q9SevenPureFibreCapacity.interior_card_bounds P (interiors P) (filter_subset _ _)
      (fun r hr i => (mem_filter.mp hr).2 i)).2 hP.le
  have hM : (univ \ P).card = 8 := by
    rw [card_sdiff_of_subset (subset_univ P), card_univ, hP]
    decide
  have hMsum := sum_le_cap J (univ \ P) 21 (fun r hr => hMixed r (mem_sdiff.mp hr).2)
  have hIsum := sum_le_cap J I 30 (fun r hr => hInterior r (mem_inter.mp hr).2)
  have hXsum := sum_le_cap J (R \ I) 29 (fun r hr => by
    obtain ⟨hrR, hrI⟩ := mem_sdiff.mp hr
    exact hExposed r (mem_sdiff.mp hrR).1 (fun him => hrI (mem_inter.mpr ⟨hrR, him⟩)))
  have hcount := card_sdiff_add_card_eq_card hIR
  have hsplit := sum_sdiff (f := J) hIR
  have hsplitP : (∑ r ∈ R, J r) + (∑ r ∈ E, J r) = ∑ r ∈ P, J r := sum_sdiff hEP
  have hsplitAll := (sum_sdiff (f := J) (subset_univ P)).trans hTotal
  omega

private theorem pure_pair_joint_lower_bound (P : Finset (Q 4)) (hP : P.card = 8)
    (J : Q 4 → ℕ) (hTotal : (∑ r : Q 4, J r) = 387)
    (hMixed : ∀ r ∉ P, J r ≤ 21)
    (hExposed : ∀ r ∈ P, r ∉ interiors P → J r ≤ 29)
    (hInterior : ∀ r ∈ interiors P, J r ≤ 30)
    {p q : Q 4} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) :
    43 ≤ J p + J q := by
  classical
  let E : Finset (Q 4) := {p, q}
  have hEP : E ⊆ P := insert_subset hp (singleton_subset_iff.mpr hq)
  have h := pure_subset_joint_lower_bound P hP J hTotal hMixed hExposed hInterior E hEP
  have hEsum : (∑ r ∈ E, J r) = J p + J q := by
    change (∑ r ∈ ({p, q} : Finset (Q 4)), J r) = _
    rw [sum_insert (by simpa using hpq), sum_singleton]
  rw [hEsum, show E.card = 2 from card_pair hpq] at h
  omega

private theorem outside_pair_opposite_bound (P : Finset (Q 4)) (hP : P.card = 8)
    (n m : Q 4 → ℕ) (hTotal : (∑ r : Q 4, (2 * n r + m r)) = 387)
    (hMixed : ∀ r ∉ P, 2 * n r + m r ≤ 21)
    (hExposed : ∀ r ∈ P, r ∉ interiors P → 2 * n r + m r ≤ 29)
    (hInterior : ∀ r ∈ interiors P, 2 * n r + m r ≤ 30)
    {p q r : Q 4} (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (hlocal : n r + m r ≤ 17) :
    m r + 38 ≤ (2 * n p + m p) + (2 * n q + m q) := by
  classical
  let E : Finset (Q 4) := {r, p, q}
  have hEP : E ⊆ P := insert_subset hr (insert_subset hp (singleton_subset_iff.mpr hq))
  have hrE : r ∉ ({p, q} : Finset (Q 4)) := by simp [hrp, hrq]
  have hpE : p ∉ ({q} : Finset (Q 4)) := by simpa using hpq
  have hcard : E.card = 3 := by
    change ({r, p, q} : Finset (Q 4)).card = 3
    rw [card_insert_of_notMem hrE, card_pair hpq]
  have h := pure_subset_joint_lower_bound P hP (fun r => 2 * n r + m r)
    hTotal hMixed hExposed hInterior E hEP
  rw [hcard] at h
  change 387 ≤ (∑ x ∈ ({r, p, q} : Finset (Q 4)), (2 * n x + m x)) + 29 * 5 + 170 at h
  rw [sum_insert hrE, sum_insert hpE, sum_singleton] at h
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges
