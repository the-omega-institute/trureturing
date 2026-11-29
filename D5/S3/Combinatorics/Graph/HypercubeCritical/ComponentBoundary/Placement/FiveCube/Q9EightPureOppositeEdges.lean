/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOppositeEdges
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOppositeEdges
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The transverse joint budget excludes two disjoint opposite-colour pure edges. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeGirth
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SaturatedEdgeBridge
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MixedFibreOccupancy
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PurePairInvariance
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9NearlyFullBank
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9TransverseEdgeProfile
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.FiveCubeBalancedFibreCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureFibreCapacity

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SingletonFourteenEdge
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9NearFifteenBridge

/-! The eight-pure, eight-mixed branch of the inactive-contact geometry. -/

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

open Q9TransverseEdgeProfile (bank bank_eq_parityBank transverseEdgeCount
  sum_transverseEdgeCount_add_freeEdges transverseEdgeCount_le_target)
open Q9InactiveContactFibre (freeEdges)
open BalancedCubeComponentBoundary (directions)
open BalancedCriticalSpectrum (IsBalanced)
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
open private mem_parityBank freeEdges_card_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree


open Classical in
/-- In the eight-pure branch the joint cap is thirty at each pure interior. -/
private theorem joint_le_thirty_of_interior (S : Finset (Q 9))
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9) (b : Bool)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hbal : IsBalanced S) (hdeg : ∀ x ∈ S, (directions S x).card = 3)
    (P : Finset (Q 4)) (hP : P.card = 8) (c : Q 4) (hc : c ∈ interiors P)
    (hTotal : (∑ p : Q 4, (2 * (bank S g b p).card + (bank S g (!b) p).card)) = 387)
    (hMixed : ∀ p ∉ P, 2 * (bank S g b p).card + (bank S g (!b) p).card ≤ 21) :
    2 * (bank S g b c).card + (bank S g (!b) c).card ≤ 30 := by
  let n (p : Q 4) := (bank S g b p).card
  let m (p : Q 4) := (bank S g (!b) p).card
  have hsub (x : Q 9) (hx : x ∈ S) : (directions S x).card ≤ 3 := (hdeg x hx).le
  have hlift (p : Q 4) := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
  have hlocal (p : Q 4) : n p + m p ≤ 17 := by
    obtain ⟨z, hz⟩ := hlift p
    simp only [n, m, bank_eq_parityBank S g e hcover _ p hz]
    exact _root_.FiveCubeBalancedFibreCapacity.parity_banks_card_add_le_seventeen
      S (univ.map e) (by simp) z b hbal hsub
  have hempty (p : Q 4) (hp : 15 ≤ n p) : bank S g (!b) p = ∅ := by
    obtain ⟨z, hz⟩ := hlift p
    have hp' : 15 ≤ (Q9FibreTransverseDegree.parityBank S (univ.map e) z b).card := by
      simpa only [n, bank_eq_parityBank S g e hcover b p hz] using hp
    rw [bank_eq_parityBank S g e hcover (!b) p hz]
    exact Q9NearlyFullBank.opposite_eq_empty S b z e hsub hp'
  have hm0 (p : Q 4) (hp : 15 ≤ n p) : m p = 0 := by simp [m, hempty p hp]
  have h16 (p : Q 4) : n p ≤ 16 := by
    obtain ⟨z, hz⟩ := hlift p
    change (bank S g b p).card ≤ 16
    rw [bank_eq_parityBank S g e hcover b p hz]
    have hs : Q9FibreTransverseDegree.parityBank S (univ.map e) z b ⊆
        Q9FibreTransverseDegree.parityBank univ (univ.map e) z b := by
      intro x hx
      obtain ⟨_, hf, hp⟩ := mem_parityBank.mp hx
      exact mem_parityBank.mpr ⟨mem_univ _, hf, hp⟩
    exact (card_le_card hs).trans (five_axis_parity_fibre_card e z b).le
  have hsat (p : Q 4) (hp : n p + m p = 17) : n p ≤ 13 := by
    obtain ⟨z, hz⟩ := hlift p
    have h := Q9SaturatedPureFibre.chosen_card_le_of_total_seventeen S b z e hsub
    simp only [n, m, bank_eq_parityBank S g e hcover _ p hz] at hp ⊢
    exact (h hp).1
  have h32 (p : Q 4) : 2 * n p + m p ≤ 32 := by
    have ht := hlocal p
    have hn := h16 p
    by_cases ht' : n p + m p = 17
    · have := hsat p ht'
      omega
    · omega
  have hOut : n c = 16 → 48 ≤ ∑ i : Fin 4, m (BalancedCriticalSpectrum.flip c i) := by
    intro hn
    obtain ⟨z, hz⟩ := hlift c
    have hfree : (freeEdges S (bank S g b c) (univ.map e)).card = 0 := by
      rw [bank_eq_parityBank S g e hcover b c hz, freeEdges_card_flip,
        ← bank_eq_parityBank S g e hcover (!b) c hz, hempty c (by omega)]
      simp [freeEdges]
    have hsum := sum_transverseEdgeCount_add_freeEdges S hdeg g e hcover b c
    rw [hfree, Nat.add_zero, show (bank S g b c).card = 16 from hn] at hsum
    exact hsum.ge.trans (sum_le_sum fun i _ => transverseEdgeCount_le_target S g b c i)
  have hnfull := no_full_chosen_interior P hP n m c hc hTotal hlocal
    (fun p _ => h32 p) hMixed hOut
  have hn := h16 c
  have ht := hlocal c
  change 2 * n c + m c ≤ 30
  by_cases hlarge : 15 ≤ n c
  · have := hm0 c hlarge
    omega
  · by_cases h : n c + m c = 17
    · have := hsat c h
      omega
    · omega

open Q9FibreTransverseDegree (parityBank)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9TransverseEdgeProfile (mem_bank)
open private projected_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter

open Classical in
/-- A six-edge loss on the free-axis budget gives the joint cap of an exposed fibre. -/
private theorem joint_le_twenty_nine_of_free_penalty (S : Finset (Q 9)) (e : Fin 5 ↪ Fin 9)
    (z : Q 9) (b : Bool) (hbal : IsBalanced S) (hdeg : ∀ x ∈ S, (directions S x).card ≤ 3) :
    let A := univ.map e
    let L := parityBank S A z b
    let R := parityBank S A z (!b)
    (freeEdges S L A).card + 6 ≤ 5 * (16 - L.card) →
      2 * L.card + R.card ≤ 29 := by
  intro A L R hfree
  have ht : L.card + R.card ≤ 17 :=
    _root_.FiveCubeBalancedFibreCapacity.parity_banks_card_add_le_seventeen
      S A (by simp [A]) z b hbal hdeg
  have hL : L.card ≤ 14 := by omega
  by_cases h17 : L.card + R.card = 17
  · have h := Q9SaturatedPureFibre.chosen_card_le_of_total_seventeen S b z e hdeg h17
    have h12 : L.card ≤ 12 := h.2 hfree
    omega
  · by_cases h14 : L.card = 14
    · have hf : 3 * R.card ≤ (freeEdges S L A).card :=
        Q9SaturatedPureFibre.three_mul_opposite_card_le_of_chosen_fourteen S b z e h14
      omega
    · omega

open Classical in
/-- The two inactive free flips bound the total chosen occupancy across an opposite pure edge. -/
private theorem opposite_edge_chosen_le_sixteen {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (p : Q 4) (i : Fin 4) :
    (bank C g b p).card + (bank D g b (BalancedCriticalSpectrum.flip p i)).card ≤ 16 := by
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
  have hz' : BalancedCriticalSpectrum.flip z (g i) ∘ g = BalancedCriticalSpectrum.flip p i := by
    change z ∘ g = p at hz
    rw [projected_flip, hz]
  have hi := (hcover (g i)).mpr ⟨i, rfl⟩
  have hb := (Q9PurePairInvariance.adjacent_fibre_orbit_packing
    b z e hi hj hk (hmissing (g i) hi).1 (hmissing (g i) hi).2).2.2.2.2
  rw [bank_eq_parityBank C g e hcover b p hz,
    bank_eq_parityBank D g e hcover b (BalancedCriticalSpectrum.flip p i) hz']
  change (parityBank C (univ.map e) z b).card +
    (parityBank D (univ.map e) (BalancedCriticalSpectrum.flip z (g i)) b).card + _ + _ ≤ 16 at hb
  omega

open Q9InactiveContactFibre (restrictToFibre mixed_five_axis_fibre_capacity)
open Q9MixedFibreOccupancy (mixed_five_axis_fibre_occupancy)
open Q9IsotropicHuang (parity)

private theorem fibre_card_eq_banks (S : Finset (Q 9)) (A : Finset (Fin 9))
    (z : Q 9) (b : Bool) :
    (restrictToFibre S A z).card =
      (parityBank S A z b).card + (parityBank S A z (!b)).card := by
  classical
  have h (x : Q 9) : (parity x ≠ b) ↔ parity x = !b := by
    cases b <;> cases parity x <;> decide
  rw [← card_filter_add_card_filter_not (s := restrictToFibre S A z) (fun x => parity x = b)]
  simp only [parityBank, h]

open Classical in
/-- Mixed patterns contribute at most twenty-one to the joint sum. -/
private theorem mixed_bank_joint_le_twenty_one {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hregC : ∀ x ∈ C, (directions C x).card = 3)
    (hregD : ∀ x ∈ D, (directions D x).card = 3)
    (p : Q 4) (hC : (bank C g b p).Nonempty) (hD : (bank D g b p).Nonempty)
    (h17 : (bank (C ∪ D) g b p).card + (bank (C ∪ D) g (!b) p).card ≤ 17) :
    2 * (bank (C ∪ D) g b p).card + (bank (C ∪ D) g (!b) p).card ≤ 21 := by
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
  let A := univ.map e
  let U := C ∪ D
  have hDis : Disjoint C D := by
    apply disjoint_left.mpr
    intro x hxc hxd
    have h := hsep x hxc x hxd
    simp at h
  have hBC : (parityBank C A z b).Nonempty := by
    rwa [bank_eq_parityBank C g e hcover b p hz] at hC
  have hBD : (parityBank D A z b).Nonempty := by
    rwa [bank_eq_parityBank D g e hcover b p hz] at hD
  let n := (parityBank U A z b).card
  let m := (parityBank U A z (!b)).card
  have hbank : parityBank U A z b = parityBank C A z b ∪ parityBank D A z b := by
    ext x
    simp only [U, mem_parityBank, mem_union]
    tauto
  have hn : n = (parityBank C A z b).card + (parityBank D A z b).card := by
    change (parityBank U A z b).card = _
    rw [hbank, card_union_of_disjoint]
    exact disjoint_left.mpr fun x hx hy =>
      disjoint_left.mp hDis (mem_parityBank.mp hx).1 (mem_parityBank.mp hy).1
  have hn6 := mixed_five_axis_fibre_capacity b z e hsep hinside hBC hBD
  change (parityBank C A z b).card + (parityBank D A z b).card ≤ 6 at hn6
  rw [← hn] at hn6
  have hs := mixed_five_axis_fibre_occupancy b z e hsep hinside hc hd hregC hregD hBC hBD
  change (_ = 6 → (restrictToFibre U A z).card ≤ 15) ∧
    (_ = 5 → (restrictToFibre U A z).card ≤ 16) at hs
  rw [← hn, fibre_card_eq_banks U A z b] at hs
  rw [bank_eq_parityBank U g e hcover b p hz, bank_eq_parityBank U g e hcover (!b) p hz] at h17 ⊢
  change n + m ≤ 17 at h17
  change 2 * n + m ≤ 21
  by_cases h6 : n = 6
  · have h : n + m ≤ 15 := hs.1 h6
    omega
  · by_cases h5 : n = 5
    · have h : n + m ≤ 16 := hs.2 h5
      omega
    · omega

open Q9ExposedFibreEdgeCapacity (adjacent_fibre_exposed_edge_capacity)

open Classical in
/-- A pure bank exposed to an opposite-colour chosen point loses six free incidences. -/
private theorem free_penalty_of_opposite_neighbour {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hD : IsBalanced D) (hdeg : ∀ y ∈ D, (directions D y).card ≤ 3)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (p : Q 4) (i : Fin 4) (hs : (bank C g b (BalancedCriticalSpectrum.flip p i)).Nonempty) :
    (freeEdges D (bank D g b p) (univ.map e)).card + 6 ≤ 5 * (16 - (bank D g b p).card) := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨hxC, hxb, hxp⟩ := mem_bank.mp hx
  have hi := (hcover (g i)).mpr ⟨i, rfl⟩
  have hproj : BalancedCriticalSpectrum.flip x (g i) ∘ g = p := by
    rw [projected_flip, hxp, BalancedCriticalSpectrum.flip_flip]
  obtain ⟨hholes, hbound, _⟩ := adjacent_fibre_exposed_edge_capacity b hxC hxb hsep e
    hi hj hk hjk (hmissing _ hi).1 (hmissing _ hi).2 hD hdeg
  rw [hholes] at hbound
  rw [bank_eq_parityBank D g e hcover b p hproj]
  exact hbound

open BalancedCubeComponentBoundary (mem_directions regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open private balanced_union from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram

open private paritySide from
  D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeLowerBound
open private regular_parity_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9BoundaryGram

open Classical in
private theorem parity_filter_card (S : Finset (Q 9)) (t : Bool)
    (hreg : ((hypercube 9).induce (S : Set (Q 9))).IsRegularOfDegree 3) :
    2 * (S.filter fun x => parity x = t).card = S.card := by
  have hpar : (paritySide S t).card = (S.filter fun x => parity x = t).card := by
    refine card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨x.property, (mem_filter.mp hx).2⟩
    · intro x _ y _ he
      exact Subtype.ext he
    · intro x hx
      obtain ⟨hxS, hxT⟩ := mem_filter.mp hx
      let y : (S : Set (Q 9)) := ⟨x, hxS⟩
      exact ⟨y, mem_filter.mpr ⟨mem_univ y, hxT⟩, rfl⟩
  rw [← hpar]
  exact regular_parity_card S t (by decide) hreg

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

private theorem transverse_budget (D : Finset (Q 9))
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9) (b : Bool) (q : Q 4) (i : Fin 4)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ a, g a = j)
    (hdeg : ∀ x ∈ D, (directions D x).card = 3)
    (special : ℕ) (hspecial : (bank D g (!b) (flip q i)).card ≤ special)
    (hother : ∀ a, a ≠ i → (bank D g (!b) (flip q a)).card ≤ 9) :
    3 * (bank D g b q).card ≤ special + 27 + 3 * (bank D g (!b) q).card := by
  classical
  let incoming := fun a => transverseEdgeCount D g b q a
  have hbalance := Q9TransverseEdgeProfile.cubic_bank_incidence_balance D hdeg g e hcover b q
  change (∑ a, incoming a) + 3 * (bank D g (!b) q).card =
    (∑ a : Fin 4, transverseEdgeCount D g b (flip q a) a) +
      3 * (bank D g b q).card at hbalance
  have hi : incoming i ≤ special :=
    (transverseEdgeCount_le_target D g b q i).trans hspecial
  have hrest : (∑ a ∈ (univ.erase i), incoming a) ≤ 27 := by
    calc
      _ ≤ ∑ _a ∈ (univ.erase i), (9 : ℕ) := sum_le_sum fun a ha =>
        (transverseEdgeCount_le_target D g b q a).trans (hother a (mem_erase.mp ha).1)
      _ = 27 := by simp
  have hs := sum_erase_add (s := (univ : Finset (Fin 4))) incoming (mem_univ i)
  omega

set_option maxHeartbeats 5000000 in
-- Shared cubic and fibre bounds are elaborated once for all three edge obstructions.
open Classical in
private theorem geometric_edge_obstructions {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (P : Finset (Q 4)) (hP : P.card = 8) (colour : Q 4 → Bool)
    (hpure : ∀ p ∈ P, if colour p then bank C g b p = ∅ else bank D g b p = ∅)
    (hmixed : ∀ p ∉ P, (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty)
    (hsize : C.card + D.card = 258)
    : (∀ {p q r s : Q 4}, p ∈ P → q ∈ P → r ∈ P → s ∈ P →
        hammingDist p q = 1 → hammingDist r s = 1 → colour p ≠ colour q →
        colour r ≠ colour s → Disjoint ({p, q} : Finset (Q 4)) {r, s} → False) ∧
      (∀ {p q : Q 4}, p ∈ P → q ∈ P → hammingDist p q = 1 → colour p ≠ colour q →
        (bank (C ∪ D) g b p).card + (bank (C ∪ D) g b q).card ≤ 15) ∧
      (∀ {p q : Q 4}, p ∈ P → q ∈ P → hammingDist p q = 1 → colour p ≠ colour q →
        (bank (C ∪ D) g b p).card = 1 → (bank (C ∪ D) g b q).card = 14 → False) ∧
      (∀ {p q : Q 4}, p ∈ P → q ∈ P → hammingDist p q = 1 → colour p ≠ colour q →
        (bank (C ∪ D) g b p).card + (bank (C ∪ D) g b q).card ≤ 14) := by
  have hC := fun x hx => regular_directions C hrC (x := x) hx
  have hD := fun x hx => regular_directions D hrD (x := x) hx
  let U := C ∪ D
  let A := univ.map e
  let n (p : Q 4) := (bank U g b p).card
  let m (p : Q 4) := (bank U g (!b) p).card
  let J (p : Q 4) := 2 * n p + m p
  have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) : 2 ≤ hammingDist x y := by
    rw [hammingDist_comm]
    exact hsep y hy x hx
  have hmissing' (i : Fin 9) (hi : i ∉ A) :
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 := by
    rw [minimumDisplacements_swap_two D C b]
    exact hmissing i hi
  have hNoFlip (S T : Finset (Q 9))
      (hST : ∀ x ∈ S, ∀ y ∈ T, 2 ≤ hammingDist x y) (x : Q 9) (i : Fin 9)
      (hx : x ∈ S) : BalancedCriticalSpectrum.flip x i ∉ T := by
    intro hy
    have h := hST x hx _ hy
    rw [BalancedCriticalSpectrum.flip_adj] at h
    omega
  have hdU (x : Q 9) (hx : x ∈ U) : (directions U x).card = 3 := by
    rcases mem_union.mp hx with h | h
    · have he : directions U x = directions C x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_left (hNoFlip C D hsep x i h)
      rw [he, hC x h]
    · have he : directions U x = directions D x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_right (hNoFlip D C hsep' x i h)
      rw [he, hD x h]
  have hCD : Disjoint C D := disjoint_left.mpr fun x hxc hxd => by
    have h := hsep x hxc x hxd
    simp at h
  have hSum (t : Bool) : (∑ p : Q 4, (bank U g t p).card) = 129 := by
    have hbank : (U.filter fun x => parity x = t).card =
        ∑ p : Q 4, (bank U g t p).card :=
      card_eq_sum_card_fiberwise (f := fun x : Q 9 => x ∘ g)
        (s := U.filter fun x => parity x = t) (t := (univ : Finset (Q 4)))
        (fun _ _ => mem_univ _)
    rw [← hbank]
    have ha := parity_filter_card C t hrC
    have hb := parity_filter_card D t hrD
    have hdis : Disjoint (C.filter fun x => parity x = t) (D.filter fun x => parity x = t) :=
      disjoint_left.mpr fun x hx hy =>
        disjoint_left.mp hCD (mem_filter.mp hx).1 (mem_filter.mp hy).1
    change ((C ∪ D).filter fun x => parity x = t).card = 129
    rw [filter_union, card_union_of_disjoint hdis]
    omega
  have hTotal : (∑ p : Q 4, J p) = 387 := by
    simp only [J, n, m, sum_add_distrib, ← mul_sum, hSum]
    decide
  have hbU : IsBalanced U := balanced_union hCD (fun x hxc y hyd h => by
    change hammingDist x y = 1 at h
    have := hsep x hxc y hyd
    omega) hc hd
  have h17 (p : Q 4) : n p + m p ≤ 17 := by
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    simp only [n, m, bank_eq_parityBank U g e hcover _ p hz]
    exact _root_.FiveCubeBalancedFibreCapacity.parity_banks_card_add_le_seventeen
      U A (by simp [A]) z b hbU (fun x hx => (hdU x hx).le)
  have hMixedJ (p : Q 4) (hp : p ∉ P) : J p ≤ 21 :=
    mixed_bank_joint_le_twenty_one b g e hcover hsep hinside hc hd hC hD p
      (hmixed p hp).1 (hmixed p hp).2 (h17 p)
  have hBU (p : Q 4) : bank U g b p = bank C g b p ∪ bank D g b p := by
    ext x
    simp only [mem_bank, U, mem_union]
    constructor
    · rintro ⟨hC | hD, hpar, hproj⟩
      · exact Or.inl ⟨hC, hpar, hproj⟩
      · exact Or.inr ⟨hD, hpar, hproj⟩
    · rintro (⟨hC, hpar, hproj⟩ | ⟨hD, hpar, hproj⟩)
      · exact ⟨Or.inl hC, hpar, hproj⟩
      · exact ⟨Or.inr hD, hpar, hproj⟩
  have hpC (p : Q 4) (hp : p ∈ P) (h : colour p = false) : bank U g b p = bank C g b p := by
    rw [hBU, show bank D g b p = ∅ by simpa [h] using hpure p hp, union_empty]
  have hpD (p : Q 4) (hp : p ∈ P) (h : colour p = true) : bank U g b p = bank D g b p := by
    rw [hBU, show bank C g b p = ∅ by simpa [h] using hpure p hp, empty_union]
  have hFreeC (p : Q 4) : freeEdges U (bank C g b p) A = freeEdges C (bank C g b p) A := by
    ext v
    simp only [freeEdges, product_eq_sprod, mem_filter, mem_product, mem_union, U]
    exact and_congr_right fun hv => or_iff_left (hNoFlip C D hsep _ _ (mem_bank.mp hv.1).1)
  have hFreeD (p : Q 4) : freeEdges U (bank D g b p) A = freeEdges D (bank D g b p) A := by
    ext v
    simp only [freeEdges, product_eq_sprod, mem_filter, mem_product, mem_union, U]
    exact and_congr_right fun hv => or_iff_right (hNoFlip D C hsep' _ _ (mem_bank.mp hv.1).1)
  have hExposed (p : Q 4) (hp : p ∈ P) (hi : p ∉ interiors P) : J p ≤ 29 := by
    have h : ¬ ∀ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ P :=
      fun h => hi (mem_filter.mpr ⟨hp, h⟩)
    obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    have hbound : (freeEdges U (bank U g b p) A).card + 6 ≤ 5 * (16 - n p) := by
      unfold n
      cases hpC' : colour p
      · rw [hpC p hp hpC', hFreeC]
        exact free_penalty_of_opposite_neighbour b g e hcover hsep' hc
          (fun x hx => (hC x hx).le) hj hk hjk hmissing' p i (hmixed _ hi).2
      · rw [hpD p hp hpC', hFreeD]
        exact free_penalty_of_opposite_neighbour b g e hcover hsep hd
          (fun x hx => (hD x hx).le) hj hk hjk hmissing p i (hmixed _ hi).1
    rw [show n p = (bank U g b p).card from rfl, bank_eq_parityBank U g e hcover b p hz] at hbound
    have hJ := joint_le_twenty_nine_of_free_penalty U e z b hbU
      (fun x hx => (hdU x hx).le) hbound
    simpa only [J, n, m, bank_eq_parityBank U g e hcover _ p hz] using hJ
  have hEdge (p q : Q 4) (hp : p ∈ P) (hq : q ∈ P) (hadj : hammingDist p q = 1)
      (hc : colour p ≠ colour q) : n p + n q ≤ 16 := by
    obtain ⟨i, rfl⟩ := BalancedCubeGirth.adjacent_exists_flip
      (show (hypercube 4).Adj p q from hadj)
    unfold n
    cases hp' : colour p <;> cases hq' : colour (BalancedCriticalSpectrum.flip p i)
    · exact (hc (hp'.trans hq'.symm)).elim
    · rw [hpC p hp hp', hpD _ hq hq']
      exact opposite_edge_chosen_le_sixteen b g e hcover hj hk hmissing p i
    · rw [hpD p hp hp', hpC _ hq hq']
      exact opposite_edge_chosen_le_sixteen b g e hcover hj hk hmissing' p i
    · exact (hc (hp'.trans hq'.symm)).elim
  have hInterior (r : Q 4) (hr : r ∈ interiors P) : J r ≤ 30 :=
    joint_le_thirty_of_interior U g e b hcover hbU hdU P hP r hr hTotal hMixedJ
  have hnlt (a : Q 4) (ha : a ∈ P) : n a < 16 := by
    have hcap : J a ≤ 30 := by
      by_cases hi : a ∈ interiors P
      · exact hInterior a hi
      · exact (hExposed a ha hi).trans (by decide)
    change 2 * n a + m a ≤ 30 at hcap
    omega
  have hDisjoint : ∀ {p q r s : Q 4}, p ∈ P → q ∈ P → r ∈ P → s ∈ P →
      hammingDist p q = 1 → hammingDist r s = 1 → colour p ≠ colour q →
      colour r ≠ colour s → Disjoint ({p, q} : Finset (Q 4)) {r, s} → False := by
    intro p q r s hp hq hr hs hpq hrs hpqc hrsc he
    exact no_two_disjoint_opposite_edges P hP colour J n hTotal hMixedJ hExposed hInterior
      (fun p => by have := h17 p; change 2 * n p + m p ≤ n p + 17; omega)
      hEdge hp hq hr hs hpq hrs hpqc hrsc he
  have hFifteen : ∀ {p q : Q 4}, p ∈ P → q ∈ P → hammingDist p q = 1 →
      colour p ≠ colour q → n p + n q ≤ 15 := by
    intro p q hp hq hadj hpqc
    change n p + n q ≤ 15
    have h16 := hEdge p q hp hq hadj hpqc
    by_contra hlarge
    have hsat : n p + n q = 16 := by omega
    have hpq : p ≠ q := by
      intro h
      subst q
      simpa using hadj
    have hlow := pure_pair_joint_lower_bound P hP J hTotal hMixedJ hExposed hInterior hp hq hpq
    have hnp := hnlt p hp
    have hnq := hnlt q hq
    have hOpp : m p + m q ≤ 10 := by
      obtain ⟨i, rfl⟩ := BalancedCubeGirth.adjacent_exists_flip
        (show (hypercube 4).Adj p q from hadj)
      obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
      have hz' : flip z (g i) ∘ g = flip p i := by
        change z ∘ g = p at hz
        rw [projected_flip, hz]
      have hi := (hcover (g i)).mpr ⟨i, rfl⟩
      have hParity (X Y : Finset (Q 9))
          (hsepXY : ∀ x ∈ X, ∀ y ∈ Y, 2 ≤ hammingDist x y)
          (hunion : X ∪ Y = U)
          (hleft : bank U g b p = bank X g b p)
          (hright : bank U g b (flip p i) = bank Y g b (flip p i))
          (hmiss : ({g i, j} : Finset (Fin 9)) ∉ minimumDisplacements X Y b 2 ∧
            ({g i, k} : Finset (Fin 9)) ∉ minimumDisplacements X Y b 2) :
          m p + m (flip p i) ≤ 10 := by
        have hL : (bank U g b p).Nonempty := card_pos.mp (by change 0 < n p; omega)
        have hR : (bank U g b (flip p i)).Nonempty := card_pos.mp (by
          change 0 < n (flip p i)
          omega)
        rw [hleft, bank_eq_parityBank X g e hcover b p hz] at hL
        rw [hright, bank_eq_parityBank Y g e hcover b (flip p i) hz'] at hR
        have hSatXY := hsat
        change (bank U g b p).card + (bank U g b (flip p i)).card = 16 at hSatXY
        rw [hleft, hright, bank_eq_parityBank X g e hcover b p hz,
          bank_eq_parityBank Y g e hcover b (flip p i) hz'] at hSatXY
        have hdegXY : ∀ u ∈ X ∪ Y, (directions (X ∪ Y) u).card ≤ 3 := by
          rw [hunion]
          exact fun u hu => (hdU u hu).le
        have hbalXY : IsBalanced (X ∪ Y) := hunion ▸ hbU
        have hsepGraph (x : Q 9) (hx : x ∈ X) (y : Q 9) (hy : y ∈ Y) :
            ¬ (hypercube 9).Adj x y := by
          intro ha
          have hh := hsepXY x hx y hy
          change hammingDist x y = 1 at ha
          omega
        have hr := Q9SaturatedEdgeBridge.saturated_opposite_banks_le_ten b z e hi hj hk hjk
          hmiss.1 hmiss.2 hL hR hSatXY hsepGraph hdegXY hbalXY
        rw [hunion] at hr
        simpa only [m, bank_eq_parityBank U g e hcover (!b) p hz,
          bank_eq_parityBank U g e hcover (!b) (flip p i) hz'] using hr
      cases hp' : colour p <;> cases hq' : colour (flip p i)
      · exact (hpqc (hp'.trans hq'.symm)).elim
      · exact hParity C D hsep rfl (hpC p hp hp') (hpD _ hq hq') (hmissing _ hi)
      · exact hParity D C hsep' (union_comm _ _) (hpD p hp hp') (hpC _ hq hq') (hmissing' _ hi)
      · exact (hpqc (hp'.trans hq'.symm)).elim
    change 43 ≤ (2 * n p + m p) + (2 * n q + m q) at hlow
    omega

  have hNoSingleton : ∀ {p q : Q 4}, p ∈ P → q ∈ P → hammingDist p q = 1 →
      colour p ≠ colour q → n p = 1 → n q = 14 → False := by
    intro p q hp hq hadj hpqc hpone hqfourteen
    obtain ⟨a, rfl⟩ := BalancedCubeGirth.adjacent_exists_flip
      (show (hypercube 4).Adj p q from hadj)
    let q := flip p a
    have hqp : flip q a = p := BalancedCriticalSpectrum.flip_flip p a
    have hpq : p ≠ q := by
      intro he
      change hammingDist p q = 1 at hadj
      rw [← he, hammingDist_self] at hadj
      omega
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    have hz' : flip z (g a) ∘ g = q := by
      change z ∘ g = p at hz
      rw [projected_flip, hz]
    have ha := (hcover (g a)).mpr ⟨a, rfl⟩
    have hCut (X Y : Finset (Q 9))
        (hunion : X ∪ Y = U)
        (hsepXY : ∀ x ∈ X, ∀ y ∈ Y, 2 ≤ hammingDist x y)
        (hinsideXY : ∀ T ∈ minimumDisplacements X Y b 2, ¬ T ⊆ A)
        (hmiss : ({g a, j} : Finset (Fin 9)) ∉ minimumDisplacements X Y b 2 ∧
          ({g a, k} : Finset (Fin 9)) ∉ minimumDisplacements X Y b 2)
        (hdegY : ∀ y ∈ Y, (directions Y y).card = 3)
        (hmix : ∀ t ∉ P, (bank X g b t).Nonempty ∧ (bank Y g b t).Nonempty)
        (hleft : bank U g b p = bank X g b p)
        (hright : bank U g b q = bank Y g b q) : False := by
      have hLo : (bank X g b p).Nonempty := card_pos.mp (by
        rw [← hleft]
        change 0 < n p
        omega)
      have hHi : (bank Y g b q).card = 14 := by
        rw [← hright]
        exact hqfourteen
      have hHiA := hHi
      rw [bank_eq_parityBank X g e hcover b p hz] at hLo
      rw [bank_eq_parityBank Y g e hcover b q hz'] at hHiA
      obtain ⟨x, hx⟩ := hLo
      have hsepGraph (x : Q 9) (hx : x ∈ X) (y : Q 9) (hy : y ∈ Y) :
          ¬ (hypercube 9).Adj x y := by
        intro hab
        have h := hsepXY x hx y hy
        change hammingDist x y = 1 at hab
        omega
      have hdegXY : ∀ u ∈ X ∪ Y, (directions (X ∪ Y) u).card ≤ 3 := by
        rw [hunion]
        exact fun u hu => (hdU u hu).le
      obtain ⟨hLowX, hLowY, hHigh⟩ :=
        Q9SingletonFourteenEdge.singleton_fourteen_opposite_caps b z e ha hj hk hjk
          hmiss.1 hmiss.2 hsepGraph hdegXY hx hHiA
      change (parityBank X A z (!b)).card ≤ 2 at hLowX
      change (parityBank Y A z (!b)).card ≤ 11 at hLowY
      change (parityBank (X ∪ Y) A (flip z (g a)) (!b)).card ≤ 1 at hHigh
      rw [hunion, ← bank_eq_parityBank U g e hcover (!b) q hz'] at hHigh
      rw [← bank_eq_parityBank X g e hcover (!b) p hz] at hLowX
      rw [← bank_eq_parityBank Y g e hcover (!b) p hz] at hLowY
      have hYsub (t : Q 4) : bank Y g (!b) t ⊆ bank U g (!b) t := by
        intro v hv
        rw [← hunion]
        obtain ⟨hvY, hvb, hvt⟩ := mem_bank.mp hv
        exact mem_bank.mpr ⟨mem_union_right _ hvY, hvb, hvt⟩
      have hLow : m p ≤ 13 := by
        have hu : bank U g (!b) p = bank X g (!b) p ∪ bank Y g (!b) p := by
          rw [← hunion]
          ext v
          simp only [mem_bank, mem_union]
          exact or_and_right
        have h := card_union_le (bank X g (!b) p) (bank Y g (!b) p)
        rw [← hu] at h
        exact h.trans (Nat.add_le_add hLowX hLowY)
      have hbound : J p + J q ≤ 44 := by
        change n p = 1 at hpone
        change n q = 14 at hqfourteen
        change m q ≤ 1 at hHigh
        change (2 * n p + m p) + (2 * n q + m q) ≤ 44
        omega
      have hspecial : (bank Y g (!b) (flip q a)).card ≤ 11 := by
        rw [hqp]
        exact hLowY
      have hYHigh := (card_le_card (hYsub q)).trans hHigh
      have hreceive (l : Fin 4) (hla : l ≠ a) :
          (bank Y g (!b) (flip q l)).card ≤ 9 := by
        let t := flip q l
        by_cases ht : t ∈ P
        · have htp : t ≠ p := by
            intro he
            exact hla (BalancedCubeComponentBoundary.flip_injective q (he.trans hqp.symm))
          have htq : t ≠ q := by
            intro he
            have hdist : hammingDist q t = 1 := BalancedCriticalSpectrum.flip_adj q l
            rw [he, hammingDist_self] at hdist
            omega
          have hm := outside_pair_opposite_bound P hP n m hTotal hMixedJ hExposed hInterior
            hp hq ht hpq htp htq (h17 t)
          change m t + 38 ≤ J p + J q at hm
          exact (card_le_card (hYsub t)).trans (show m t ≤ 9 by omega)
        · obtain ⟨u, hu⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) t
          obtain ⟨hX, hY⟩ := hmix t ht
          rw [bank_eq_parityBank X g e hcover b t hu] at hX
          rw [bank_eq_parityBank Y g e hcover b t hu] at hY
          rw [bank_eq_parityBank Y g e hcover (!b) t hu]
          exact Q9MixedFibreOccupancy.mixed_opposite_card_le_nine b u e hsepXY hinsideXY
            (fun v hv => (hdegY v hv).le) hX hY
      have h := transverse_budget Y g e b q a hcover hdegY 11 hspecial hreceive
      omega
    change n p = 1 at hpone
    change n q = 14 at hqfourteen
    cases hp' : colour p <;> cases hq' : colour q
    · exact (hpqc (hp'.trans hq'.symm)).elim
    · exact hCut C D rfl hsep hinside (hmissing _ ha) hD hmixed
        (hpC p hp hp') (hpD _ hq hq')
    · have hins : ∀ T ∈ minimumDisplacements D C b 2, ¬ T ⊆ A := by
        intro T hT
        rw [minimumDisplacements_swap_two D C b] at hT
        exact hinside T hT
      exact hCut D C (union_comm _ _) hsep' hins (hmissing' _ ha) hC
        (fun t ht => (hmixed t ht).symm) (hpD p hp hp') (hpC _ hq hq')
    · exact (hpqc (hp'.trans hq'.symm)).elim

  have hNoZeroFifteen {p q : Q 4} (hp : p ∈ P) (hq : q ∈ P)
      (hadj : hammingDist q p = 1) (hzero : n p = 0) (hfull : n q = 15) : False := by
    obtain ⟨i, rfl⟩ := BalancedCubeGirth.adjacent_exists_flip
      (show (hypercube 4).Adj q p from hadj)
    let p := flip q i
    change n p = 0 at hzero
    have hqp : q ≠ p := by
      intro he
      change hammingDist q p = 1 at hadj
      rw [← he, hammingDist_self] at hadj
      omega
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) q
    have hlarge : 15 ≤ (parityBank U A z b).card := by
      change 15 ≤ (parityBank U (univ.map e) z b).card
      rw [← bank_eq_parityBank U g e hcover b q hz]
      exact hfull.ge
    have hEmpty := Q9NearlyFullBank.opposite_eq_empty U b z e
      (fun x hx => (hdU x hx).le) hlarge
    have hm0 : m q = 0 := by
      change (bank U g (!b) q).card = 0
      rw [bank_eq_parityBank U g e hcover (!b) q hz, hEmpty, card_empty]
    have hqI : q ∈ interiors P := by
      by_contra hi
      have hcap := hExposed q hq hi
      change 2 * n q + m q ≤ 29 at hcap
      omega
    have hmp := h17 p
    have hpair : J p + J q ≤ 47 := by
      change (2 * n p + m p) + (2 * n q + m q) ≤ 47
      omega
    have hspecial : (bank U g (!b) (flip q i)).card ≤ 17 := by
      change m p ≤ 17
      omega
    have hother (l : Fin 4) (hl : l ≠ i) : (bank U g (!b) (flip q l)).card ≤ 9 := by
      let t := flip q l
      have ht := (mem_filter.mp hqI).2 l
      have htp : t ≠ p := fun he => hl (BalancedCubeComponentBoundary.flip_injective q he)
      have htq : t ≠ q := by
        intro he
        have hdist : hammingDist q t = 1 := BalancedCriticalSpectrum.flip_adj q l
        rw [he, hammingDist_self] at hdist
        omega
      have hm := outside_pair_opposite_bound P hP n m hTotal hMixedJ hExposed hInterior
        hp hq ht hqp.symm htp htq (h17 t)
      change m t + 38 ≤ J p + J q at hm
      change m t ≤ 9
      omega
    have hcount := transverse_budget U g e b q i hcover hdU 17 hspecial hother
    change 3 * n q ≤ 17 + 27 + 3 * m q at hcount
    omega
  refine ⟨hDisjoint, hFifteen, hNoSingleton, ?_⟩
  · intro p q hp hq hadj hpqc
    change n p + n q ≤ 14
    have hle := hFifteen hp hq hadj hpqc
    by_contra hlarge
    have h15 : n p + n q = 15 := by omega
    have hpPos : 0 < n p := by
      by_contra h
      exact hNoZeroFifteen hp hq ((hammingDist_comm q p).trans hadj)
        (by omega) (by omega)
    have hqPos : 0 < n q := by
      by_contra h
      exact hNoZeroFifteen hq hp hadj (by omega) (by omega)
    have hpq : p ≠ q := by
      intro he
      subst q
      simpa using hadj
    have hlow := pure_pair_joint_lower_bound P hP J hTotal hMixedJ hExposed hInterior hp hq hpq
    have h13 : 13 ≤ m p + m q := by
      change 43 ≤ (2 * n p + m p) + (2 * n q + m q) at hlow
      omega
    have hsplit : (n p = 1 ∧ n q = 14) ∨ (n p = 14 ∧ n q = 1) := by
      obtain ⟨i, rfl⟩ := BalancedCubeGirth.adjacent_exists_flip
        (show (hypercube 4).Adj p q from hadj)
      obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
      have hz' : flip z (g i) ∘ g = flip p i := by
        change z ∘ g = p at hz
        rw [projected_flip, hz]
      have hi := (hcover (g i)).mpr ⟨i, rfl⟩
      have hParity (X Y : Finset (Q 9))
          (hsepXY : ∀ x ∈ X, ∀ y ∈ Y, 2 ≤ hammingDist x y)
          (hunion : X ∪ Y = U)
          (hleft : bank U g b p = bank X g b p)
          (hright : bank U g b (flip p i) = bank Y g b (flip p i))
          (hmiss : ({g i, j} : Finset (Fin 9)) ∉ minimumDisplacements X Y b 2 ∧
            ({g i, k} : Finset (Fin 9)) ∉ minimumDisplacements X Y b 2) :
          (n p = 1 ∧ n (flip p i) = 14) ∨ (n p = 14 ∧ n (flip p i) = 1) := by
        have hL : (bank U g b p).Nonempty := card_pos.mp hpPos
        have hR : (bank U g b (flip p i)).Nonempty := card_pos.mp hqPos
        rw [hleft, bank_eq_parityBank X g e hcover b p hz] at hL
        rw [hright, bank_eq_parityBank Y g e hcover b (flip p i) hz'] at hR
        have h15XY := h15
        change (bank U g b p).card + (bank U g b (flip p i)).card = 15 at h15XY
        rw [hleft, hright, bank_eq_parityBank X g e hcover b p hz,
          bank_eq_parityBank Y g e hcover b (flip p i) hz'] at h15XY
        have h13XY := h13
        change 13 ≤ (bank U g (!b) p).card + (bank U g (!b) (flip p i)).card at h13XY
        rw [← hunion, bank_eq_parityBank (X ∪ Y) g e hcover (!b) p hz,
          bank_eq_parityBank (X ∪ Y) g e hcover (!b) (flip p i) hz'] at h13XY
        have hdegXY : ∀ u ∈ X ∪ Y, (directions (X ∪ Y) u).card ≤ 3 := by
          rw [hunion]
          exact fun u hu => (hdU u hu).le
        have hbalXY : IsBalanced (X ∪ Y) := hunion ▸ hbU
        have hsepGraph (x : Q 9) (hx : x ∈ X) (y : Q 9) (hy : y ∈ Y) :
            ¬ (hypercube 9).Adj x y := by
          intro ha
          have hh := hsepXY x hx y hy
          change hammingDist x y = 1 at ha
          omega
        have hr := Q9NearFifteenBridge.near_fifteen_opposite_edge_split b z e hi hj hk hjk
          hmiss.1 hmiss.2 hL hR h15XY hsepGraph hdegXY hbalXY h13XY
        simpa only [n, hleft, hright, bank_eq_parityBank X g e hcover b p hz,
          bank_eq_parityBank Y g e hcover b (flip p i) hz'] using hr
      cases hp' : colour p <;> cases hq' : colour (flip p i)
      · exact (hpqc (hp'.trans hq'.symm)).elim
      · exact hParity C D hsep rfl (hpC p hp hp') (hpD _ hq hq') (hmissing _ hi)
      · exact hParity D C hsep' (union_comm _ _) (hpD p hp hp') (hpC _ hq hq') (hmissing' _ hi)
      · exact (hpqc (hp'.trans hq'.symm)).elim
    rcases hsplit with h | h
    · exact hNoSingleton hp hq hadj hpqc h.1 h.2
    · exact hNoSingleton hq hp ((hammingDist_comm q p).trans hadj) (Ne.symm hpqc) h.2 h.1


open Classical in
/-- In the eight-pure, eight-mixed geometry, opposite pure edges cannot be disjoint. -/
theorem no_disjoint_edges_of_geometry {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (P : Finset (Q 4)) (hP : P.card = 8) (colour : Q 4 → Bool)
    (hpure : ∀ p ∈ P, if colour p then bank C g b p = ∅ else bank D g b p = ∅)
    (hmixed : ∀ p ∉ P, (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty)
    (hsize : C.card + D.card = 258)
    {p q r s : Q 4} (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (hs : s ∈ P)
    (hpq : hammingDist p q = 1) (hrs : hammingDist r s = 1)
    (hpqc : colour p ≠ colour q) (hrsc : colour r ≠ colour s)
    (he : Disjoint ({p, q} : Finset (Q 4)) {r, s}) : False :=
  (geometric_edge_obstructions b g e hcover hsep hinside hc hd hrC hrD hj hk hjk hmissing
    P hP colour hpure hmixed hsize).1 hp hq hr hs hpq hrs hpqc hrsc he

open Classical in
/-- An opposite-colour edge cannot fill the sixteen slots of the double-flip packing. -/
theorem opposite_edge_chosen_le_fifteen {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (P : Finset (Q 4)) (hP : P.card = 8) (colour : Q 4 → Bool)
    (hpure : ∀ p ∈ P, if colour p then bank C g b p = ∅ else bank D g b p = ∅)
    (hmixed : ∀ p ∉ P, (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty)
    (hsize : C.card + D.card = 258)
    {p q : Q 4} (hp : p ∈ P) (hq : q ∈ P) (hpq : hammingDist p q = 1)
    (hpqc : colour p ≠ colour q) :
    (bank (C ∪ D) g b p).card + (bank (C ∪ D) g b q).card ≤ 15 :=
  (geometric_edge_obstructions b g e hcover hsep hinside hc hd hrC hrD hj hk hjk hmissing
    P hP colour hpure hmixed hsize).2.1 hp hq hpq hpqc

open Classical in
/-- The two-hole transverse incidence bound excludes the singleton--fourteen split. -/
theorem no_singleton_fourteen_opposite_edge {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (P : Finset (Q 4)) (hP : P.card = 8) (colour : Q 4 → Bool)
    (hpure : ∀ p ∈ P, if colour p then bank C g b p = ∅ else bank D g b p = ∅)
    (hmixed : ∀ p ∉ P, (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty)
    (hsize : C.card + D.card = 258)
    {p q : Q 4} (hp : p ∈ P) (hq : q ∈ P) (hpq : hammingDist p q = 1)
    (hpqc : colour p ≠ colour q)
    (hOne : (bank (C ∪ D) g b p).card = 1)
    (hFourteen : (bank (C ∪ D) g b q).card = 14) : False :=
  (geometric_edge_obstructions b g e hcover hsep hinside hc hd hrC hrD hj hk hjk hmissing
    P hP colour hpure hmixed hsize).2.2.1 hp hq hpq hpqc hOne hFourteen

open Classical in
/-- An opposite-colour pure edge uses at most fourteen chosen slots. -/
theorem opposite_edge_chosen_le_fourteen {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (P : Finset (Q 4)) (hP : P.card = 8) (colour : Q 4 → Bool)
    (hpure : ∀ p ∈ P, if colour p then bank C g b p = ∅ else bank D g b p = ∅)
    (hmixed : ∀ p ∉ P, (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty)
    (hsize : C.card + D.card = 258)
    {p q : Q 4} (hp : p ∈ P) (hq : q ∈ P) (hpq : hammingDist p q = 1)
    (hpqc : colour p ≠ colour q) :
    (bank (C ∪ D) g b p).card + (bank (C ∪ D) g b q).card ≤ 14 :=
  (geometric_edge_obstructions b g e hcover hsep hinside hc hd hrC hrD hj hk hjk hmissing
    P hP colour hpure hmixed hsize).2.2.2 hp hq hpq hpqc

#print axioms opposite_edge_chosen_le_fourteen

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges
