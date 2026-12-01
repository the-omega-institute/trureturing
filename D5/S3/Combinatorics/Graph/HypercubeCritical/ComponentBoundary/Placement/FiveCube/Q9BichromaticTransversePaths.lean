/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9BichromaticTransversePaths
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.InformationTheory.Hamming]
   utility: none
   digest: Seven bichromatic pure patterns without a closed star have two disjoint transverse paths. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.CubicContactDistance
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity

/-! Disjoint two-step paths between the two pure classes of the transverse four-cube. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube

open Finset
open BalancedCriticalSpectrum (Q flip flip_adj)
open BalancedCubeComponentBoundary (flip_injective)
open CubicContactDistance (hamming_flip_of_ne)
open private closedPattern closedPattern_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private two_closed_patterns_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity

private def antipode (p : Q 4) : Q 4 := fun i => !p i

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
-- The closed-star identity checks all pairs in the transverse four-cube.
private theorem far_iff_mem_antipode_star :
    ∀ p q : Q 4, 3 ≤ hammingDist p q ↔ q ∈ closedPattern (antipode p) := by decide

private theorem card_le_two_of_cross_far {U V : Finset (Q 4)} (hV : 2 ≤ V.card)
    (hfar : ∀ p ∈ V, ∀ q ∈ U, 3 ≤ hammingDist p q) : U.card ≤ 2 := by
  obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.mp (show 1 < V.card by omega)
  have hne : antipode p ≠ antipode q := by
    intro h
    apply hpq
    funext i
    simpa only [antipode, Bool.not_not] using congrArg Bool.not (congrFun h i)
  have hunion := two_closed_patterns_card (antipode p) (antipode q) hne
  have hsum := card_union_add_card_inter (closedPattern (antipode p))
    (closedPattern (antipode q))
  rw [closedPattern_card (antipode p), closedPattern_card (antipode q)] at hsum
  have hsub : U ⊆ closedPattern (antipode p) ∩ closedPattern (antipode q) := by
    intro r hr
    exact mem_inter.mpr ⟨(far_iff_mem_antipode_star p r).mp (hfar p hp r hr),
      (far_iff_mem_antipode_star q r).mp (hfar q hq r hr)⟩
  have hcard := card_le_card hsub
  omega

private theorem card_le_four_of_cross_far {U V : Finset (Q 4)} (hV : 0 < V.card)
    (hfar : ∀ p ∈ V, ∀ q ∈ U, 3 ≤ hammingDist p q)
    (hstar : ∀ p : Q 4, ¬ closedPattern p ⊆ U) : U.card ≤ 4 := by
  obtain ⟨p, hp⟩ := card_pos.mp hV
  have hsub : U ⊆ closedPattern (antipode p) := by
    intro q hq
    exact (far_iff_mem_antipode_star p q).mp (hfar p hp q hq)
  by_contra hU
  have hcard : (closedPattern (antipode p)).card ≤ U.card := by
    rw [closedPattern_card]
    omega
  have heq := eq_of_subset_of_card_le hsub hcard
  apply hstar (antipode p)
  simpa only [heq] using (Finset.Subset.rfl : U ⊆ U)

private theorem cross_far_card_add_le_five {U V : Finset (Q 4)}
    (hU : 0 < U.card) (hV : 0 < V.card)
    (hfar : ∀ p ∈ U, ∀ q ∈ V, 3 ≤ hammingDist p q)
    (hstar : ∀ p : Q 4, ¬ closedPattern p ⊆ U ∪ V) : U.card + V.card ≤ 5 := by
  have hrev (q : Q 4) (hq : q ∈ V) (p : Q 4) (hp : p ∈ U) : 3 ≤ hammingDist q p := by
    rw [hammingDist_comm q p]
    exact hfar p hp q hq
  have hU4 := card_le_four_of_cross_far hV hrev
    (fun p hp => hstar p (hp.trans subset_union_left))
  have hV4 := card_le_four_of_cross_far hU hfar
    (fun p hp => hstar p (hp.trans subset_union_right))
  by_cases hu : 2 ≤ U.card
  · by_cases hv : 2 ≤ V.card
    · have hU2 := card_le_two_of_cross_far hv hrev
      have hV2 := card_le_two_of_cross_far hu hfar
      omega
    · omega
  · omega

private theorem exists_disjoint_distance_two_pairs (S T : Finset (Q 4))
    (hS : 2 ≤ S.card) (hT : 2 ≤ T.card) (hseven : S.card + T.card = 7)
    (hsep : ∀ p ∈ S, ∀ q ∈ T, 2 ≤ hammingDist p q)
    (hstar : ∀ p : Q 4, ¬ closedPattern p ⊆ S ∪ T) :
    ∃ p q p' q' : Q 4,
      (p ∈ S ∧ q ∈ T ∧ hammingDist p q = 2) ∧
      (p' ∈ S ∧ q' ∈ T ∧ hammingDist p' q' = 2) ∧ p ≠ p' ∧ q ≠ q' := by
  classical
  let E (p q : Q 4) : Prop := p ∈ S ∧ q ∈ T ∧ hammingDist p q = 2
  change ∃ p q p' q', E p q ∧ E p' q' ∧ p ≠ p' ∧ q ≠ q'
  have no_edge_bound {U V : Finset (Q 4)} (hUS : U ⊆ S) (hVT : V ⊆ T)
      (hU : 0 < U.card) (hV : 0 < V.card)
      (hno : ∀ p ∈ U, ∀ q ∈ V, ¬ E p q) : U.card + V.card ≤ 5 := by
    apply cross_far_card_add_le_five hU hV
    · intro p hp q hq
      have hd := hsep p (hUS hp) q (hVT hq)
      have hne : hammingDist p q ≠ 2 := fun h => hno p hp q hq ⟨hUS hp, hVT hq, h⟩
      omega
    · intro p hp
      exact hstar p (hp.trans (union_subset (hUS.trans subset_union_left) (hVT.trans subset_union_right)))
  have hedge : ∃ p q, E p q := by
    by_contra hnone
    have hbound := no_edge_bound (U := S) (V := T) Finset.Subset.rfl Finset.Subset.rfl
      (by omega) (by omega) (fun p _ q _ hpq => hnone ⟨p, q, hpq⟩)
    omega
  obtain ⟨p, q, hpq⟩ := hedge
  by_contra hmatch
  have share_endpoint {a b c d : Q 4} (hab : E a b) (hcd : E c d) : a = c ∨ b = d := by
    by_cases hac : a = c
    · exact Or.inl hac
    · right
      by_contra hbd
      exact hmatch ⟨a, b, c, d, hab, hcd, hac, hbd⟩
  -- All edges share one endpoint. Erase it and apply the bound to the six remaining vertices.
  by_cases hleft : ∀ a b, E a b → a = p
  · have hcard : (S.erase p).card + 1 = S.card := card_erase_add_one hpq.1
    have hbound := no_edge_bound (U := S.erase p) (V := T)
      (erase_subset p S) Finset.Subset.rfl (by omega) (by omega)
      (fun a ha b _ hab => (mem_erase.mp ha).1 (hleft a b hab))
    omega
  · have halt : ∃ a b, E a b ∧ a ≠ p := by
      by_contra hnone
      apply hleft
      intro a b hab
      by_contra hap
      exact hnone ⟨a, b, hab, hap⟩
    obtain ⟨a, b, hab, hap⟩ := halt
    have hbq : b = q := (share_endpoint hab hpq).resolve_left hap
    subst b
    have hright (c d : Q 4) (hcd : E c d) : d = q := by
      rcases share_endpoint hcd hpq with hcp | hdq
      · exact (share_endpoint hcd hab).resolve_left (fun hca => hap (hca.symm.trans hcp))
      · exact hdq
    have hcard : (T.erase q).card + 1 = T.card := card_erase_add_one hpq.2.1
    have hbound := no_edge_bound (U := S) (V := T.erase q)
      Finset.Subset.rfl (erase_subset q T) (by omega) (by omega)
      (fun c _ d hd hcd => (mem_erase.mp hd).1 (hright c d hcd))
    omega

private theorem two_common_neighbours {p q : Q 4} (hpq : hammingDist p q = 2) :
    ∃ r s : Q 4, r ≠ s ∧ (hammingDist p r = 1 ∧ hammingDist r q = 1) ∧
      (hammingDist p s = 1 ∧ hammingDist s q = 1) := by
  let D := univ.filter (fun i : Fin 4 => p i ≠ q i)
  have hD : D.card = 2 := hpq
  obtain ⟨i, j, hij, hpair⟩ := card_eq_two.mp hD
  have hi : i ∈ D := by simp [hpair]
  have hj : j ∈ D := by simp [hpair]
  have hmid (k : Fin 4) (hk : k ∈ D) :
      hammingDist p (flip p k) = 1 ∧ hammingDist (flip p k) q = 1 := by
    have hne : p k ≠ q k := (mem_filter.mp hk).2
    have hdist := hamming_flip_of_ne (x := p) (y := q) (i := k) hne
    exact ⟨flip_adj p k, by omega⟩
  exact ⟨flip p i, flip p j, fun h => hij (flip_injective p h), hmid i hi, hmid j hj⟩

/-- Two disjoint length-two paths join the pure classes, with both interior
vertices outside the union of the classes. -/
theorem exists_disjoint_transverse_paths (S T : Finset (Q 4)) (hdis : Disjoint S T)
    (hS : 2 ≤ S.card) (hT : 2 ≤ T.card) (hseven : S.card + T.card = 7)
    (hno : ∀ p ∈ S, ∀ q ∈ T, hammingDist p q ≠ 1)
    (hstar : ∀ p : Q 4, ¬ closedPattern p ⊆ S ∪ T) :
    ∃ p r q p' r' q' : Q 4,
      (p ∈ S ∧ q ∈ T ∧ hammingDist p q = 2 ∧ r ∉ S ∪ T ∧
        hammingDist p r = 1 ∧ hammingDist r q = 1) ∧
      (p' ∈ S ∧ q' ∈ T ∧ hammingDist p' q' = 2 ∧ r' ∉ S ∪ T ∧
        hammingDist p' r' = 1 ∧ hammingDist r' q' = 1) ∧
      p ≠ p' ∧ q ≠ q' ∧ r ≠ r' := by
  have hsep (p : Q 4) (hp : p ∈ S) (q : Q 4) (hq : q ∈ T) : 2 ≤ hammingDist p q := by
    have hne : p ≠ q := by
      intro he
      subst q
      exact disjoint_left.mp hdis hp hq
    have hpos := hammingDist_pos.mpr hne
    have hnot_one := hno p hp q hq
    omega
  obtain ⟨p, q, p', q', ⟨hp, hq, hpq⟩, ⟨hp', hq', hpq'⟩, hpp', hqq'⟩ :=
    exists_disjoint_distance_two_pairs S T hS hT hseven hsep hstar
  obtain ⟨r, _, _, hr, _⟩ := two_common_neighbours hpq
  obtain ⟨u, v, huv, hu, hv⟩ := two_common_neighbours hpq'
  have hchoose : ∃ r' : Q 4, r ≠ r' ∧ hammingDist p' r' = 1 ∧ hammingDist r' q' = 1 := by
    by_cases hru : r = u
    · exact ⟨v, fun hrv => huv (hru.symm.trans hrv), hv⟩
    · exact ⟨u, hru, hu⟩
  obtain ⟨r', hrr', hr'⟩ := hchoose
  have outside {a m b : Q 4} (ha : a ∈ S) (hb : b ∈ T)
      (ham : hammingDist a m = 1) (hmb : hammingDist m b = 1) : m ∉ S ∪ T := by
    intro hm
    rcases mem_union.mp hm with hm | hm
    · exact hno m hm b hb hmb
    · exact hno a ha m hm ham
  exact ⟨p, r, q, p', r', q', ⟨hp, hq, hpq, outside hp hq hr.1 hr.2, hr⟩,
    ⟨hp', hq', hpq', outside hp' hq' hr'.1 hr'.2, hr'⟩, hpp', hqq', hrr'⟩

set_option maxHeartbeats 700000 in
-- The proof checks the loss at both three-vertex finsets.
open scoped BigOperators in
/-- With seven pure patterns and no pure closed star, the joint-occupancy
deficit of five cannot pay for the two disjoint opposite-colour paths
forced by two pure patterns of each colour. -/
theorem small_pure_colour_of_joint_budget (S T : Finset (Q 4)) (hdis : Disjoint S T)
    (hseven : S.card + T.card = 7)
    (hno : ∀ p ∈ S, ∀ q ∈ T, hammingDist p q ≠ 1)
    (hstar : ∀ p : Q 4, ¬ closedPattern p ⊆ S ∪ T)
    (J : Q 4 → ℕ) (hJ : (∑ u : Q 4, J u) = 387)
    (hPure : ∀ u ∈ S ∪ T, J u ≤ 29)
    (hMixed : ∀ u ∉ S ∪ T, J u ≤ 21)
    (hPath : ∀ {a m b : Q 4}, a ∈ S → b ∈ T → m ∉ S ∪ T →
      hammingDist a m = 1 → hammingDist m b = 1 →
      (∑ u ∈ ({m,a,b} : Finset (Q 4)), J u) ≤ 76) :
    S.card ≤ 1 ∨ T.card ≤ 1 := by
  classical
  by_contra! hmany
  obtain ⟨p,r,q,p',r',q',⟨hp,hq,_,hr,hpr,hrq⟩,⟨hp',hq',_,hr',hpr',hrq'⟩,
    hpp',hqq',hrr'⟩ := exists_disjoint_transverse_paths S T hdis
      (by omega) (by omega) hseven hno hstar
  let P := S ∪ T
  let cap (u : Q 4) := 21 + if u ∈ P then 8 else 0
  let loss (u : Q 4) := cap u - J u
  have hpCard : P.card = 7 := by
    change (S ∪ T).card = 7
    rwa [card_union_of_disjoint hdis]
  have hcap (u : Q 4) : J u ≤ cap u := by
    by_cases hu : u ∈ P
    · have h := hPure u hu
      simp [cap, hu]
      omega
    · simpa [cap, hu] using hMixed u hu
  have hcard : Fintype.card (Q 4) = 16 := by decide
  have hcapSum : (∑ u : Q 4, cap u) = 392 := by
    simp [cap, sum_add_distrib, sum_ite_mem, hpCard, hcard]
  have hloss : (∑ u : Q 4, loss u) = 5 := by
    change (∑ u : Q 4, (cap u - J u)) = 5
    rw [sum_tsub_distrib _ (fun u _ => hcap u), hcapSum, hJ]
  have cross {a b : Q 4} (ha : a ∈ S) (hb : b ∈ T) : a ≠ b :=
    fun h => disjoint_left.mp hdis ha (h.symm ▸ hb)
  have hcost {a m b : Q 4} (ha : a ∈ S) (hb : b ∈ T) (hm : m ∉ P)
      (ham : hammingDist a m = 1) (hmb : hammingDist m b = 1) :
      3 ≤ ∑ u ∈ ({m,a,b} : Finset (Q 4)), loss u := by
    have haP : a ∈ P := mem_union_left _ ha
    have hbP : b ∈ P := mem_union_right _ hb
    have hab := cross ha hb
    have hself : m ∉ ({a,b} : Finset (Q 4)) := by
      intro h
      rw [mem_insert, mem_singleton] at h
      exact h.elim (fun he => hm (he.symm ▸ haP)) (fun he => hm (he.symm ▸ hbP))
    have ht : (∑ u ∈ ({m,a,b} : Finset (Q 4)), cap u) = 79 := by
      rw [sum_insert hself, sum_insert (by simpa only [mem_singleton] using hab), sum_singleton]
      simp [cap, hm, haP, hbP]
    have h := hPath ha hb hm ham hmb
    change 3 ≤ ∑ u ∈ ({m,a,b} : Finset (Q 4)), (cap u - J u)
    rw [sum_tsub_distrib _ (fun u _ => hcap u), ht]
    omega
  have hdisTriples : Disjoint ({r,p,q} : Finset (Q 4)) {r',p',q'} := by
    have hpP : p ∈ P := mem_union_left _ hp
    have hqP : q ∈ P := mem_union_right _ hq
    have hp'P : p' ∈ P := mem_union_left _ hp'
    have hq'P : q' ∈ P := mem_union_right _ hq'
    simp [disjoint_insert_right, hrr'.symm, hpp'.symm, hqq'.symm,
      (cross hp hq').symm, cross hp' hq,
      show p' ≠ r from fun h => hr (h ▸ hp'P),
      show q' ≠ r from fun h => hr (h ▸ hq'P),
      show r' ≠ p from fun h => hr' (h.symm ▸ hpP),
      show r' ≠ q from fun h => hr' (h.symm ▸ hqP)]
  have hsum : (∑ u ∈ ({r,p,q} ∪ {r',p',q'} : Finset (Q 4)), loss u) ≤ 5 := by
    rw [← hloss]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [sum_union hdisTriples] at hsum
  have hleft := hcost hp hq hr hpr hrq
  have hright := hcost hp' hq' hr' hpr' hrq'
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube
