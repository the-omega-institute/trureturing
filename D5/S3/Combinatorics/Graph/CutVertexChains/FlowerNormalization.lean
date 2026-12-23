/- GID: D5/S3/Combinatorics/Graph/CutVertexChains/FlowerNormalization
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Flower counts and normalization of minimizers. -/

import D5.S3.Combinatorics.Graph.CutVertexChains.Gadgets
import D5.S3.Combinatorics.Graph.BlockIncidence.Separations
import D5.S3.Combinatorics.Graph.LinearForests.TreePathCuts

/-! # Flower counts and normalization of minimizers -/

namespace D5.S3.Combinatorics.Graph.CutVertexChains

open Finset SimpleGraph
open UnicyclicMinimization

universe u

namespace Implementation

private theorem flower_block_count_bounds {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : IsInducedBlock G B) (r : B) :
    let m := Nat.card B - 1
    triangular (m : ℚ) ≤ (connectedSetsCard (G.induce B) (fun S => r ∉ S) : ℚ) ∧
      1 + triangular (m : ℚ) ≤ (rootedCount (G.induce B) r : ℚ) := by
  dsimp only
  let m := Nat.card B - 1
  have hsize := hB.card
  have hcard : Nat.card B = m + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hdel : Nat.card (({r}ᶜ : Set B) : Type _) = m := by
    have h := Set.ncard_compl_add_ncard ({r} : Set B)
    simp only [Set.ncard_singleton, hcard] at h
    exact Nat.add_right_cancel h
  constructor
  · rw [connectedSetsCard_avoiding]
    simpa only [hdel] using connectedSetCount_lower (hB.delete_connected r)
  · by_cases hm : 2 ≤ m
    · have h := (block_bounds (G.induce B) m hm hcard hB.connected hB.delete_connected).2.1 r
      rwa [withMarks_singleton] at h
    · have hm1 : m = 1 := by omega
      have h := rootedCount_ge_card hB.connected r
      rw [hcard, hm1] at h
      change 1 + triangular (m : ℚ) ≤ _
      rw [hm1]
      norm_num [triangular]
      exact_mod_cast h

private theorem connectedSetCount_strict_mono {V : Type*} [Finite V] {H G : SimpleGraph V}
    (h : H < G) : connectedSetCount H < connectedSetCount G := by
  classical
  rw [connectedSetCount_eq, connectedSetCount_eq]
  let f (S : ConnectedSets H (fun _ => True)) : ConnectedSets G (fun _ => True) :=
    ⟨S.val, S.property.1.mono (fun _ _ hadj => h.le hadj), trivial⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    exact congrArg (fun z : ConnectedSets G (fun _ => True) => z.val) he
  have hnot : ¬ G ≤ H := not_le_of_gt h
  change ¬ ∀ v w, G.Adj v w → H.Adj v w at hnot
  push Not at hnot
  obtain ⟨v, w, hvw, hmiss⟩ := hnot
  let S : Set V := {v, w}
  let a : S := ⟨v, by simp [S]⟩
  let b : S := ⟨w, by simp [S]⟩
  have hab : a ≠ b := fun he => hvw.ne (congrArg Subtype.val he)
  have hcases (x : S) : x = a ∨ x = b := by
    rcases (Set.mem_insert_iff.mp x.property : x.val = v ∨ x.val ∈ {w}) with hx | hx
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr (Subtype.ext hx)
  have hc : (G.induce S).Connected := by
    apply (connected_iff_exists_forall_reachable (G := _)).mpr
    refine ⟨a, fun x => ?_⟩
    rcases hcases x with rfl | rfl
    · exact Reachable.rfl
    · exact Adj.reachable hvw
  have hn : ¬ (H.induce S).Connected := by
    have he : H.induce S = ⊥ := by
      ext x y
      rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl
      · exact ⟨fun h => h.ne rfl, False.elim⟩
      · exact ⟨hmiss, False.elim⟩
      · exact ⟨fun h => hmiss h.symm, False.elim⟩
      · exact ⟨fun h => h.ne rfl, False.elim⟩
    intro hconn
    rw [he] at hconn
    exact hab (reachable_bot.mp (hconn a b))
  let x : ConnectedSets G (fun _ => True) := ⟨S, hc, trivial⟩
  have hx : x ∉ Set.range f := by
    rintro ⟨T, he⟩
    have hTS : T.val = S := congrArg
      (fun z : ConnectedSets G (fun _ => True) => z.val) he
    exact hn (hTS ▸ T.property.1)
  let := Fintype.ofFinite (ConnectedSets H (fun _ => True))
  let := Fintype.ofFinite (ConnectedSets G (fun _ => True))
  unfold connectedSetsCard
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem f hf hx

private theorem isTree_of_connectedSetCount_eq {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected)
    (he : (connectedSetCount G : ℚ) = triangular (Nat.card V : ℚ)) : G.IsTree := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  rcases hTG.lt_or_eq with hlt | rfl
  · have hh : (connectedSetCount T : ℚ) < connectedSetCount G := by
      exact_mod_cast connectedSetCount_strict_mono hlt
    exact False.elim ((not_lt_of_ge (he ▸ connectedSetCount_lower hT.connected)) hh)
  · exact hT

/-- At equality both block counts are minimal. Every vertex deletion is then
a tree, so an induced block of order at least three is a cycle. -/
private theorem flower_block_eq_cycle {V : Type u} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : IsInducedBlock G B) (r : B) (hsize : 3 ≤ Nat.card B)
    (hA : (connectedSetsCard (G.induce B) (fun S => r ∉ S) : ℚ) =
      triangular ((Nat.card B - 1 : ℕ) : ℚ))
    (hH : (rootedCount (G.induce B) r : ℚ) =
      1 + triangular ((Nat.card B - 1 : ℕ) : ℚ)) :
    Nonempty (cycleGraph (Nat.card B) ≃g G.induce B) := by
  classical
  let H := G.induce B
  let := Fintype.ofFinite B
  let n := Nat.card B
  let m := n - 1
  have hn : Fintype.card B = n := Nat.card_eq_fintype_card.symm
  have htotal : (connectedSetCount H : ℚ) = 1 + 2 * triangular (m : ℚ) := by
    rw [connectedSetCount_split H r, Nat.cast_add]
    change (rootedCount (G.induce B) r : ℚ) + _ = _
    linarith only [hA, hH]
  have hdel (v : B) : (H.induce ({v}ᶜ : Set B)).IsTree := by
    have hh := flower_block_count_bounds hB v
    change triangular (m : ℚ) ≤ _ ∧ 1 + triangular (m : ℚ) ≤ _ at hh
    have ht := htotal
    rw [connectedSetCount_split H v, Nat.cast_add] at ht
    have hav : (connectedSetsCard H (fun S => v ∉ S) : ℚ) = triangular (m : ℚ) := by
      linarith only [hh.1, hh.2, ht]
    rw [connectedSetsCard_avoiding] at hav
    have hm' : Nat.card (({v}ᶜ : Set B) : Type u) = m := by
      have h := Set.ncard_compl_add_ncard ({v} : Set B)
      simp only [Set.ncard_singleton] at h
      change Nat.card (({v}ᶜ : Set B) : Type u) + 1 = n at h
      omega
    exact isTree_of_connectedSetCount_eq (hB.delete_connected v) (by rw [hm']; exact hav)
  let e := H.edgeFinset.card
  have hdegrees (v : B) : e = H.degree v + (n - 2) := by
    let := Fintype.ofFinite ({v}ᶜ : Set B)
    have h := (hdel v).card_edgeFinset
    have hcompl := H.card_edgeFinset_induce_compl_singleton v
    simp only [edgeFinset, ← Set.ncard_eq_toFinset_card'] at h hcompl
    rw [hcompl] at h
    have hrem := H.card_edgeFinset_deleteIncidenceSet v
    simp only [edgeFinset, ← Set.ncard_eq_toFinset_card'] at hrem
    rw [hrem] at h
    have hc := Set.ncard_compl_add_ncard ({v} : Set B)
    simp only [Set.ncard_singleton] at hc
    have hc' : Fintype.card (({v}ᶜ : Set B) : Type u) + 1 = n := by
      rw [← Nat.card_eq_fintype_card]
      exact hc
    have hle := H.degree_le_card_edgeFinset (v := v)
    simp only [edgeFinset, ← Set.ncard_eq_toFinset_card'] at hle
    change H.edgeFinset.card = _
    simp only [edgeFinset, ← Set.ncard_eq_toFinset_card']
    omega
  let d := H.degree r
  have hdeg (v : B) : H.degree v = d := by
    have h₁ := hdegrees v
    have h₂ := hdegrees r
    change _ = H.degree r
    omega
  have hsum := H.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, hn] at hsum
  change n * d = 2 * e at hsum
  have hsumQ : (n : ℚ) * d = 2 * e := by exact_mod_cast hsum
  have he := hdegrees r
  have he' : e + 2 = d + n := by
    change 3 ≤ n at hsize
    change e = d + (n - 2) at he
    omega
  have heQ : (e : ℚ) + 2 = d + n := by exact_mod_cast he'
  have hmul : ((n : ℚ) - 2) * ((d : ℚ) - 2) = 0 := by
    nlinarith only [hsumQ, heQ]
  have hnQ : (3 : ℚ) ≤ n := by exact_mod_cast hsize
  have hdQ : (d : ℚ) = 2 := by
    rcases mul_eq_zero.mp hmul with h | h <;> linarith only [h, hnQ]
  have hd : d = 2 := by exact_mod_cast hdQ
  have h2 (v : B) : H.degree v = 2 := (hdeg v).trans hd
  have hmax : H.maxDegree ≤ 2 := H.maxDegree_le_of_forall_degree_le 2 (fun v => (h2 v).le)
  have hnt : ¬ H.IsAcyclic := by
    intro ha
    have ht : H.IsTree := ⟨hB.connected, ha⟩
    have heq := ht.card_edgeFinset
    rw [hn] at heq
    change e + 1 = n at heq
    omega
  unfold IsAcyclic at hnt
  push Not at hnt
  obtain ⟨v, p, hp⟩ := hnt
  obtain ⟨iso⟩ := cycle_iso_of_connected_degree_le_two H hB.connected hmax p hp
  have hlen : p.length = Nat.card B := by
    simpa only [Nat.card_fin] using Nat.card_congr iso.toEquiv
  exact hlen ▸ ⟨iso⟩

noncomputable def flowerParts {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (r : V) [Fintype {i // D.IsLeafAt r i}] : List ℕ :=
  (Finset.univ : Finset {i // D.IsLeafAt r i}).toList.map fun i => Nat.card (D.bag i.val) - 1

noncomputable def flowerScore {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (r : V) (R : ℚ) : ℚ :=
  let root : D.flower r := ⟨r, Set.mem_insert _ _⟩
  (connectedSetsCard (G.induce (D.flower r)) (fun S => root ∉ S) : ℚ) +
    R * (rootedCount (G.induce (D.flower r)) root : ℚ)

theorem flowerParts_spec {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r : V} (hr : InTwoBags D.bag r) [Fintype {i // D.IsLeafAt r i}] :
    (flowerParts D r).sum = Nat.card (D.flower r) - 1 ∧
      ∀ p ∈ flowerParts D r, 1 ≤ p := by
  have counts := (D.flower_counts hr).1
  refine ⟨?_, ?_⟩
  · rw [counts, Nat.add_sub_cancel]
    exact Finset.sum_map_toList _ _
  · intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    have := (D.block i.val).card
    omega

/-- The rooted score dominates its partition score at every positive coefficient. -/
theorem induced_flower_bundle {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r : V} (hr : InTwoBags D.bag r)
    [Fintype {i // D.IsLeafAt r i}] {R : ℚ} (hR : 0 < R) :
    let I := {i // D.IsLeafAt r i}
    let blockMass (i : I) := Nat.card (D.bag i.val) - 1
    let parts := flowerParts D r
    let score := flowerScore D r R
    bundleScore R parts ≤ score ∧
      (score = bundleScore R parts ↔
        ∀ i : I,
          (connectedSetsCard (G.induce (D.bag i.val))
            (fun S => ⟨r, i.property.1⟩ ∉ S) : ℚ) = triangular (blockMass i : ℚ) ∧
          (rootedCount (G.induce (D.bag i.val)) ⟨r, i.property.1⟩ : ℚ) =
            1 + triangular (blockMass i : ℚ)) ∧
      (score = bundleScore R parts →
        ∀ i : I, Nat.card (D.bag i.val) = 2 ∨
          Nonempty (cycleGraph (Nat.card (D.bag i.val)) ≃g G.induce (D.bag i.val))) := by
  classical
  dsimp only
  let I := {i // D.IsLeafAt r i}
  let b (i : I) := Nat.card (D.bag i.val) - 1
  let P := flowerParts D r
  let t (i : I) := triangular (b i : ℚ)
  let root : D.flower r := ⟨r, Set.mem_insert _ _⟩
  let a (i : I) : ℚ := connectedSetsCard (G.induce (D.bag i.val))
    (fun S => ⟨r, i.property.1⟩ ∉ S)
  let h (i : I) : ℚ := rootedCount (G.induce (D.bag i.val)) ⟨r, i.property.1⟩
  have c := D.flower_counts hr
  dsimp only at c
  have ht (i : I) := flower_block_count_bounds (D.block i.val) ⟨r, i.property.1⟩
  have htA (i : I) : t i ≤ a i := (ht i).1
  have htH (i : I) : 1 + t i ≤ h i := (ht i).2
  have hpos (i : I) : 0 < 1 + t i := by
    have hh := mass_le_triangular (b i)
    have hn := Nat.cast_nonneg (α := ℚ) (b i)
    change 0 < 1 + triangular (b i : ℚ)
    linarith only [hh, hn]
  have hsum : ∑ i, t i ≤ ∑ i, a i := Finset.sum_le_sum (fun i _ => htA i)
  have hprod : ∏ i, (1 + t i) ≤ ∏ i, h i :=
    Finset.prod_le_prod₀ (fun i _ => (hpos i).le) (fun i _ => htH i)
  have hscore : bundleScore R P = (∑ i, t i) + R * ∏ i, (1 + t i) := by
    simp only [P, flowerParts, bundleScore, List.map_map, Finset.sum_map_toList,
      Finset.prod_map_toList]
    rfl
  let score := flowerScore D r R
  have hscore_eq : score = (∑ i, a i) + R * ∏ i, h i := by
    change (connectedSetsCard (G.induce (D.flower r)) (fun S => root ∉ S) : ℚ) +
      R * (rootedCount (G.induce (D.flower r)) root : ℚ) = _
    rw [c.2.1, c.2.2]
    push_cast
    rfl
  have hbound : bundleScore R P ≤ score := by
    rw [hscore, hscore_eq]
    exact add_le_add hsum (mul_le_mul_of_nonneg_left hprod hR.le)
  have heq : score = bundleScore R P ↔ ∀ i, a i = t i ∧ h i = 1 + t i := by
    rw [hscore, hscore_eq]
    constructor
    · intro he
      have hsum_eq : ∑ i, a i = ∑ i, t i := by
        linarith only [hsum, he, mul_le_mul_of_nonneg_left hprod hR.le]
      have hp_eq : ∏ i, h i = ∏ i, (1 + t i) := by
        apply le_antisymm _ hprod
        by_contra hn
        have hp := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hR
        linarith only [hp, he, hsum_eq]
      intro i
      constructor
      · apply le_antisymm _ (htA i)
        by_contra hn
        have hs := Finset.sum_lt_sum (fun j _ => htA j) ⟨i, Finset.mem_univ _, lt_of_not_ge hn⟩
        exact hs.ne hsum_eq.symm
      · apply le_antisymm _ (htH i)
        by_contra hn
        have hp := Finset.prod_lt_prod₀ (fun j _ => hpos j) (fun j _ => htH j)
          ⟨i, Finset.mem_univ _, lt_of_not_ge hn⟩
        exact hp.ne hp_eq.symm
    · intro hcounts
      have ha : a = t := funext fun i => (hcounts i).1
      have hh : h = fun i => 1 + t i := funext fun i => (hcounts i).2
      rw [ha, hh]
  refine ⟨hbound, heq, ?_⟩
  intro he i
  have htight := heq.mp he i
  by_cases hi : Nat.card (D.bag i.val) = 2
  · exact Or.inl hi
  · have hs := (D.block i.val).card
    have hsize : 3 ≤ Nat.card (D.bag i.val) := by omega
    exact Or.inr (flower_block_eq_cycle (D.block i.val) ⟨r, i.property.1⟩
      hsize htight.1 htight.2)

/-- Lemma 17 for the induced flower, with exact equality in the block counts
and partition. The block-count equality is expressed numerically. -/
theorem induced_flower_score {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r : V} (hr : InTwoBags D.bag r)
    [Fintype {i // D.IsLeafAt r i}] (hleaf : ∃ i, D.IsLeafAt r i) {R : ℚ} (hR : 3 ≤ R) :
    let I := {i // D.IsLeafAt r i}
    let blockMass (i : I) := Nat.card (D.bag i.val) - 1
    let parts := (Finset.univ : Finset I).toList.map blockMass
    let m := Nat.card (D.flower r) - 1
    let root : D.flower r := ⟨r, Set.mem_insert _ _⟩
    let score := (connectedSetsCard (G.induce (D.flower r)) (fun S => root ∉ S) : ℚ) +
      R * (rootedCount (G.induce (D.flower r)) root : ℚ)
    armAvoiding 0 m + R * armRooted 0 m ≤ score ∧
      (score = armAvoiding 0 m + R * armRooted 0 m ↔
        (parts = gadgetParts m ∨ (R = 3 ∧ m = 3 ∧ parts = [1, 1, 1])) ∧
          ∀ i : I,
            (connectedSetsCard (G.induce (D.bag i.val))
              (fun S => ⟨r, i.property.1⟩ ∉ S) : ℚ) = triangular (blockMass i : ℚ) ∧
            (rootedCount (G.induce (D.bag i.val)) ⟨r, i.property.1⟩ : ℚ) =
              1 + triangular (blockMass i : ℚ)) ∧
      (score = armAvoiding 0 m + R * armRooted 0 m →
        ∀ i : I, Nat.card (D.bag i.val) = 2 ∨
          Nonempty (cycleGraph (Nat.card (D.bag i.val)) ≃g G.induce (D.bag i.val))) := by
  dsimp only
  let P := flowerParts D r
  let m := Nat.card (D.flower r) - 1
  let target := armAvoiding 0 m + R * armRooted 0 m
  let score := flowerScore D r R
  have ⟨hm, hparts⟩ := flowerParts_spec D hr
  have hmpos : 1 ≤ P.sum := by
    obtain ⟨i, hi⟩ := hleaf
    simp only [P, flowerParts, Finset.sum_map_toList]
    exact (show 1 ≤ Nat.card (D.bag i) - 1 by have := (D.block i).card; omega).trans
      (Finset.single_le_sum (f := fun j : {i // D.IsLeafAt r i} => Nat.card (D.bag j.val) - 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨i, hi⟩))
  have hnorm := bundle_normalization hR P hparts hmpos
  change P.sum = m at hm
  rw [hm, gadget_bundle_score] at hnorm
  have hbundle := induced_flower_bundle D hr (show 0 < R by linarith)
  dsimp only at hbundle
  have tight (he : score = target) : score = bundleScore R P :=
    le_antisymm (he.le.trans hnorm.1) hbundle.1
  refine ⟨hnorm.1.trans hbundle.1, ?_, fun he => hbundle.2.2 (tight he)⟩
  constructor
  · intro he
    exact ⟨hnorm.2.mp ((tight he).symm.trans he), hbundle.2.1.mp (tight he)⟩
  · rintro ⟨hP, hcounts⟩
    exact (hbundle.2.1.mpr hcounts).trans (hnorm.2.mpr hP)

theorem flower_mem_not_cut {V : Type*} {G : SimpleGraph V}
    (D : BlockIncidence G) {r v : V} (hr : InTwoBags D.bag r)
    (hv : v ∈ D.flower r) (hne : v ≠ r) : ¬ InTwoBags D.bag v := by
  obtain ⟨i, hi, hvi⟩ := (Set.mem_insert_iff.mp hv).resolve_left hne
  exact fun hc => hi.2 ⟨r, v, hne.symm, hi.1, hvi, hr, hc⟩

abbrev coreGraph {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G) :=
  (incidenceGraph D.bag).induce D.coreNodes

def coreCut {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G)
    (v : V) (hv : InTwoBags D.bag v) : D.coreNodes := ⟨.inl v, hv⟩

theorem coreLeaf_cut {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G)
    (x : D.coreNodes) (hx : OneJoinedPathTrees.degree (coreGraph D) x = 1) :
    ∃ v, x.val = Sum.inl v ∧ InTwoBags D.bag v ∧ ∃ i, D.IsLeafAt v i := by
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hx
  have hunique {z : D.coreNodes} (hz : (coreGraph D).Adj x z) : z = y :=
    Set.mem_singleton_iff.mp (hy ▸ (show z ∈ (coreGraph D).neighborSet x from hz))
  rcases x with ⟨v | i, h⟩
  · refine ⟨v, rfl, h, ?_⟩
    obtain ⟨j, k, hjk, hvj, hvk⟩ := h
    by_cases hj : D.IsInnerBlock j
    · refine ⟨k, hvk, fun hk => hjk ?_⟩
      exact Sum.inr.inj (congrArg Subtype.val
        ((hunique (z := ⟨.inr j, hj⟩) hvj).trans (hunique (z := ⟨.inr k, hk⟩) hvk).symm))
    · exact ⟨j, hvj, hj⟩
  · obtain ⟨v, w, hvw, hvi, hwi, hv, hw⟩ := h
    exact False.elim (hvw (Sum.inl.inj (congrArg Subtype.val
      ((hunique (z := coreCut D v hv) hvi).trans (hunique (z := coreCut D w hw) hwi).symm))))

theorem core_flowers {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r : V} (hr : InTwoBags D.bag r) (hc : 2 ≤ cutCount G) :
    (∀ v, InTwoBags D.bag v → ∃ i, v ∈ D.bag i ∧ D.IsInnerBlock i) ∧
      ∃ z, z ≠ r ∧ InTwoBags D.bag z ∧ ∃ i, D.IsLeafAt z i := by
  classical
  let C := {v : V // Score.IsCut G v}
  let rC : C := ⟨r, (D.cut_iff r).mpr hr⟩
  let : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (show 1 < Nat.card C from hc)
  obtain ⟨s, hs⟩ := exists_ne rC
  let : Finite D.Index := D.finiteIndex
  let T := (incidenceGraph D.bag).induce D.coreNodes
  let := Fintype.ofFinite D.coreNodes
  let : DecidableRel T.Adj := Classical.decRel _
  let : Finite T.edgeSet := Subtype.finite
  let vNode (v : V) (hv : InTwoBags D.bag v) : D.coreNodes := ⟨Sum.inl v, hv⟩
  let iNode (i : D.Index) (hi : D.IsInnerBlock i) : D.coreNodes := ⟨Sum.inr i, hi⟩
  have htree : T.IsTree := D.core_isTree hr
  let : Nontrivial D.coreNodes :=
    ⟨⟨vNode r hr, vNode s.val ((D.cut_iff _).mp s.property),
      fun e => hs (Subtype.ext (Sum.inl.inj (congrArg Subtype.val e)).symm)⟩⟩
  refine ⟨fun v hv => ?_, ?_⟩
  · obtain ⟨⟨w | i, hi⟩, ha⟩ := htree.connected.preconnected.exists_adj_of_nontrivial (vNode v hv)
    · exact ha.elim
    · exact ⟨i, ha, hi⟩
  · obtain ⟨x, y, hxy, hx, hy⟩ := htree.exists_ne_and_degree_eq_one
    obtain ⟨v, hv, hvc, hvf⟩ := coreLeaf_cut D x
      (by simpa only [OneJoinedPathTrees.degree, SimpleGraph.ncard_neighborSet] using hx)
    obtain ⟨w, hw, hwc, hwf⟩ := coreLeaf_cut D y
      (by simpa only [OneJoinedPathTrees.degree, SimpleGraph.ncard_neighborSet] using hy)
    by_cases hvr : v = r
    · exact ⟨w, fun hwr => hxy (Subtype.ext (hv.trans
        ((congrArg Sum.inl (hvr.trans hwr.symm)).trans hw.symm))), hwc, hwf⟩
    · exact ⟨v, hvr, hvc, hvf⟩

/-- The actual retained graph contains every cut vertex and a noncut vertex in
a flower at a different core leaf. Its rooted count is at least its order. -/
private theorem retained_rooted_ge_cutCount_add_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {r : V}
    (hr : InTwoBags D.bag r) (hc : 2 ≤ cutCount G) :
    cutCount G + 1 ≤ rootedCount (G.induce (D.flowerOutside r)) ⟨r, Set.mem_insert _ _⟩ := by
  classical
  let C := {v : V // Score.IsCut G v}
  obtain ⟨hinner, z, hzr, hz, hzf⟩ := core_flowers D hr hc
  let zSep := D.flowerSeparation hG hz (hinner z hz) hzf
  let : Nontrivial (D.flower z) := zSep.flower_nontrivial
  obtain ⟨a, ha⟩ := exists_ne (⟨z, Set.mem_insert _ _⟩ : D.flower z)
  have haz : a.val ≠ z := fun e => ha (Subtype.ext e)
  have hanc := flower_mem_not_cut D hz a.property haz
  have har : a.val ≠ r := fun e => hanc (e.symm ▸ hr)
  have houtside : a.val ∈ D.flowerOutside r := by
    apply Set.mem_insert_of_mem
    intro haf
    obtain ⟨i, hi, hai⟩ := (Set.mem_insert_iff.mp haf).resolve_left har
    obtain ⟨j, hj, haj⟩ := (Set.mem_insert_iff.mp a.property).resolve_left haz
    have hij : i = j := by
      by_contra h
      exact hanc ⟨i, j, h, hai, haj⟩
    exact hi.2 ⟨r, z, hzr.symm, hi.1, hij ▸ hj.1, hr, hz⟩
  let A := D.flowerOutside r
  let f : Option C → A
    | none => ⟨a.val, houtside⟩
    | some v => ⟨v.val, by
        by_cases e : v.val = r
        · exact e.symm ▸ Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (fun hv =>
            flower_mem_not_cut D hr hv e ((D.cut_iff _).mp v.property))⟩
  have hf : Function.Injective f := by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact (hanc ((congrArg Subtype.val he).symm ▸ (D.cut_iff _).mp y.property)).elim
    | some x =>
      cases y with
      | none => exact (hanc ((congrArg Subtype.val he) ▸ (D.cut_iff _).mp x.property)).elim
      | some y => exact congrArg some (Subtype.ext (congrArg (fun a : A => a.val) he))
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Finite.card_option] at hcard
  have hA : (G.induce A).Connected := by
    by_cases hleaf : ∃ i, D.IsLeafAt r i
    · exact (D.flowerSeparation hG hr (hinner r hr) hleaf).outside_connected
    · have he : A = Set.univ := by
        ext v
        refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
        by_cases hvr : v = r
        · exact hvr.symm ▸ Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (fun hv => by
            obtain ⟨i, hi, _⟩ := (Set.mem_insert_iff.mp hv).resolve_left hvr
            exact hleaf ⟨i, hi⟩)
      rw [he]
      exact G.induceUnivIso.connected_iff.mpr hG
  exact hcard.trans (rootedCount_ge_card hA _)

theorem gadget_eq_star_of_small {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 2) :
    gadget m = starGraph (gadgetRoot m) := by
  have h : m = 1 ∨ m = 2 := by omega
  rcases h with rfl | rfl
  · change edge = starGraph (none : Option PUnit.{1})
    ext x y
    rcases x with _ | ⟨⟩ <;> rcases y with _ | ⟨⟩ <;>
      simp [edge, Score.addLeaf]
  · change forkGlue.graph edge edge = starGraph (none : Option Bool)
    have mappedAdj (b : Bool) (f : Option PUnit.{1} ↪ Option Bool)
        (hn : f none = none) (hs : f (some PUnit.unit) = some b) (x y : Option Bool) :
        (edge.map f).Adj x y ↔
          (x = none ∧ y = some b) ∨ (x = some b ∧ y = none) := by
      rw [SimpleGraph.map_adj]
      constructor
      · rintro ⟨(_ | ⟨⟩), (_ | ⟨⟩), h, hx, hy⟩
        · exact h.elim
        · exact Or.inl ⟨hx.symm.trans hn, hy.symm.trans hs⟩
        · exact Or.inr ⟨hx.symm.trans hs, hy.symm.trans hn⟩
        · exact h.elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨none, some PUnit.unit, rfl, hn, hs⟩
        · exact ⟨some PUnit.unit, none, rfl, hs, hn⟩
    ext x y
    change (edge.map forkGlue.left).Adj x y ∨ (edge.map forkGlue.right).Adj x y ↔ _
    rw [mappedAdj false _ rfl rfl, mappedAdj true _ rfl rfl]
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> simp

theorem cycle_iso_gadget_at_root {F : Type*} {H : SimpleGraph F} (root : F)
    {m : ℕ} (hm : 3 ≤ m) (hcycle : Nonempty (cycleGraph (m + 1) ≃g H)) :
    ∃ e : H ≃g gadget m, e root = gadgetRoot m := by
  obtain _ | _ | _ | m := m
  all_goals try omega
  obtain ⟨e⟩ := hcycle
  let a := e.symm root
  let rot : cycleGraph (m + 4) ≃g cycleGraph (m + 4) :=
    { toEquiv := Equiv.addRight a
      map_rel_iff' := by
        intro x y
        change (cycleGraph (m + 4)).Adj (x + a) (y + a) ↔ _
        simp [cycleGraph_adj, add_sub_add_right_eq_sub] }
  have he : (rot.trans e) 0 = root := by
    change e (0 + a) = root
    rw [zero_add]
    exact RelIso.apply_symm_apply e root
  exact ⟨(rot.trans e).symm, (rot.trans e).symm_apply_eq.mpr he.symm⟩

/-- Outside the coefficient-three tie at mass three, equality identifies
the induced flower with the standard rooted gadget. -/
theorem flower_iso_gadget_of_equality {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r : V} (hr : InTwoBags D.bag r)
    (hF : (G.induce (D.flower r)).Connected) (hleaf : ∃ i, D.IsLeafAt r i)
    {R : ℚ} (hR : 3 ≤ R) (hnoTie : ¬ (R = 3 ∧ Nat.card (D.flower r) - 1 = 3))
    (heq :
      let m := Nat.card (D.flower r) - 1
      let root : D.flower r := ⟨r, Set.mem_insert _ _⟩
      (connectedSetsCard (G.induce (D.flower r)) (fun S => root ∉ S) : ℚ) +
        R * (rootedCount (G.induce (D.flower r)) root : ℚ) =
        armAvoiding 0 m + R * armRooted 0 m) :
    let m := Nat.card (D.flower r) - 1
    ∃ e : G.induce (D.flower r) ≃g gadget m, e ⟨r, Set.mem_insert _ _⟩ = gadgetRoot m := by
  classical
  let : Finite D.Index := D.finiteIndex
  let I := {i // D.IsLeafAt r i}
  let := Fintype.ofFinite I
  let P := (Finset.univ : Finset I).toList.map fun i => Nat.card (D.bag i.val) - 1
  let F := D.flower r
  let H := G.induce F
  let root : F := ⟨r, Set.mem_insert _ _⟩
  let m := Nat.card F - 1
  change ∃ e : H ≃g gadget m, e root = gadgetRoot m
  obtain ⟨j, hj⟩ := hleaf
  let i : I := ⟨j, hj⟩
  have hsub (i : I) : D.bag i.val ⊆ F :=
    fun _ hv => Set.mem_insert_of_mem _ ⟨i.val, i.property, hv⟩
  have hnt : Nontrivial F := by
    let : Nontrivial (D.bag i.val) :=
      Finite.one_lt_card_iff_nontrivial.mp (D.block i.val).card
    exact (Set.inclusion_injective (hsub i)).nontrivial
  have hcard : Nat.card F = m + 1 := by
    have h := Finite.one_lt_card (α := F)
    dsimp only [m]
    omega
  have hm : 1 ≤ m := by
    have h := Finite.one_lt_card (α := F)
    omega
  have hscore := induced_flower_score D hr ⟨j, hj⟩ hR
  have hP : P = gadgetParts m :=
    ((hscore.2.1.mp heq).1).resolve_right (fun h => hnoTie ⟨h.1, h.2.1⟩)
  by_cases hm' : m ≤ 2
  · have hcards (k : I) : Nat.card (D.bag k.val) = 2 := by
      have hmem : Nat.card (D.bag k.val) - 1 ∈ P :=
        List.mem_map.mpr ⟨k, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
      rw [hP] at hmem
      have hcases : m = 1 ∨ m = 2 := by omega
      have hmass : Nat.card (D.bag k.val) - 1 = 1 := by
        rcases hcases with h | h <;> simpa [gadgetParts, h] using hmem
      have hsize := (D.block k.val).card
      omega
    have noLeafEdge {x y : F} (hx : x ≠ root) (hy : y ≠ root) : ¬ H.Adj x y := by
      intro hxy
      have hxr : x.val ≠ r := fun e => hx (Subtype.ext e)
      have hyr : y.val ≠ r := fun e => hy (Subtype.ext e)
      obtain ⟨k, hk, hxk⟩ := (Set.mem_insert_iff.mp x.property).resolve_left hxr
      obtain ⟨l, hxl, hyl⟩ := D.cover_edge (show G.Adj x.val y.val from hxy)
      have hlk : l = k := by
        by_contra h
        exact flower_mem_not_cut D hr x.property hxr ⟨l, k, h, hxl, hxk⟩
      obtain ⟨_, _, only⟩ :=
        (Nat.card_eq_two_iff' (⟨r, hk.1⟩ : D.bag k)).mp (hcards ⟨k, hk⟩)
      have ex := only ⟨x.val, hxk⟩ (fun e => hxr (congrArg Subtype.val e))
      have ey := only ⟨y.val, hlk ▸ hyl⟩ (fun e => hyr (congrArg Subtype.val e))
      exact hxy.ne (Subtype.ext (congrArg (fun v : D.bag k => v.val) (ex.trans ey.symm)))
    have adjRoot (x : F) (hx : x ≠ root) : H.Adj x root := by
      obtain ⟨y, hxy⟩ := hF.preconnected.exists_adj_of_nontrivial x
      by_cases hy : y = root
      · exact hy ▸ hxy
      · exact (noLeafEdge hx hy hxy).elim
    have hstar : H = starGraph root := by
      ext x y
      rw [starGraph_adj]
      refine ⟨fun h => ⟨h.ne, ?_⟩, ?_⟩
      · by_contra hn
        exact noLeafEdge (fun hx => hn (Or.inl hx)) (fun hy => hn (Or.inr hy)) h
      · rintro ⟨hne, hx | hy⟩
        · exact hx.symm ▸ (adjRoot y (hx ▸ hne.symm)).symm
        · exact hy.symm ▸ adjRoot x (hy ▸ hne)
    have hsize : Nat.card (GadgetVertex m) = m + 1 := by
      simpa only [Nat.add_zero] using gadgetPath_card m 0
    obtain ⟨e⟩ := Finite.card_eq.mp (hcard.trans hsize.symm)
    let f := e.trans (Equiv.swap (e root) (gadgetRoot m))
    have hf : f root = gadgetRoot m := by simp [f]
    refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }, hf⟩
    intro x y
    change (gadget m).Adj (f x) (f y) ↔ H.Adj x y
    rw [gadget_eq_star_of_small hm hm', hstar, ← hf]
    simp only [starGraph_adj, f.injective.eq_iff, ne_eq]
  · have hP' : P = [m] := by simpa [gadgetParts, show m ≠ 2 by omega] using hP
    have hlen : Fintype.card I = 1 := by
      simpa [P] using congrArg List.length hP'
    let : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hlen.le
    have hset : F = D.bag i.val := by
      ext v
      refine ⟨fun hv => ?_, fun hv => hsub i hv⟩
      rcases Set.mem_insert_iff.mp hv with h | ⟨k, hk, hvk⟩
      · exact h.symm ▸ i.property.1
      · exact congrArg Subtype.val (Subsingleton.elim (⟨k, hk⟩ : I) i) ▸ hvk
    have hcycle : Nonempty (cycleGraph (Nat.card F) ≃g H) := by
      have ht := hscore.2.2 heq i
      have hne : Nat.card (D.bag i.val) ≠ 2 := by
        rw [← hset, hcard]
        omega
      change Nonempty (cycleGraph (Nat.card F) ≃g G.induce F)
      rw [hset]
      exact ht.resolve_left hne
    have hlarge : 3 ≤ m := by omega
    have hc : Nonempty (cycleGraph (m + 1) ≃g H) := by rw [← hcard]; exact hcycle
    exact cycle_iso_gadget_at_root root hlarge hc

/-- Substituting the normalized gadget preserves order and cut count and weakly
decreases the number of connected sets. Above coefficient three, a tie
forces a rooted isomorphism to the original flower. -/
private theorem replace_induced_flower {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {r : V} (hr : InTwoBags D.bag r)
    (hinner : ∃ i, r ∈ D.bag i ∧ D.IsInnerBlock i) (hleaf : ∃ i, D.IsLeafAt r i)
    (hR : 3 ≤ rootedCount (G.induce (D.flowerOutside r)) ⟨r, Set.mem_insert _ _⟩) :
    let sep := D.flowerSeparation hG hr hinner hleaf
    let m := Nat.card (D.flower r) - 1
    let Q := D.flowerOutside r ⊕ {v : GadgetVertex m // v ≠ gadgetRoot m}
    let H : SimpleGraph Q := (joinAt sep.onePoint.a (gadgetRoot m)).graph
      (G.induce (D.flowerOutside r)) (gadget m)
    H.Connected ∧ Nat.card Q = Nat.card V ∧ cutCount H = cutCount G ∧
      connectedSetCount H ≤ connectedSetCount G ∧
      (3 < rootedCount (G.induce (D.flowerOutside r)) ⟨r, Set.mem_insert _ _⟩ →
        connectedSetCount H = connectedSetCount G →
        ∃ e : G.induce (D.flower r) ≃g gadget m,
          e ⟨r, Set.mem_insert _ _⟩ = gadgetRoot m) := by
  classical
  dsimp only
  let sep := D.flowerSeparation hG hr hinner hleaf
  let A := D.flowerOutside r
  let F := D.flower r
  let W := G.induce A
  let K := G.induce F
  let m := Nat.card F - 1
  let Q := A ⊕ {v : GadgetVertex m // v ≠ gadgetRoot m}
  let seam := joinAt sep.onePoint.a (gadgetRoot m)
  let H : SimpleGraph Q := seam.graph W (gadget m)
  let : Finite D.Index := D.finiteIndex
  let := Fintype.ofFinite {i // D.IsLeafAt r i}
  let := Fintype.ofFinite A
  let := Fintype.ofFinite {v : GadgetVertex m // v ≠ gadgetRoot m}
  let : Finite Q := Finite.of_fintype _
  let : Nontrivial A := sep.outside_nontrivial
  let : Nontrivial F := sep.flower_nontrivial
  have hFcard : 2 ≤ Nat.card F := Finite.one_lt_card
  have hm : 1 ≤ m := by
    change 1 ≤ Nat.card F - 1
    omega
  have hFmass : m + 1 = Nat.card F := Nat.sub_add_cancel (by omega)
  let : Nontrivial (GadgetVertex m) := gadgetPath_nontrivial hm 0
  have hsize : Nat.card (GadgetVertex m) = m + 1 := by
    simpa only [Nat.add_zero] using gadgetPath_card m 0
  have hK : K.Connected := sep.flower_connected
  have hW : W.Connected := sep.outside_connected
  change H.Connected ∧ Nat.card Q = Nat.card V ∧ cutCount H = cutCount G ∧ _
  refine ⟨seam.connected W (gadget m) hW (gadget_connected m), ?_, ?_, ?_⟩
  · have hOld := onePoint_card sep.onePoint
    have hNew := onePoint_card seam
    change Nat.card V + 1 = Nat.card A + Nat.card F at hOld
    change Nat.card Q + 1 = Nat.card A + Nat.card (GadgetVertex m) at hNew
    rw [hsize, hFmass] at hNew
    omega
  · have hOld : cutCount G = Nat.card (CutAway W sep.onePoint.a) +
        Nat.card (CutAway K sep.onePoint.b) + 1 := by
      refine (congrArg cutCount sep.graph_eq).trans ?_
      rw [cutCount_eq_away_add_one _ _
        (sep.onePoint.not_connected_delete_root _ _), onePoint_cutAway sep.onePoint hW hK]
    have hnew : cutCount H = Nat.card (CutAway W sep.onePoint.a) +
        Nat.card (CutAway (gadget m) (gadgetRoot m)) + 1 := by
      change cutCount (seam.graph W (gadget m)) = _
      rw [cutCount_eq_away_add_one _ _ (seam.not_connected_delete_root _ _),
        onePoint_cutAway seam hW (gadget_connected m)]
      rfl
    have hOldZero : Nat.card (CutAway K sep.onePoint.b) = 0 := by
      apply Nat.card_eq_zero.mpr
      exact Or.inl ⟨fun v => v.property.1 (sep.delete_flower_other v.val v.property.2)⟩
    have hNewZero : Nat.card (CutAway (gadget m) (gadgetRoot m)) = 0 :=
      gadgetPath_cutAway hm 0
    rw [hOld, hnew, hOldZero, hNewZero]
  · have hrootA : (⟨r, Set.mem_insert _ _⟩ : A) = sep.onePoint.a := by
      apply Subtype.ext
      exact sep.root.symm
    have hrootF : (⟨r, Set.mem_insert _ _⟩ : F) = sep.onePoint.b :=
      Subtype.ext sep.flowerRoot.symm
    rw [hrootA] at hR
    have hR' : (3 : ℚ) ≤ rootedCount W sep.onePoint.a := by exact_mod_cast hR
    have h := (induced_flower_score D hr hleaf hR').1
    change armAvoiding 0 m + (rootedCount W sep.onePoint.a : ℚ) * armRooted 0 m ≤
      (connectedSetsCard K (fun S => (⟨r, Set.mem_insert _ _⟩ : F) ∉ S) : ℚ) +
        (rootedCount W sep.onePoint.a : ℚ) *
          (rootedCount K (⟨r, Set.mem_insert _ _⟩ : F) : ℚ) at h
    rw [hrootF] at h
    have hg := gadget_hasArmCounts m
    have hdiff : (connectedSetCount G : ℚ) - (connectedSetCount H : ℚ) =
        ((connectedSetsCard K (fun S => sep.onePoint.b ∉ S) : ℚ) +
          (rootedCount W sep.onePoint.a : ℚ) * (rootedCount K sep.onePoint.b : ℚ)) -
        (armAvoiding 0 m + (rootedCount W sep.onePoint.a : ℚ) * armRooted 0 m) := by
      have hnew : connectedSetCount H = _ := seam.connectedSetCount_graph W (gadget m)
      rw [congrArg connectedSetCount sep.graph_eq, sep.onePoint.connectedSetCount_graph, hnew]
      push_cast
      change _ - ((rootedCount W sep.onePoint.a : ℚ) *
          (rootedCount (gadget m) (gadgetRoot m) : ℚ) +
          (connectedSetsCard W (fun S => sep.onePoint.a ∉ S) : ℚ) +
          (connectedSetsCard (gadget m) (fun S => gadgetRoot m ∉ S) : ℚ)) = _
      rw [hg.rooted, hg.avoiding]
      ring
    constructor
    · apply (Nat.cast_le (α := ℚ)).mp
      change (connectedSetCount H : ℚ) ≤ (connectedSetCount G : ℚ)
      linarith only [h, hdiff]
    · intro hstrict heq
      rw [hrootA] at hstrict
      have hstrictQ : (3 : ℚ) < rootedCount W sep.onePoint.a := by exact_mod_cast hstrict
      apply flower_iso_gadget_of_equality D hr hK hleaf hstrictQ.le
        (fun h => hstrictQ.ne h.1.symm)
      dsimp only
      rw [hrootF]
      have heqQ := congrArg (fun n : ℕ => (n : ℚ)) heq
      change (connectedSetCount H : ℚ) = (connectedSetCount G : ℚ) at heqQ
      linarith only [heqQ, hdiff]

/-- Every flower of a minimizer with at least three cut vertices is the
normalized gadget of its mass, with the cut vertex identified as its root. -/
theorem minimizer_flower_iso {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H)
    {r : V} (hr : Score.IsCut G r) :
    let m := Nat.card (D.flower r) - 1
    ∃ e : G.induce (D.flower r) ≃g gadget m,
      e ⟨r, Set.mem_insert _ _⟩ = gadgetRoot m := by
  classical
  have hr' := (D.cut_iff r).mp hr
  by_cases hleaf : ∃ i, D.IsLeafAt r i
  · have hc' : 2 ≤ cutCount G := by omega
    have hinner := (core_flowers D hr' hc').1 r hr'
    have hbound := retained_rooted_ge_cutCount_add_one D hG hr' hc'
    have hstrict : 3 < rootedCount (G.induce (D.flowerOutside r))
        ⟨r, Set.mem_insert _ _⟩ := by omega
    have h := replace_induced_flower D hG hr' hinner hleaf hstrict.le
    exact h.2.2.2.2 hstrict (le_antisymm h.2.2.2.1 (hmin _ _ h.1 h.2.1 h.2.2.1))
  · let F := D.flower r
    let root : F := ⟨r, Set.mem_insert _ _⟩
    have hall (v : F) : v = root := by
      apply Subtype.ext
      rcases Set.mem_insert_iff.mp v.property with h | ⟨i, hi, _⟩
      · exact h
      · exact (hleaf ⟨i, hi⟩).elim
    let : Subsingleton F := ⟨fun a b => (hall a).trans (hall b).symm⟩
    let : Nonempty F := ⟨root⟩
    have hm : Nat.card F - 1 = 0 := by rw [Nat.card_unique]
    change ∃ e : G.induce F ≃g gadget (Nat.card F - 1), e root = gadgetRoot _
    rw [hm]
    let e : F ≃ PUnit.{1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => root
        left_inv := fun x => (hall x).symm
        right_inv := fun x => Subsingleton.elim _ x }
    exact ⟨{ toEquiv := e
             map_rel_iff' := fun {x y} => ⟨False.elim, fun h => h.ne (Subsingleton.elim x y)⟩ },
      rfl⟩

end Implementation

end D5.S3.Combinatorics.Graph.CutVertexChains
