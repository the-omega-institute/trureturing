/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFiveMatching
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFiveMatching
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compatible matchings in the two Kneser sheets of the Desargues graph. -/

import D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues
import D5.S3.Combinatorics.Graph.Kneser.Distance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

/-!
# Compatible matchings on the Desargues graph

Ordering events of disjoint pairs bound the size of an induced matching. For five edges,
the missing left pairs give a five-cycle or a triangle with two leaves at one vertex.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive

open Finset

open scoped BigOperators

abbrev Pair := D5.S3.Combinatorics.Graph.Kneser.Vertex 5 2
abbrev Edge := Pair × Pair

private instance : Fintype Pair :=
  Fintype.subtype ((univ : Finset (Fin 5)).powersetCard 2) (by simp)

abbrev petersen : SimpleGraph Pair :=
  D5.S3.Combinatorics.Graph.Kneser.graph (by decide : 0 < 2)

private instance : DecidableRel petersen.Adj := fun _ _ =>
  inferInstanceAs (Decidable (Disjoint _ _))

def compatible (e f : Edge) : Prop :=
  ¬ petersen.Adj e.1 f.2 ∧ ¬ petersen.Adj f.1 e.2

def sheetCommon (p q : Pair) : ℕ :=
  (univ.filter fun z => petersen.Adj p z ∧ petersen.Adj q z).card

/-- The sum of the common-neighbor counts on the two sheets. -/
def edgeCommon (e f : Edge) : ℕ := sheetCommon e.1 f.1 + sheetCommon e.2 f.2

private def allFrom (M : Finset Edge) (r : Edge → Edge → Prop) (e : Edge) : Prop :=
  ∀ f ∈ M, e ≠ f → r e f

private instance (M : Finset Edge) (r : Edge → Edge → Prop) [DecidableRel r] (e : Edge) :
    Decidable (allFrom M r e) :=
  @Finset.decidableDforallFinset _ M _ (fun _ _ => inferInstance)

private def pair (u v : Fin 5) (h : u ≠ v) : Pair :=
  ⟨{u, v}, by simp [h]⟩

private def before (e : Edge) (σ : Equiv.Perm (Fin 5)) : Prop :=
  ∀ x ∈ e.1.val, ∀ y ∈ e.2.val, σ x < σ y

private instance (e : Edge) (σ : Equiv.Perm (Fin 5)) : Decidable (before e σ) :=
  Finset.decidableDforallFinset

private def orders (e : Edge) : Finset (Equiv.Perm (Fin 5)) :=
  (permsOfFinset (univ : Finset (Fin 5))).filter (before e)

private theorem mem_orders {e : Edge} {σ : Equiv.Perm (Fin 5)} :
    σ ∈ orders e ↔ before e σ := by
  simp [orders, mem_perms_of_finset_iff]

set_option maxRecDepth 10000 in
private theorem canonical_orders_card :
    (orders (pair 0 1 (by decide), pair 2 3 (by decide))).card = 20 := by
  decide +kernel

private theorem orders_card {e : Edge} (he : petersen.Adj e.1 e.2) : (orders e).card = 20 := by
  have hd : Disjoint e.1.val e.2.val := he
  obtain ⟨a, b, hab, hleft⟩ := card_eq_two.mp e.1.property
  obtain ⟨c, d, hcd, hright⟩ := card_eq_two.mp e.2.property
  have hac : a ≠ c := fun h => ((Finset.disjoint_left.mp hd) (a := a) (by simp [hleft])) (by simp [hright, h])
  have had : a ≠ d := fun h => ((Finset.disjoint_left.mp hd) (a := a) (by simp [hleft])) (by simp [hright, h])
  have hbc : b ≠ c := fun h => ((Finset.disjoint_left.mp hd) (a := b) (by simp [hleft])) (by simp [hright, h])
  have hbd : b ≠ d := fun h => ((Finset.disjoint_left.mp hd) (a := b) (by simp [hleft])) (by simp [hright, h])
  let label : Fin 4 → Fin 5 := ![a, b, c, d]
  have hinj : Function.Injective label := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [label, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair label Fin.castSucc hinj (Fin.castSucc_injective _)
  have ha : π a = 0 := hπ 0
  have hb : π b = 1 := hπ 1
  have hc : π c = 2 := hπ 2
  have hd' : π d = 3 := hπ 3
  rw [← canonical_orders_card]
  apply card_equiv (Equiv.equivCongr π (Equiv.refl (Fin 5)))
  intro σ
  simp [mem_orders, before, hleft, hright, pair, Equiv.equivCongr,
    ← ha, ← hb, ← hc, ← hd']

/-- The ordering events of compatible edges are disjoint among the 120 point permutations. -/
theorem matching_card_le_six {M : Finset Edge}
    (hsub : ∀ e ∈ M, petersen.Adj e.1 e.2)
    (hcross : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → compatible e f) :
    M.card ≤ 6 := by
  have hdisjoint : (M : Set Edge).PairwiseDisjoint orders := by
    intro e he f hf hne
    have h := hcross e he f hf hne
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp h.1
    obtain ⟨y, hy, hy'⟩ := Finset.not_disjoint_iff.mp h.2
    exact disjoint_left.mpr fun σ hσ hσ' =>
      (lt_asymm ((mem_orders.mp hσ) x hx y hy')) ((mem_orders.mp hσ') y hy x hx')
  have hcount : (M.biUnion orders).card = M.card * 20 := by
    rw [card_biUnion hdisjoint, sum_const_nat (fun e he => orders_card (hsub e he))]
  have htotal := card_le_card (show M.biUnion orders ⊆ permsOfFinset (univ : Finset (Fin 5))
    from fun σ hσ => by
      obtain ⟨e, _, he⟩ := mem_biUnion.mp hσ
      exact (mem_filter.mp he).1)
  rw [hcount, card_perms_of_finset] at htotal
  change M.card * 20 ≤ 120 at htotal
  omega

private theorem pair_swap (u v : Fin 5) (h : u ≠ v) :
    pair u v h = pair v u h.symm :=
  Subtype.ext (pair_comm _ _)

private def missingLeft (M : Finset Edge) : Finset Pair :=
  univ \ M.image Prod.fst

/-- An oriented reading of membership in the set of missing left pairs. -/
private def missingAdj (J : Finset Pair) (u v : Fin 5) : Prop :=
  ∃ h : u ≠ v, pair u v h ∈ J

private instance (J : Finset Pair) (u v : Fin 5) : Decidable (missingAdj J u v) :=
  if h : u ≠ v then
    decidable_of_iff (pair u v h ∈ J) ⟨fun hm => ⟨h, hm⟩, fun ⟨_, hm⟩ => hm⟩
  else
    isFalse (fun ⟨hne, _⟩ => h hne)

private theorem missingAdj_symm {J : Finset Pair} {u v : Fin 5}
    (h : missingAdj J u v) : missingAdj J v u := by
  obtain ⟨hne, hm⟩ := h
  exact ⟨hne.symm, pair_swap u v hne ▸ hm⟩

private theorem missingLeft_card {M : Finset Edge} (hM : M.card = 5)
    (hedge : ∀ e ∈ M, petersen.Adj e.1 e.2) (hcross : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → compatible e f) :
    (missingLeft M).card = 5 := by
  have hinj : Set.InjOn Prod.fst (↑M : Set Edge) := by
    intro e he f hf hef
    by_contra hne
    have hd : petersen.Adj f.1 f.2 := hedge f hf
    exact (hcross e he f hf hne).1 (hef.symm ▸ hd)
  rw [missingLeft, card_sdiff_of_subset (subset_univ _), card_image_of_injOn hinj, hM]
  have hPair : (univ : Finset Pair).card = 10 := FokamSouopBitjokaDesargues.card_pair
  omega

/-- The omitted point on a matching edge gives two missing left pairs. -/
private theorem omitted_point {M : Finset Edge} (hedge : ∀ e ∈ M, petersen.Adj e.1 e.2)
    (hcross : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → compatible e f)
    {e : Edge} (he : e ∈ M) {u v : Fin 5} (hleft : e.1.val = {u, v}) :
    ∃ w ∉ e.2.val, missingAdj (missingLeft M) u w ∧ missingAdj (missingLeft M) v w := by
  have hd : Disjoint e.1.val e.2.val := hedge e he
  have hc : (e.1.val ∪ e.2.val).card = 4 := by
    rw [card_union_of_disjoint hd, e.1.property, e.2.property]
  have hc' : ((univ : Finset (Fin 5)) \ (e.1.val ∪ e.2.val)).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), hc]
    decide
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < ((univ : Finset (Fin 5)) \
    (e.1.val ∪ e.2.val)).card by omega)
  have hw' : w ∉ e.1.val ∧ w ∉ e.2.val :=
    not_or.mp (fun h => (mem_sdiff.mp hw).2 (mem_union.mpr h))
  have missing (x : Fin 5) (hx : x ∈ e.1.val) : missingAdj (missingLeft M) x w := by
    have hxw : x ≠ w := fun h => hw'.1 (h ▸ hx)
    refine ⟨hxw, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
    intro hf
    obtain ⟨f, hf, hpair⟩ := mem_image.mp hf
    have hne : e ≠ f := by
      rintro rfl
      apply hw'.1
      rw [hpair]
      exact mem_insert_of_mem (mem_singleton_self w)
    apply (hcross e he f hf hne).2
    change Disjoint f.1.val e.2.val
    rw [hpair]
    exact disjoint_left.mpr (by
      intro z hz hz'
      simp only [pair, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact disjoint_left.mp hd hx hz'
      · exact hw'.2 hz')
  exact ⟨w, hw'.2, missing u (by simp [hleft]), missing v (by simp [hleft])⟩

private theorem missingLeft_common {M : Finset Edge} (hedge : ∀ e ∈ M, petersen.Adj e.1 e.2)
    (hcross : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → compatible e f)
    {u v : Fin 5} (hne : u ≠ v) (h : ¬ missingAdj (missingLeft M) u v) :
    ∃ w, missingAdj (missingLeft M) u w ∧ missingAdj (missingLeft M) v w := by
  have hp : pair u v hne ∈ M.image Prod.fst := by
    by_contra hh
    exact h ⟨hne, mem_sdiff.mpr ⟨mem_univ _, hh⟩⟩
  obtain ⟨e, he, hleft⟩ := mem_image.mp hp
  obtain ⟨w, _, hu, hv⟩ := omitted_point hedge hcross he (congrArg Subtype.val hleft)
  exact ⟨w, hu, hv⟩

private def missingNeighbors (J : Finset Pair) (u : Fin 5) : Finset (Fin 5) :=
  univ.filter (missingAdj J u)

private theorem mem_missingNeighbors {J : Finset Pair} {u v : Fin 5} :
    v ∈ missingNeighbors J u ↔ missingAdj J u v := by
  simp [missingNeighbors]

private theorem missing_degree_sum (J : Finset Pair) :
    (∑ u : Fin 5, (missingNeighbors J u).card) = 2 * J.card := by
  let inc (u : Fin 5) (p : Pair) := u ∈ p.val
  have degree (u : Fin 5) :
      (missingNeighbors J u).card = (J.bipartiteAbove inc u).card := by
    apply card_bij (fun v hv => pair u v (mem_missingNeighbors.mp hv).choose)
    · intro v hv
      exact (mem_bipartiteAbove inc).mpr ⟨(mem_missingNeighbors.mp hv).choose_spec,
        by simp [inc, pair]⟩
    · intro v hv w hw he
      have hvu := (mem_missingNeighbors.mp hv).choose
      have he' : ({u, v} : Finset (Fin 5)) = {u, w} := congrArg Subtype.val he
      have hm : v ∈ ({u, w} : Finset (Fin 5)) := he' ▸ (by simp)
      simpa [hvu.symm] using hm
    · intro p hp
      obtain ⟨hpJ, hu⟩ := (mem_bipartiteAbove inc).mp hp
      obtain ⟨v, w, hne, hpair⟩ := card_eq_two.mp p.property
      have hu' : u = v ∨ u = w := by simpa [inc, hpair] using hu
      rcases hu' with h | h
      · subst u
        have he : pair v w hne = p := Subtype.ext hpair.symm
        exact ⟨w, mem_missingNeighbors.mpr ⟨hne, he ▸ hpJ⟩, he⟩
      · subst u
        have he : pair w v hne.symm = p := Subtype.ext (by rw [hpair]; exact pair_comm _ _)
        exact ⟨v, mem_missingNeighbors.mpr ⟨hne.symm, he ▸ hpJ⟩, he⟩
  have ends (p : Pair) : (univ.bipartiteBelow inc p).card = 2 := by
    have he : univ.bipartiteBelow inc p = p.val := by ext u; simp [inc]
    rw [he, p.property]
  simp_rw [degree]
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow inc, sum_congr rfl (fun p _ => ends p)]
  simp [Nat.mul_comm]

private theorem missing_positive {J : Finset Pair}
    (hcommon : ∀ {u v}, u ≠ v → ¬ missingAdj J u v →
      ∃ w, missingAdj J u w ∧ missingAdj J v w) (u : Fin 5) :
    0 < (missingNeighbors J u).card := by
  have other : ∀ u : Fin 5, ∃ v, u ≠ v := by decide
  obtain ⟨v, hne⟩ := other u
  apply card_pos.mpr
  by_cases huv : missingAdj J u v
  · exact ⟨v, mem_missingNeighbors.mpr huv⟩
  · obtain ⟨w, huw, _⟩ := hcommon hne huv
    exact ⟨w, mem_missingNeighbors.mpr huw⟩

private theorem missing_degree_two {J : Finset Pair} (hJ : J.card = 5)
    (hcommon : ∀ {u v}, u ≠ v → ¬ missingAdj J u v →
      ∃ w, missingAdj J u w ∧ missingAdj J v w)
    (hnoleaf : ∀ u, (missingNeighbors J u).card ≠ 1) (u : Fin 5) :
    (missingNeighbors J u).card = 2 := by
  have hmin (v : Fin 5) : 2 ≤ (missingNeighbors J v).card := by
    have := missing_positive hcommon v
    have := hnoleaf v
    omega
  apply le_antisymm _ (hmin u)
  by_contra! hlt
  have hsum := sum_lt_sum (s := (univ : Finset (Fin 5))) (fun v _ => hmin v)
    ⟨u, mem_univ _, hlt⟩
  rw [missing_degree_sum J, hJ] at hsum
  simp at hsum

private theorem missing_leaf_hub {J : Finset Pair}
    (hcommon : ∀ {u v}, u ≠ v → ¬ missingAdj J u v →
      ∃ w, missingAdj J u w ∧ missingAdj J v w)
    {u : Fin 5} (hleaf : (missingNeighbors J u).card = 1) :
    ∃ a, ∀ v, a ≠ v → missingAdj J a v := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hleaf
  have hua : missingAdj J u a := mem_missingNeighbors.mp (by simp [ha])
  refine ⟨a, fun v hav => ?_⟩
  by_cases huv : u = v
  · exact huv ▸ missingAdj_symm hua
  have hn : ¬ missingAdj J u v := by
    intro h
    have hv := mem_missingNeighbors.mpr h
    rw [ha, mem_singleton] at hv
    exact hav hv.symm
  obtain ⟨w, huw, hvw⟩ := hcommon huv hn
  have hw := mem_missingNeighbors.mpr huw
  rw [ha, mem_singleton] at hw
  exact missingAdj_symm (hw ▸ hvw)

private def relabelPair (σ : Equiv.Perm (Fin 5)) : Pair ≃ Pair :=
  (Equiv.finsetCongr σ).subtypeEquiv (fun _ => by simp [Equiv.finsetCongr_apply])

private theorem relabel_pair (σ : Equiv.Perm (Fin 5)) (u v : Fin 5) (h : u ≠ v) :
    relabelPair σ (pair u v h) = pair (σ u) (σ v) (σ.injective.ne h) := by
  apply Subtype.ext
  simp [relabelPair, Equiv.finsetCongr_apply, pair]

private theorem relabel_missingAdj (σ : Equiv.Perm (Fin 5)) {J : Finset Pair} {u v : Fin 5}
    (h : missingAdj J u v) : missingAdj (J.map (relabelPair σ).toEmbedding) (σ u) (σ v) := by
  obtain ⟨hne, hm⟩ := h
  exact ⟨σ.injective.ne hne, mem_map.mpr ⟨_, hm, relabel_pair σ u v hne⟩⟩

private def cyclePairs : Finset Pair :=
  {pair 0 1 (by decide), pair 1 2 (by decide), pair 2 3 (by decide),
    pair 3 4 (by decide), pair 0 4 (by decide)}

private def trianglePairs : Finset Pair :=
  {pair 0 1 (by decide), pair 0 2 (by decide), pair 0 3 (by decide),
    pair 0 4 (by decide), pair 1 2 (by decide)}

private theorem missing_triangle {J : Finset Pair} (hJ : J.card = 5) {a : Fin 5}
    (hhub : ∀ v, a ≠ v → missingAdj J a v) :
    ∃ σ : Equiv.Perm (Fin 5), J.map (relabelPair σ).toEmbedding = trianglePairs := by
  have hinc : (J.filter fun p => a ∈ p.val).card ≤ 4 := by
    have all : ∀ u : Fin 5, ((univ : Finset Pair).filter fun p => u ∈ p.val).card = 4 := by
      decide +kernel
    rw [← all a]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have hn : (J.filter fun p => a ∉ p.val).Nonempty := by
    apply card_pos.mp
    have := card_filter_add_card_filter_not (s := J) (fun p : Pair => a ∈ p.val)
    omega
  obtain ⟨p, hp⟩ := hn
  obtain ⟨hpJ, hpa⟩ := mem_filter.mp hp
  obtain ⟨b, c, hbc, hpair⟩ := card_eq_two.mp p.property
  have hab : a ≠ b := fun h => hpa (by simp [hpair, h])
  have hac : a ≠ c := fun h => hpa (by simp [hpair, h])
  let label : Fin 3 → Fin 5 := ![a, b, c]
  have hinj : Function.Injective label := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [label, hab.symm, hac.symm, hbc.symm]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair label
    (Fin.castLE (by decide : 3 ≤ 5)) hinj (Fin.castLE_injective _)
  have ha : σ a = 0 := hσ 0
  have hb : σ b = 1 := hσ 1
  have hc : σ c = 2 := hσ 2
  have hstar (v : Fin 5) (hv : 0 ≠ v) :
      missingAdj (J.map (relabelPair σ).toEmbedding) 0 v := by
    obtain ⟨w, rfl⟩ := σ.surjective v
    have haw : a ≠ w := fun h => hv (ha.symm.trans (congrArg σ h))
    simpa only [ha] using relabel_missingAdj σ (hhub w haw)
  have hbc' : missingAdj (J.map (relabelPair σ).toEmbedding) 1 2 := by
    have hp' : pair b c hbc = p := Subtype.ext hpair.symm
    simpa only [hb, hc] using relabel_missingAdj σ (show missingAdj J b c from ⟨hbc, hp' ▸ hpJ⟩)
  refine ⟨σ, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro p hp
    simp only [trianglePairs, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (hstar 1 (by decide)).choose_spec
    · exact (hstar 2 (by decide)).choose_spec
    · exact (hstar 3 (by decide)).choose_spec
    · exact (hstar 4 (by decide)).choose_spec
    · exact hbc'.choose_spec
  · rw [card_map, hJ]
    decide

private theorem missing_two_neighbors {J : Finset Pair} {a b c : Fin 5}
    (hdeg : (missingNeighbors J a).card = 2) (hbc : b ≠ c)
    (hab : missingAdj J a b) (hac : missingAdj J a c) :
    missingNeighbors J a = {b, c} := by
  apply (eq_of_subset_of_card_le ?_ ?_).symm
  · simp [insert_subset_iff, mem_missingNeighbors, hab, hac]
  · simp [hdeg, hbc]

private theorem missing_next {J : Finset Pair} {a b : Fin 5}
    (hdeg : (missingNeighbors J a).card = 2) (hab : missingAdj J a b) :
    ∃ c, c ≠ b ∧ missingAdj J a c := by
  have hc : ((missingNeighbors J a).erase b).card = 1 := by
    rw [card_erase_of_mem (mem_missingNeighbors.mpr hab), hdeg]
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < ((missingNeighbors J a).erase b).card by omega)
  exact ⟨c, (mem_erase.mp hc).1, mem_missingNeighbors.mp (mem_of_mem_erase hc)⟩

/-- By the common-neighbor property, a vertex reaches all points in at most two steps. -/
private theorem missing_cover {J : Finset Pair}
    (hcommon : ∀ {u v}, u ≠ v → ¬ missingAdj J u v →
      ∃ w, missingAdj J u w ∧ missingAdj J v w)
    {S : Finset (Fin 5)} {a : Fin 5} (ha : a ∈ S)
    (hnear : missingNeighbors J a ⊆ S)
    (hfar : ∀ z ∈ missingNeighbors J a, missingNeighbors J z ⊆ S) :
    S = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hax : a = x
  · exact hax ▸ ha
  by_cases hx : missingAdj J a x
  · exact hnear (mem_missingNeighbors.mpr hx)
  obtain ⟨z, haz, hxz⟩ := hcommon hax hx
  exact hfar z (mem_missingNeighbors.mpr haz) (mem_missingNeighbors.mpr (missingAdj_symm hxz))

private theorem missing_cycle {J : Finset Pair} (hJ : J.card = 5)
    (hcommon : ∀ {u v}, u ≠ v → ¬ missingAdj J u v →
      ∃ w, missingAdj J u w ∧ missingAdj J v w)
    (hdeg : ∀ u, (missingNeighbors J u).card = 2) :
    ∃ σ : Equiv.Perm (Fin 5), J.map (relabelPair σ).toEmbedding = cyclePairs := by
  let a : Fin 5 := 0
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (missingNeighbors J a).card by rw [hdeg]; decide)
  have hab := mem_missingNeighbors.mp hb
  obtain ⟨c, hca, hbc⟩ := missing_next (hdeg b) (missingAdj_symm hab)
  obtain ⟨d, hdb, hcd⟩ := missing_next (hdeg c) (missingAdj_symm hbc)
  have hbN := missing_two_neighbors (hdeg b) hca.symm (missingAdj_symm hab) hbc
  have hda : d ≠ a := by
    rintro rfl
    have haN := missing_two_neighbors (hdeg a) hbc.choose hab (missingAdj_symm hcd)
    have hcN := missing_two_neighbors (hdeg c) hab.choose.symm (missingAdj_symm hbc) hcd
    have h := missing_cover hcommon (S := {a, b, c}) (a := a) (by simp)
      (by simp [haN]) (by
        intro z hz
        simp only [haN, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp [hbN, insert_subset_iff]
        · simp [hcN, insert_subset_iff])
    have hcard := congrArg Finset.card h
    simp [hab.choose, hca.symm, hbc.choose] at hcard
  obtain ⟨e, hec, hde⟩ := missing_next (hdeg d) (missingAdj_symm hcd)
  have heb : e ≠ b := by
    rintro rfl
    have hm := mem_missingNeighbors.mpr (missingAdj_symm hde)
    simp only [hbN, mem_insert, mem_singleton] at hm
    exact hm.elim hda hcd.choose.symm
  have hea : e ≠ a := by
    rintro rfl
    have haN := missing_two_neighbors (hdeg a) hdb.symm hab (missingAdj_symm hde)
    have hdN := missing_two_neighbors (hdeg d) hca (missingAdj_symm hcd) hde
    have h := missing_cover hcommon (S := {a, b, c, d}) (a := a) (by simp)
      (by simp [haN, insert_subset_iff]) (by
        intro z hz
        simp only [haN, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp [hbN, insert_subset_iff]
        · simp [hdN, insert_subset_iff])
    have hcard := congrArg Finset.card h
    simp [hab.choose, hca.symm, hda.symm, hbc.choose, hdb.symm, hcd.choose] at hcard
  have hall : ({a, b, c, d, e} : Finset (Fin 5)) = univ := by
    apply eq_univ_of_card
    simp [hab.choose, hca.symm, hda.symm, hea.symm, hbc.choose, hdb.symm, heb.symm,
      hcd.choose, hec.symm, hde.choose]
  have hae : missingAdj J a e := by
    obtain ⟨f, hfb, haf⟩ := missing_next (hdeg a) hab
    have hf : f ∈ ({a, b, c, d, e} : Finset (Fin 5)) := hall ▸ mem_univ _
    simp only [mem_insert, mem_singleton] at hf
    have hcN := missing_two_neighbors (hdeg c) hdb.symm (missingAdj_symm hbc) hcd
    have hdN := missing_two_neighbors (hdeg d) hec.symm (missingAdj_symm hcd) hde
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (haf.choose rfl).elim
    · exact (hfb rfl).elim
    · have hm := mem_missingNeighbors.mpr (missingAdj_symm haf)
      rw [hcN] at hm
      exact (show a = b ∨ a = d by simpa using hm).elim
        (fun h => (hab.choose h).elim) (fun h => (hda h.symm).elim)
    · have hm := mem_missingNeighbors.mpr (missingAdj_symm haf)
      rw [hdN] at hm
      exact (show a = c ∨ a = e by simpa using hm).elim
        (fun h => (hca h.symm).elim) (fun h => (hea h.symm).elim)
    · exact haf
  let label : Fin 4 → Fin 5 := ![a, b, c, d]
  have hinj : Function.Injective label := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [label, hab.choose, hab.choose.symm, hca.symm, hda.symm,
        hbc.choose, hbc.choose.symm, hdb.symm, hcd.choose, hcd.choose.symm]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair label Fin.castSucc hinj (Fin.castSucc_injective _)
  have ha : σ a = 0 := hσ 0
  have hb : σ b = 1 := hσ 1
  have hc : σ c = 2 := hσ 2
  have hd : σ d = 3 := hσ 3
  have he : σ e = 4 := by
    have labels : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    rcases labels (σ e) with h | h | h | h | h
    · exact (hea (σ.injective (h.trans ha.symm))).elim
    · exact (heb (σ.injective (h.trans hb.symm))).elim
    · exact (hec (σ.injective (h.trans hc.symm))).elim
    · exact (hde.choose (σ.injective (hd.trans h.symm))).elim
    · exact h
  have hmap {u v i j : Fin 5} (hu : σ u = i) (hv : σ v = j) (h : missingAdj J u v) :
      missingAdj (J.map (relabelPair σ).toEmbedding) i j := by
    simpa only [hu, hv] using relabel_missingAdj σ h
  refine ⟨σ, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro p hp
    simp only [cyclePairs, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (hmap ha hb hab).choose_spec
    · exact (hmap hb hc hbc).choose_spec
    · exact (hmap hc hd hcd).choose_spec
    · exact (hmap hd he hde).choose_spec
    · exact (hmap ha he hae).choose_spec
  · rw [card_map, hJ]
    decide

private theorem missing_forms {J : Finset Pair} (hJ : J.card = 5)
    (hcommon : ∀ {u v}, u ≠ v → ¬ missingAdj J u v →
      ∃ w, missingAdj J u w ∧ missingAdj J v w) :
    (∃ σ : Equiv.Perm (Fin 5), J.map (relabelPair σ).toEmbedding = cyclePairs) ∨
      (∃ σ : Equiv.Perm (Fin 5), J.map (relabelPair σ).toEmbedding = trianglePairs) := by
  by_cases hleaf : ∃ u, (missingNeighbors J u).card = 1
  · obtain ⟨u, hu⟩ := hleaf
    obtain ⟨a, ha⟩ := missing_leaf_hub hcommon hu
    exact Or.inr (missing_triangle hJ ha)
  · exact Or.inl (missing_cycle hJ hcommon
      (missing_degree_two hJ hcommon (fun u hu => hleaf ⟨u, hu⟩)))

/-- An edge in the normal form has a present left pair and an omitted point
adjacent in the missing-pair graph to both its left endpoints. -/
private def formEdges (J : Finset Pair) : Finset Edge :=
  univ.filter fun e => petersen.Adj e.1 e.2 ∧ e.1 ∉ J ∧
    ∃ w : Fin 5, w ∉ e.2.val ∧ ∀ u ∈ e.1.val, missingAdj J u w

set_option maxRecDepth 10000 in
private theorem cycle_pair_check :
    ∀ e ∈ formEdges cyclePairs, allFrom (formEdges cyclePairs)
      (fun e f => edgeCommon e f = 1) e := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem triangle_pair_check :
    ∀ e ∈ formEdges trianglePairs, allFrom (formEdges trianglePairs)
      (fun e f => edgeCommon e f % 2 = 0 ∧
        (e.1 = pair 3 4 (by decide) → edgeCommon e f = 2)) e := by
  decide +kernel

private def relabelEdge (σ : Equiv.Perm (Fin 5)) : Edge ≃ Edge :=
  (relabelPair σ).prodCongr (relabelPair σ)

private theorem relabel_adj (σ : Equiv.Perm (Fin 5)) (p q : Pair) :
    petersen.Adj (relabelPair σ p) (relabelPair σ q) ↔ petersen.Adj p q := by
  change Disjoint (p.val.map σ.toEmbedding) (q.val.map σ.toEmbedding) ↔ Disjoint p.val q.val
  exact disjoint_map σ.toEmbedding

private theorem relabel_sheetCommon (σ : Equiv.Perm (Fin 5)) (p q : Pair) :
    sheetCommon (relabelPair σ p) (relabelPair σ q) = sheetCommon p q := by
  symm
  unfold sheetCommon
  apply card_equiv (relabelPair σ)
  intro z
  simp [relabel_adj]

private theorem relabel_edgeCommon (σ : Equiv.Perm (Fin 5)) (e f : Edge) :
    edgeCommon (relabelEdge σ e) (relabelEdge σ f) = edgeCommon e f := by
  simp [edgeCommon, relabelEdge, relabel_sheetCommon]

private theorem relabel_mem_formEdges {M : Finset Edge} (hedge : ∀ e ∈ M, petersen.Adj e.1 e.2)
    (hcross : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → compatible e f)
    {σ : Equiv.Perm (Fin 5)} {J : Finset Pair}
    (hσ : (missingLeft M).map (relabelPair σ).toEmbedding = J) {e : Edge} (he : e ∈ M) :
    relabelEdge σ e ∈ formEdges J := by
  rw [← hσ]
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
  · exact (relabel_adj σ _ _).mpr (hedge e he)
  · intro hm
    have hm' : e.1 ∈ missingLeft M := (mem_map' (relabelPair σ).toEmbedding).mp hm
    exact (mem_sdiff.mp hm').2 (mem_image_of_mem Prod.fst he)
  · obtain ⟨u, v, _, hleft⟩ := card_eq_two.mp e.1.property
    obtain ⟨w, hw, huw, hvw⟩ := omitted_point hedge hcross he hleft
    refine ⟨σ w, ?_, ?_⟩
    · change σ w ∉ e.2.val.map σ.toEmbedding
      exact fun h => hw ((mem_map' σ.toEmbedding).mp h)
    · intro x hx
      change x ∈ e.1.val.map σ.toEmbedding at hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      simp only [hleft, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact relabel_missingAdj σ huw
      · exact relabel_missingAdj σ hvw

/-- The missing left pairs classify the common-neighbor counts of a five-edge matching. -/
theorem matching_type_of_five {M : Finset Edge} (hM : M.card = 5)
    (hedge : ∀ e ∈ M, petersen.Adj e.1 e.2)
    (hcross : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → compatible e f) :
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f → edgeCommon e f = 1) ∨
      ((∀ e ∈ M, ∀ f ∈ M, e ≠ f → edgeCommon e f % 2 = 0) ∧
        ∃ e ∈ M, ∀ f ∈ M, e ≠ f → edgeCommon e f = 2) := by
  rcases missing_forms (missingLeft_card hM hedge hcross) (missingLeft_common hedge hcross) with
    ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · left
    intro e he f hf hne
    have h := cycle_pair_check _ (relabel_mem_formEdges hedge hcross hσ he)
      _ (relabel_mem_formEdges hedge hcross hσ hf) ((relabelEdge σ).injective.ne hne)
    simpa only [relabel_edgeCommon] using h
  · have hcounts {e f : Edge} (he : e ∈ M) (hf : f ∈ M) (hne : e ≠ f) :=
      triangle_pair_check _ (relabel_mem_formEdges hedge hcross hσ he)
        _ (relabel_mem_formEdges hedge hcross hσ hf) ((relabelEdge σ).injective.ne hne)
    right
    refine ⟨fun e he f hf hne => ?_, ?_⟩
    · simpa only [relabel_edgeCommon] using (hcounts he hf hne).1
    · let p := pair 3 4 (by decide)
      have hp : p ∉ trianglePairs := by decide
      have hpre : (relabelPair σ).symm p ∈ M.image Prod.fst := by
        by_contra hn
        apply hp
        rw [← hσ, mem_map_equiv]
        exact mem_sdiff.mpr ⟨mem_univ _, hn⟩
      obtain ⟨e, he, hleft⟩ := mem_image.mp hpre
      have hep : (relabelEdge σ e).1 = p := (relabelPair σ).eq_symm_apply.mp hleft
      refine ⟨e, he, fun f hf hne => ?_⟩
      simpa only [relabel_edgeCommon] using (hcounts he hf hne).2 hep

end D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive
