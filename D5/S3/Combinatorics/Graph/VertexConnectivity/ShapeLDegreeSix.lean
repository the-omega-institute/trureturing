/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeSix
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeSix
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.DegreeSum]
   utility: none
   digest: The minimum vertex connectivity at degree six in shape L equals four. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Vertex connectivity at degree six in shape (L)

This settles degree six in Section 6 of Bašić and Potočnik,
[arXiv:2612.18646v1](https://arxiv.org/html/2612.18646v1#S6.p2.1).
An atom at a cut of size three would either be a clique with two types of internal edges
or have nine vertices of induced degree five. The join of two triangles with an
independent set of size four attains the bound.
-/

set_option autoImplicit false
universe u

namespace D5.S3.Combinatorics.Graph.VertexConnectivity

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility (connectivity_le_cut vertexConnectivity)

open private degree_le_card_erase_add_boundary atom_cover equal_boundary_degrees
  ShapeL.cross_neighbor from D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL

private theorem atom_crossing_counts
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U A : Finset V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v, G.degree v = 6) (hL : ShapeL G U)
    (hκ : vertexConnectivity G = 3) (hA : IsAtom G A) (hsize : 4 ≤ A.card) :
    ∃ r t k : ℕ, 0 < r ∧ 2 ≤ k ∧ 6 = k * t ∧ A.card * r = 3 * t ∧
      A ⊆ U ∧ (∀ z ∈ boundary G A, z ∉ U) ∧
      (∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = t) ∧
      ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = r := by
  classical
  obtain ⟨hsub, hcover⟩ := atom_cover hL hconn hreg (by omega) (by omega) hA
  have hboundary {B : Finset V} (hB : IsAtom G B) (z : V) (hz : z ∈ boundary G B) :
      z ∉ U := by
    intro hzU
    obtain ⟨C, hC, hzC⟩ := hcover z hzU
    have hcard := (hA.2 C hC.1).trans (card_le_card (hC.subset_boundary_of_mem hB.1 hzC hz))
    rw [hB.1.2.2, hκ] at hcard
    omega
  obtain ⟨a, ha⟩ := hA.1.1
  obtain ⟨w, haw, hw⟩ := ShapeL.cross_neighbor hL a
  have hwU : w ∉ U := by simpa [hsub A hA ha] using hw
  have hwA : w ∈ boundary G A := mem_boundary.mpr ⟨fun h => hwU (hsub A hA h), a, ha, haw⟩
  let t := (A.bipartiteBelow G.Adj w).card
  have ht {B : Finset V} (hB : IsAtom G B) {z : V} (hz : z ∈ boundary G B) :
      (B.bipartiteBelow G.Adj z).card = t :=
    equal_boundary_degrees hL hsub hB hA hz hwA (hboundary hB z hz) hwU
  let N := G.neighborFinset w
  let blocks : Finset (Finset V) := univ.filter (fun B => IsAtom G B ∧ w ∈ boundary G B)
  have hblocks (B : Finset V) : B ∈ blocks ↔ IsAtom G B ∧ w ∈ boundary G B := by
    simp only [blocks, mem_filter, mem_univ, true_and]
  have hblock (v : V) (hv : v ∈ N) :
      ∃ B, B ∈ blocks ∧ v ∈ B := by
    have hvw := ((G.mem_neighborFinset w v).mp hv).symm
    have hvU : v ∈ U := by
      by_contra hn
      exact hL.no_adj_outside hn hwU hvw
    obtain ⟨B, hB, hvB⟩ := hcover v hvU
    have hwB := mem_boundary.mpr ⟨fun h => hwU (hsub B hB h), v, hvB, hvw⟩
    exact ⟨B, (hblocks B).mpr ⟨hB, hwB⟩, hvB⟩
  have hk : 2 ≤ blocks.card := by
    have hwO : w ∈ boundary G (opposite G A) := by rwa [hA.1.opposite_fragment.2]
    obtain ⟨_, b, hb, hbw⟩ := mem_boundary.mp hwO
    obtain ⟨B, hB, hbB⟩ := hblock b ((G.mem_neighborFinset w b).mpr hbw.symm)
    exact one_lt_card.mpr ⟨A, (hblocks A).mpr ⟨hA, hwA⟩, B, hB,
      fun e => mem_opposite.mp hb (mem_closure.mpr (Or.inl (e.symm ▸ hbB)))⟩
  have hdegree : 6 = blocks.card * t := by
    have hfiber (v : V) (hv : v ∈ N) :
        (blocks.bipartiteAbove (fun x B => x ∈ B) v).card = 1 := by
      obtain ⟨B, hB, hvB⟩ := hblock v hv
      suffices blocks.bipartiteAbove (fun x C => x ∈ C) v = {B} by simp [this]
      ext C
      simp only [mem_bipartiteAbove, mem_singleton]
      exact ⟨fun ⟨hC, hvC⟩ => ((hblocks C).mp hC).1.eq_of_inter_nonempty
        ((hblocks B).mp hB).1 ⟨v, mem_inter.mpr ⟨hvC, hvB⟩⟩,
        fun e => e.symm ▸ ⟨hB, hvB⟩⟩
    have he := card_mul_eq_card_mul (fun (v : V) (B : Finset V) => v ∈ B) hfiber
      (fun B hB => by
        have e : N.bipartiteBelow (fun (v : V) (C : Finset V) => v ∈ C) B =
            B.bipartiteBelow G.Adj w := by
          ext v
          simp only [N, mem_bipartiteBelow, mem_neighborFinset]
          exact ⟨fun ⟨h, hb⟩ => ⟨hb, h.symm⟩, fun ⟨hb, h⟩ => ⟨h.symm, hb⟩⟩
        rw [e]
        exact ht ((hblocks B).mp hB).1 ((hblocks B).mp hB).2)
    simpa only [N, mul_one, card_neighborFinset_eq_degree, hreg] using he
  let r := ((univ \ U).bipartiteAbove G.Adj a).card
  have hr : 0 < r := card_pos.mpr ⟨w, by simp [hwU, haw]⟩
  have hr_const (v : V) (hv : v ∈ A) : ((univ \ U).bipartiteAbove G.Adj v).card = r := by
    obtain ⟨f, hf⟩ := hL.vertex_trans (u := v) (v := a) (by simp [hsub A hA hv, hsub A hA ha])
    apply Finset.card_equiv f.toEquiv
    intro z
    change z ∈ _ ↔ f z ∈ _
    simp only [mem_bipartiteAbove, mem_sdiff, mem_univ, true_and, hL.preserves, ← hf, f.map_adj_iff]
  have hcount : A.card * r = 3 * t := by
    rw [← hκ, ← hA.1.2.2]
    refine card_mul_eq_card_mul G.Adj (fun v hv => ?_) (fun _ hz => ht hA hz)
    convert hr_const v hv using 2
    ext z
    simp only [mem_bipartiteAbove, mem_sdiff, mem_univ, true_and]
    exact ⟨fun ⟨hz, hvz⟩ => ⟨hboundary hA z hz, hvz⟩,
      fun ⟨hz, hvz⟩ => ⟨mem_boundary.mpr ⟨fun h => hz (hsub A hA h), v, hv, hvz⟩, hvz⟩⟩
  exact ⟨r, t, blocks.card, hr, hk, hdegree, hcount, hsub A hA, hboundary hA,
    fun _ hz => ht hA hz, hr_const⟩

private theorem neighborFinset_subset_erase_union_crossing
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U A : Finset V} [DecidableRel G.Adj]
    (hboundary : ∀ z ∈ boundary G A, z ∉ U) {v : V} (hv : v ∈ A) :
    G.neighborFinset v ⊆ A.erase v ∪ (univ \ U).bipartiteAbove G.Adj v := by
  intro z hz
  have hvz := (G.mem_neighborFinset v z).mp hz
  by_cases hzA : z ∈ A
  · exact mem_union_left _ (mem_erase.mpr ⟨G.ne_of_adj hvz.symm, hzA⟩)
  · have hzB := mem_boundary.mpr ⟨hzA, v, hv, hvz⟩
    exact mem_union_right _ (by simp [hboundary z hzB, hvz])

private theorem atom_clique_obstruction
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U A : Finset V} [DecidableRel G.Adj]
    (hL : ShapeL G U) (hA : IsAtom G A) (hκ : vertexConnectivity G = 3)
    (hreg : ∀ v, G.degree v = 6) (hcard : A.card = 6)
    (hsub : A ⊆ U) (hboundary : ∀ z ∈ boundary G A, z ∉ U)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = 2)
    (hr : ∀ v ∈ A, ((univ \ U).bipartiteAbove G.Adj v).card = 1) : False := by
  have hclique (x y : V) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) : G.Adj x y := by
    have he := eq_of_subset_of_card_le (neighborFinset_subset_erase_union_crossing hboundary hx)
      ((card_union_le _ _).trans (by
        rw [card_erase_of_mem hx, hcard, hr x hx, card_neighborFinset_eq_degree, hreg]))
    exact (G.mem_neighborFinset x y).mp
      (he ▸ mem_union_left _ (mem_erase.mpr ⟨hxy.symm, hy⟩))
  have unique_crossing (x z w : V) (hx : x ∈ A) (hz : z ∉ U) (hw : w ∉ U)
      (hxz : G.Adj x z) (hxw : G.Adj x w) : z = w :=
    card_le_one.mp (hr x hx).le z (by simp [hz, hxz]) w (by simp [hw, hxw])
  have htwo : 1 < (boundary G A).card := by rw [hA.1.2.2, hκ]; decide
  obtain ⟨w, hw, z, hz, hwz⟩ := one_lt_card.mp htwo
  obtain ⟨_, y, hy, hyz⟩ := mem_boundary.mp hz
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < (A.bipartiteBelow G.Adj w).card by
    rw [ht w hw]
    decide)
  obtain ⟨haA, haw⟩ := mem_filter.mp ha
  obtain ⟨hbA, hbw⟩ := mem_filter.mp hb
  have hay : a ≠ y := fun e =>
    hwz (unique_crossing y w z hy (hboundary w hw) (hboundary z hz) (e ▸ haw) hyz)
  obtain ⟨f, hf⟩ := hL.internal_trans (hsub haA) (hsub hbA) (hsub haA) (hsub hy)
    (hclique a b haA hbA hab) (hclique a y haA hy hay)
  have hfw : f w ∉ U := fun h => hboundary w hw ((hL.preserves f w).mp h)
  have hsame (x : V) (hxa : G.Adj a x) (hyx : G.Adj y x) (hx : x ∉ U) : False :=
    hwz ((unique_crossing a w x haA (hboundary w hw) hx haw hxa).trans
      (unique_crossing y x z hy hx (hboundary z hz) hyx hyz))
  have hfa : G.Adj (f a) (f w) := f.map_adj_iff.mpr haw
  have hfb : G.Adj (f b) (f w) := f.map_adj_iff.mpr hbw
  rcases hf with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hsame (f w) (ha ▸ hfa) (hb ▸ hfb) hfw
  · exact hsame (f w) (hb ▸ hfb) (ha ▸ hfa) hfw

/-- Every finite connected 6-regular graph of shape (L) has vertex connectivity at least four. -/
theorem four_le_vertexConnectivity_of_degree_six
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : ∀ v, G.degree v = 6) (hL : ShapeL G U) :
    4 ≤ vertexConnectivity G := by
  classical
  have hthree : 3 ≤ vertexConnectivity G :=
    minFac_add_one_le_vertexConnectivity (d := 6) (by decide) (by decide) hconn hreg hL
  by_contra hfail
  have hκ : vertexConnectivity G = 3 := by omega
  have hlt : vertexConnectivity G < 6 := by omega
  obtain ⟨A, hA⟩ := exists_atom_of_vertexConnectivity_lt_degree hreg hconn.nonempty hlt
  obtain ⟨a, ha⟩ := hA.1.1
  have hsize := degree_le_card_erase_add_boundary (G := G) ha
  rw [hreg, hA.1.2.2, hκ] at hsize
  have hfour : 4 ≤ A.card := by omega
  obtain ⟨r, t, k, hr, hk, hdegree, hcount, hsub, hboundary, ht, hr_const⟩ :=
    atom_crossing_counts hconn hreg hL hκ hA hfour
  have ht_le : t ≤ 3 := by
    have h := Nat.mul_le_mul_right t hk
    omega
  have hcross_le : A.card * r ≤ 9 := by omega
  have hdegree_size :
      6 ≤ A.card - 1 + r := by
    have h := (card_le_card (neighborFinset_subset_erase_union_crossing hboundary ha)).trans
      (card_union_le _ _)
    rwa [card_neighborFinset_eq_degree, hreg, card_erase_of_mem ha, hr_const a ha] at h
  have hsize_degree : 7 - r ≤ A.card := by omega
  have hr_bound : r ≤ 2 := by
    by_contra hn
    have h := Nat.mul_le_mul_left A.card (show 3 ≤ r by omega)
    rw [Nat.mul_comm A.card 3] at h
    omega
  have hr_one : r = 1 := by
    by_contra hn
    have hr_two : r = 2 := by omega
    rw [hr_two, Nat.mul_comm] at hcross_le
    omega
  rw [hr_one, mul_one] at hcount
  have ht_cases : t = 2 ∨ t = 3 := by omega
  have hcross_one (v : V) (hv : v ∈ A) :
      ((univ \ U).bipartiteAbove G.Adj v).card = 1 := (hr_const v hv).trans hr_one
  rcases ht_cases with ht_two | ht_three
  · exact atom_clique_obstruction hL hA hκ hreg (by omega) hsub hboundary
      (fun z hz => (ht z hz).trans ht_two) hcross_one
  have hnine : A.card = 9 := by omega
  have hinduced (v : (A : Set V)) : (G.induce (A : Set V)).degree v = 5 := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := G.neighborFinset v.val) (· ∈ A)
    have hins : (G.neighborFinset v.val).filter (· ∈ A) =
        ((G.induce (A : Set V)).neighborFinset v).map
          (.subtype (· ∈ (A : Set V))) := by
      ext x
      simp only [mem_filter, mem_map, mem_neighborFinset]
      constructor
      · rintro ⟨hx, hxA⟩
        exact ⟨⟨x, hxA⟩, hx, rfl⟩
      · rintro ⟨⟨y, hy⟩, h, rfl⟩
        exact ⟨h, hy⟩
    have hout : (G.neighborFinset v.val).filter (· ∉ A) =
        (univ \ U).bipartiteAbove G.Adj v.val := by
      ext x
      simp only [mem_filter, mem_neighborFinset, mem_bipartiteAbove, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨hadj, hx⟩
        exact ⟨hboundary _ (mem_boundary.mpr ⟨hx, v.val, v.property, hadj⟩), hadj⟩
      · rintro ⟨hx, hadj⟩
        exact ⟨hadj, fun hxA => hx (hsub hxA)⟩
    rw [hins, card_map, card_neighborFinset_eq_degree,
      hout, hcross_one _ v.property, card_neighborFinset_eq_degree, hreg] at hsplit
    omega
  have h := (G.induce (A : Set V)).even_card_odd_degree_vertices
  simp [hinduced, show Odd (5 : ℕ) by decide, hnine] at h
  exact (by decide : ¬ Even 9) h

private abbrev WitnessVertex := (ULift.{u} (Fin 2) × Fin 3) ⊕ Fin 4

private def witnessAdj : WitnessVertex → WitnessVertex → Prop
  | .inl x, .inl y => x.1 = y.1 ∧ x.2 ≠ y.2
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr _, .inr _ => False

private def witnessGraph : SimpleGraph WitnessVertex where
  Adj := witnessAdj
  symm.symm := by
    intro a b h
    cases a <;> cases b
    · exact ⟨h.1.symm, h.2.symm⟩
    · trivial
    · trivial
    · exact h
  loopless.irrefl := by
    intro a
    cases a <;> simp [witnessAdj]

private instance witnessDecidableAdj : DecidableRel witnessGraph.Adj
  | .inl x, .inl y => inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2 ≠ y.2))
  | .inl _, .inr _ => inferInstanceAs (Decidable True)
  | .inr _, .inl _ => inferInstanceAs (Decidable True)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

private def witnessU : Finset WitnessVertex := univ.filter (·.isLeft = true)

@[simp] private theorem witness_inl_mem (x : ULift.{u} (Fin 2) × Fin 3) :
    .inl x ∈ witnessU := by simp [witnessU]

@[simp] private theorem witness_inr_not_mem (x : Fin 4) :
    Sum.inr x ∉ witnessU.{u} := by simp [witnessU]

private def witnessIso (p : Equiv.Perm (ULift.{u} (Fin 2))) (q : Equiv.Perm (Fin 3))
    (r : Equiv.Perm (Fin 4)) : witnessGraph.{u} ≃g witnessGraph.{u} where
  toEquiv := Equiv.sumCongr (Equiv.prodCongr p q) r
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp [witnessGraph, witnessAdj]

private theorem witness_internal_common_neighbors :
    ∀ a b : WitnessVertex, a ∈ witnessU → b ∈ witnessU → witnessGraph.Adj a b →
      (witnessGraph.neighborFinset a ∩ witnessGraph.neighborFinset b).card = 5 := by
  decide

private theorem witness_cross_common_neighbors :
    ∀ (a : ULift.{u} (Fin 2) × Fin 3) (b : Fin 4),
      (witnessGraph.neighborFinset (.inl a) ∩ witnessGraph.neighborFinset (.inr b)).card = 2 := by
  decide

private theorem witness_detect_U (a : WitnessVertex) :
    a ∈ witnessU ↔ ∃ b, witnessGraph.Adj a b ∧
      (witnessGraph.neighborFinset a ∩ witnessGraph.neighborFinset b).card = 5 := by
  constructor
  · cases a with
    | inr a => intro ha; exact (witness_inr_not_mem a ha).elim
    | inl a =>
      intro ha
      let b : WitnessVertex := .inl (a.1, a.2 + 1)
      have hb : witnessGraph.Adj (Sum.inl a) b :=
        ⟨rfl, (by decide : ∀ i : Fin 3, i ≠ i + 1) a.2⟩
      exact ⟨b, hb, witness_internal_common_neighbors _ _ ha (witness_inl_mem _) hb⟩
  · rintro ⟨b, hab, hcount⟩
    cases a with
    | inl a => exact witness_inl_mem a
    | inr a =>
      cases b with
      | inr b => exact hab.elim
      | inl b =>
        have h := witness_cross_common_neighbors b a
        rw [inter_comm, h] at hcount
        contradiction

private theorem witness_preserves (f : witnessGraph.{u} ≃g witnessGraph.{u})
    (v : WitnessVertex) : f v ∈ witnessU ↔ v ∈ witnessU := by
  have forward (g : witnessGraph.{u} ≃g witnessGraph.{u}) (a : WitnessVertex)
      (ha : a ∈ witnessU) : g a ∈ witnessU := by
    obtain ⟨b, hab, hcount⟩ := (witness_detect_U a).mp ha
    refine (witness_detect_U (g a)).mpr ⟨g b, g.map_adj_iff.mpr hab, ?_⟩
    have heq := Finset.card_equiv g.toEquiv
      (s := witnessGraph.neighborFinset a ∩ witnessGraph.neighborFinset b)
      (t := witnessGraph.neighborFinset (g a) ∩ witnessGraph.neighborFinset (g b)) (by
        intro x
        change _ ↔ g x ∈ _
        simp only [mem_inter, mem_neighborFinset, g.map_adj_iff])
    exact heq.symm.trans hcount
  exact ⟨fun hv => by simpa using forward f.symm (f v) hv, forward f v⟩

private theorem swap_pair {a b c d : Fin 3} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ q : Equiv.Perm (Fin 3), q a = c ∧ q b = d := by
  let first := Equiv.swap a c
  have ha : first a = c := Equiv.swap_apply_left _ _
  have hbc : c ≠ first b := fun h => hab (first.injective (ha.trans h))
  let second := Equiv.swap (first b) d
  exact ⟨first.trans second, (congrArg second ha).trans (Equiv.swap_apply_of_ne_of_ne hbc hcd),
    Equiv.swap_apply_left _ _⟩

private theorem witness_shape : ShapeL witnessGraph.{u} witnessU where
  preserves := witness_preserves
  vertex_trans := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        exact ⟨witnessIso (Equiv.swap a.1 b.1) (Equiv.swap a.2 b.2) (Equiv.refl _),
          by change Sum.inl (_, _) = Sum.inl b; simp⟩
      | inr b => simp at h
    | inr a =>
      cases b with
      | inl b => simp at h
      | inr b =>
        exact ⟨witnessIso (Equiv.refl _) (Equiv.refl _) (Equiv.swap a b),
          by change Sum.inr _ = Sum.inr b; simp⟩
  no_adj_outside := by
    intro a b ha hb
    cases a <;> cases b <;> simp_all [witnessGraph, witnessAdj]
  internal_nonempty :=
    ⟨.inl (⟨0⟩, 0), witness_inl_mem _, .inl (⟨0⟩, 1), witness_inl_mem _, by decide⟩
  cross_nonempty :=
    ⟨.inl (⟨0⟩, 0), witness_inl_mem _, .inr 0, witness_inr_not_mem _, trivial⟩
  internal_trans := by
    intro a b c d ha hb hc hd hab hcd
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp_all only [witness_inr_not_mem, witness_inl_mem]
    rename_i a b c d
    change a.1 = b.1 ∧ a.2 ≠ b.2 at hab
    change c.1 = d.1 ∧ c.2 ≠ d.2 at hcd
    obtain ⟨q, hqa, hqb⟩ := swap_pair hab.2 hcd.2
    let p := Equiv.swap a.1 c.1
    refine ⟨witnessIso p q (Equiv.refl _), Or.inl ⟨?_, ?_⟩⟩
    · change Sum.inl (p a.1, q a.2) = Sum.inl c
      simp [p, hqa]
    · change Sum.inl (p b.1, q b.2) = Sum.inl d
      rw [← hab.1, hqb]
      exact congrArg Sum.inl (Prod.ext ((Equiv.swap_apply_left _ _).trans hcd.1) rfl)
  cross_trans := by
    intro a b c d ha hb hc hd hab hcd
    clear hab hcd
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp_all only [witness_inr_not_mem, witness_inl_mem]
    rename_i a b c d
    refine ⟨witnessIso (Equiv.swap a.1 c.1) (Equiv.swap a.2 c.2) (Equiv.swap b d), ?_, ?_⟩
    · change Sum.inl (_, _) = Sum.inl c
      simp
    · change Sum.inr _ = Sum.inr d
      simp

private theorem witness_connected : witnessGraph.{u}.Connected := by
  refine (connected_iff_exists_forall_reachable (G := witnessGraph)).mpr ⟨.inr 0, ?_⟩
  intro v
  cases v with
  | inl a => exact (show witnessGraph.Adj (.inr 0) (.inl a) from trivial).reachable
  | inr b =>
    exact (show witnessGraph.Adj (.inr 0) (.inl (⟨0⟩, 0)) from trivial).reachable.trans
      (show witnessGraph.Adj (.inl (⟨0⟩, 0)) (.inr b) from trivial).reachable

private theorem witness_regular : ∀ v, witnessGraph.{u}.degree v = 6 := by decide

private theorem witness_connectivity : vertexConnectivity witnessGraph.{u} = 4 := by
  apply le_antisymm
  · let A : Finset (WitnessVertex.{u}) := {.inl (⟨0⟩, 0), .inl (⟨0⟩, 1), .inl (⟨0⟩, 2)}
    let W : Finset (WitnessVertex.{u}) := univ \ witnessU
    have hA : A.Nonempty := ⟨.inl (⟨0⟩, 0), by decide⟩
    have hfar : (opposite witnessGraph A).Nonempty := ⟨.inl (⟨1⟩, 0), by decide⟩
    have hb : boundary witnessGraph A = W := by decide
    have hcard : W.card = 4 := by decide
    have hle : vertexConnectivity witnessGraph ≤ W.card :=
      connectivity_le_cut witnessGraph (hb ▸ boundary_separates hA hfar)
    simpa only [hcard] using hle
  · exact four_le_vertexConnectivity_of_degree_six witness_connected witness_regular witness_shape

/-- Two triangles joined to four independent vertices attain connectivity four in shape (L). -/
theorem exists_degree_six_shapeL :
    ∃ (G : SimpleGraph ((ULift.{u} (Fin 2) × Fin 3) ⊕ Fin 4))
      (U : Finset ((ULift.{u} (Fin 2) × Fin 3) ⊕ Fin 4))
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 6) ∧ vertexConnectivity G = 4 :=
  ⟨witnessGraph, witnessU, witnessDecidableAdj, witness_shape, witness_connected,
    witness_regular, witness_connectivity⟩

end D5.S3.Combinatorics.Graph.VertexConnectivity
