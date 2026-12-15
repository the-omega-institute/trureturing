/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeSix
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeSix
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.DegreeSum]
   utility: none
   digest: The minimum vertex connectivity at degree six in shape L equals four. -/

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

open private degree_le_card_erase_add_boundary atom_crossing_counts
  neighborFinset_subset_erase_union_crossing atom_clique_obstruction from
  D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL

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
    atom_crossing_counts hL hconn hreg (by omega) hlt hA (by omega)
  rw [hκ] at hcount
  have ht_le : t ≤ 3 := by
    have h := Nat.mul_le_mul_right t hk
    omega
  have hcross_le : A.card * r ≤ 9 := by omega
  have hdegree_size :
      6 ≤ A.card - 1 + r := by
    have h := (card_le_card (neighborFinset_subset_erase_union_crossing hboundary ha)).trans
      (card_union_le _ _)
    rwa [card_neighborFinset_eq_degree, hreg, card_erase_of_mem ha, hr_const a ha] at h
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
  · exact atom_clique_obstruction hL hreg hA (by omega) (by omega) (by omega)
      hsub hboundary ht hcross_one
  have hnine : A.card = 9 := by omega
  have hinduced (v : (A : Set V)) : (G.induce (A : Set V)).degree v = 5 := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := G.neighborFinset v.val) (· ∈ A)
    have hins : (G.neighborFinset v.val).filter (· ∈ A) =
        G.neighborFinset v.val ∩ (A : Set V).toFinset := by
      ext x
      simp
    have hout : (G.neighborFinset v.val).filter (· ∉ A) =
        (univ \ U).bipartiteAbove G.Adj v.val := by
      ext x
      simp only [mem_filter, mem_neighborFinset, mem_bipartiteAbove, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨hadj, hx⟩
        exact ⟨hboundary _ (mem_boundary.mpr ⟨hx, v.val, v.property, hadj⟩), hadj⟩
      · rintro ⟨hx, hadj⟩
        exact ⟨hadj, fun hxA => hx (hsub hxA)⟩
    rw [hins, ← map_neighborFinset_induce, card_map, card_neighborFinset_eq_degree,
      hout, hcross_one _ v.property, card_neighborFinset_eq_degree, hreg] at hsplit
    omega
  have hcard : Fintype.card (A : Set V) = 9 := by simpa using hnine
  have h := (G.induce (A : Set V)).even_card_odd_degree_vertices
  simp [hinduced, hcard] at h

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
    ∀ a b : WitnessVertex, a ∈ witnessU → b ∉ witnessU → witnessGraph.Adj a b →
      (witnessGraph.neighborFinset a ∩ witnessGraph.neighborFinset b).card = 2 := by
  decide

private theorem witness_detect_U (a : WitnessVertex) :
    a ∈ witnessU ↔ ∃ b, witnessGraph.Adj a b ∧
      (witnessGraph.neighborFinset a ∩ witnessGraph.neighborFinset b).card = 5 := by
  constructor
  · cases a with
    | inr a => intro ha; exact (witness_inr_not_mem a ha).elim
    | inl a =>
      intro ha
      let b := Sum.inl (a.1, a.2 + 1)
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
        have h := witness_cross_common_neighbors (.inl b) (.inr a)
          (witness_inl_mem b) (witness_inr_not_mem a) hab.symm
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
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all only [witness_inr_not_mem, witness_inl_mem]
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
    intro a b c d ha hb hc hd _ _
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all only [witness_inr_not_mem, witness_inl_mem]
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
