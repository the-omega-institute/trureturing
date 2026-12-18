/- GID: D5/S3/Combinatorics/Graph/Domination/GarridoUpColorDomination
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/GarridoUpColorDomination
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Domination/GarridoUpColorDomination.claim; result=D5/S3/Combinatorics/Graph/Domination/GarridoUpColorDomination.problem_5_4_false; claim=D5/S3/Combinatorics/Graph/Domination/GarridoUpColorDomination.claim
   digest: A 28-vertex tree has chromatic number two and requires four colors at minimum up-color domination weight eleven. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

/-!
# Up-color domination on a 28-vertex tree

Garrido-Vizuete, Guevara, Márquez and Robles ask in Problem 5.4 of
arXiv:2502.07248v1 whether a globally optimal up-color domination coloring
can always use fewer than twice the chromatic number. Two adjacent centers
with private leaves and three leaf-bearing tips each give a counterexample.
-/

namespace GarridoUpColorDomination

open Finset
open scoped BigOperators ENat

section Definitions

variable {V : Type*} {G : SimpleGraph V}

/-- Every vertex outside the set has a strictly higher-colored neighbor in the set.
Every vertex in the set has positive color. -/
private def UpDominates (c : G.Coloring ℕ) (D : Finset V) : Prop :=
  (∀ v ∈ D, 0 < c v) ∧
  (∀ v ∉ D, ∃ d ∈ D, G.Adj v d ∧ c v < c d)

private def weight (c : G.Coloring ℕ) (D : Finset V) : ℕ :=
  ∑ v ∈ D, c v

private def OptimalPair (c : G.Coloring ℕ) (D : Finset V) : Prop :=
  UpDominates c D ∧
  ∀ (c' : G.Coloring ℕ) (D' : Finset V), UpDominates c' D' →
    weight c D ≤ weight c' D'

/-- Minimizing first over sets and then over proper colorings gives the same
optimal colorings as minimizing over feasible pairs and projecting to the coloring. -/
private def OptimalColoring (c : G.Coloring ℕ) : Prop :=
  ∃ D, OptimalPair c D

private def colorsUsed [Fintype V] (c : G.Coloring ℕ) : Finset ℕ :=
  univ.image c

end Definitions

private abbrev Vertex := Fin 28

/-- Vertices 0 and 1 are the two centers. The tips at 0 are 2, 3, 4, and
the tips at 1 are 5, 6, 7. The centers' private leaves are 8–11 and 12–15.
Each tip has two consecutive private leaves among 16–27. -/
private def parent (v : Vertex) : Vertex :=
  if v.val < 5 then 0
  else if v.val < 8 then 1
  else if v.val < 12 then 0
  else if v.val < 16 then 1
  else Fin.ofNat 28 (2 + (v.val - 16) / 2)

private theorem parent_ne : ∀ v : Vertex, v ≠ 0 → parent v ≠ v := by decide

private def graph : SimpleGraph Vertex where
  Adj u v := (u ≠ 0 ∧ parent u = v) ∨ (v ≠ 0 ∧ parent v = u)
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun v h => h.elim (fun h => parent_ne v h.1 h.2)
    (fun h => parent_ne v h.1 h.2)⟩

private instance : DecidableRel graph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u ≠ 0 ∧ parent u = v) ∨ (v ≠ 0 ∧ parent v = u)))

/-- The two classes of the bipartition by parity of distance from center 0. -/
private def bipartition (v : Vertex) : Fin 2 :=
  if v = 0 ∨ (5 ≤ v.val ∧ v.val < 8) ∨ (12 ≤ v.val ∧ v.val < 22) then 0 else 1

private theorem bipartition_valid :
    ∀ u v : Vertex, graph.Adj u v → bipartition u ≠ bipartition v := by decide

private theorem chromatic_number : graph.chromaticNumber = 2 := by
  have proper : graph.Coloring (Fin 2) :=
    SimpleGraph.Coloring.mk bipartition (fun {_ _} => bipartition_valid _ _)
  have centerEdge : graph.Adj 0 1 := by decide
  exact le_antisymm proper.colorable.chromaticNumber_le
    (SimpleGraph.two_le_chromaticNumber_of_adj centerEdge)

section Blocks

private abbrev Block := Fin 8

private def core (b : Block) : Vertex := b.castLE (by decide : 8 ≤ 28)

private def blockOf (v : Vertex) : Block :=
  Fin.ofNat 8 (if v.val < 8 then v.val else (parent v).val)

private def block (b : Block) : Finset Vertex :=
  univ.filter fun v => blockOf v = b

private def charge (c : graph.Coloring ℕ) (D : Finset Vertex) (v : Vertex) : ℕ :=
  if v ∈ D then c v else 0

private def blockCost (c : graph.Coloring ℕ) (D : Finset Vertex) (b : Block) : ℕ :=
  ∑ v ∈ block b, charge c D v

private theorem weight_eq_blocks (c : graph.Coloring ℕ) (D : Finset Vertex) :
    weight c D = ∑ b, blockCost c D b := by
  calc
    weight c D = ∑ v : Vertex, charge c D v := by
      simp only [weight, charge, ← sum_filter, filter_mem_eq_inter, univ_inter]
    _ = ∑ b, blockCost c D b := by
      symm
      exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

private theorem weight_eq_eight (c : graph.Coloring ℕ) (D : Finset Vertex) :
    weight c D = blockCost c D 0 + blockCost c D 1 + blockCost c D 2 + blockCost c D 3 +
      blockCost c D 4 + blockCost c D 5 + blockCost c D 6 + blockCost c D 7 := by
  rw [weight_eq_blocks]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change blockCost c D 0 + (blockCost c D 1 + (blockCost c D 2 + (blockCost c D 3 +
    (blockCost c D 4 + (blockCost c D 5 + (blockCost c D 6 + blockCost c D 7)))))) = _
  omega

private theorem core_mem_block : ∀ b : Block, core b ∈ block b := by decide

private theorem leaf_neighbor : ∀ v w : Vertex, 8 ≤ v.val → graph.Adj v w → w = parent v := by
  decide

private theorem leaf_mem_parent_block :
    ∀ v : Vertex, 8 ≤ v.val →
      core (blockOf v) = parent v ∧ v ∈ block (blockOf v) ∧ v ≠ core (blockOf v) := by
  decide

private theorem leaf_mem_of_parent_omitted {c : graph.Coloring ℕ} {D : Finset Vertex}
    (h : UpDominates c D) {v : Vertex} (hv : 8 ≤ v.val) (hp : parent v ∉ D) :
    v ∈ D := by
  by_contra hvD
  obtain ⟨d, hd, hadj, _⟩ := h.2 v hvD
  exact hp (leaf_neighbor v d hv hadj ▸ hd)

private theorem card_le_blockCost_of_leaves {c : graph.Coloring ℕ} {D : Finset Vertex}
    (h : UpDominates c D) {b : Block} (S : Finset Vertex)
    (hS : ∀ v ∈ S, 8 ≤ v.val ∧ parent v = core b ∧ v ∈ block b)
    (hb : core b ∉ D) :
    S.card ≤ blockCost c D b := by
  calc
    S.card = ∑ _v ∈ S, 1 := by simp
    _ ≤ ∑ v ∈ S, charge c D v := by
      apply sum_le_sum
      intro v hv
      obtain ⟨hleaf, hparent, _⟩ := hS v hv
      have hvD := leaf_mem_of_parent_omitted h hleaf (hparent.symm ▸ hb)
      simpa [charge, hvD] using Nat.succ_le_of_lt (h.1 v hvD)
    _ ≤ blockCost c D b := sum_le_sum_of_subset (fun v hv => (hS v hv).2.2)

private def firstTwoLeaves (b : Block) : Finset Vertex :=
  let start := if b = 0 then 8 else if b = 1 then 12 else 16 + 2 * (b.val - 2)
  {Fin.ofNat 28 start, Fin.ofNat 28 (start + 1)}

private theorem firstTwoLeaves_card : ∀ b : Block, (firstTwoLeaves b).card = 2 := by decide

private theorem firstTwoLeaves_spec : ∀ (b : Block) (v : Vertex), v ∈ firstTwoLeaves b →
    8 ≤ v.val ∧ parent v = core b ∧ v ∈ block b := by decide

private theorem two_le_blockCost_of_omitted {c : graph.Coloring ℕ} {D : Finset Vertex}
    (h : UpDominates c D) {b : Block} (hb : core b ∉ D) :
    2 ≤ blockCost c D b :=
  firstTwoLeaves_card b ▸ card_le_blockCost_of_leaves h (firstTwoLeaves b)
    (firstTwoLeaves_spec b) hb

private theorem core_color_le_blockCost {c : graph.Coloring ℕ} {D : Finset Vertex}
    {b : Block} (hb : core b ∈ D) : c (core b) ≤ blockCost c D b := by
  simpa only [blockCost, charge, ite_eq_left hb] using
    single_le_sum (f := charge c D) (fun _ _ => Nat.zero_le _) (core_mem_block b)

private theorem blockCost_pos {c : graph.Coloring ℕ} {D : Finset Vertex}
    (h : UpDominates c D) (b : Block) : 1 ≤ blockCost c D b := by
  by_cases hb : core b ∈ D
  · exact (h.1 _ hb).trans_le (core_color_le_blockCost hb)
  · exact (by decide : 1 ≤ 2).trans (two_le_blockCost_of_omitted h hb)

private theorem blockCost_one {c : graph.Coloring ℕ} {D : Finset Vertex}
    (h : UpDominates c D) {b : Block} (hb : blockCost c D b = 1) :
    core b ∈ D ∧ c (core b) = 1 := by
  have hbD : core b ∈ D := by
    by_contra hn
    have := two_le_blockCost_of_omitted h hn
    omega
  exact ⟨hbD, by have := core_color_le_blockCost (c := c) hbD; have := h.1 _ hbD; omega⟩

private theorem leaf_color_lt_core {c : graph.Coloring ℕ} {D : Finset Vertex}
    (h : UpDominates c D) {v : Vertex} (hleaf : 8 ≤ v.val)
    (hbD : core (blockOf v) ∈ D) (hexact : blockCost c D (blockOf v) = c (core (blockOf v))) :
    c v < c (core (blockOf v)) := by
  obtain ⟨hparent, hv, hne⟩ := leaf_mem_parent_block v hleaf
  have hvD : v ∉ D := by
    intro hvD
    have hsubset : {v, core (blockOf v)} ⊆ block (blockOf v) :=
      insert_subset hv (singleton_subset_iff.mpr (core_mem_block _))
    have hsum := sum_le_sum_of_subset (f := charge c D) hsubset
    rw [sum_pair hne] at hsum
    change _ ≤ blockCost c D (blockOf v) at hsum
    simp only [charge, ite_eq_left hvD, ite_eq_left hbD, hexact] at hsum
    have hpositive := h.1 v hvD
    omega
  obtain ⟨d, _, hadj, hlt⟩ := h.2 v hvD
  rwa [leaf_neighbor v d hleaf hadj, ← hparent] at hlt

private def center (s : Fin 2) : Block := s.castLE (by decide : 2 ≤ 8)

private def otherSide (s : Fin 2) : Fin 2 := if s = 0 then 1 else 0

private def otherCenter (s : Fin 2) : Block := center (otherSide s)

private def tip (s : Fin 2) (i : Fin 3) : Block :=
  Fin.ofNat 8 (2 + 3 * s.val + i.val)

private def centerLeaves (s : Fin 2) : Finset Vertex :=
  if s = 0 then {8, 9, 10, 11} else {12, 13, 14, 15}

private theorem centerLeaves_card : ∀ s : Fin 2, (centerLeaves s).card = 4 := by decide

private theorem centerLeaves_spec : ∀ (s : Fin 2) (v : Vertex), v ∈ centerLeaves s →
    8 ≤ v.val ∧ parent v = core (center s) ∧ v ∈ block (center s) := by decide

private theorem centers_adj : ∀ s : Fin 2, graph.Adj (core (center s)) (core (otherCenter s)) := by
  decide

private theorem tips_adj : ∀ (s : Fin 2) (i : Fin 3),
    graph.Adj (core (center s)) (core (tip s i)) := by decide

private theorem blockCost_ge_two_of_adj_color_one {c : graph.Coloring ℕ} {D : Finset Vertex}
    (h : UpDominates c D) {u : Vertex} {b : Block} (hadj : graph.Adj u (core b))
    (hu : c u = 1) : 2 ≤ blockCost c D b := by
  by_contra hn
  have hb : blockCost c D b = 1 := by have := blockCost_pos h b; omega
  exact c.valid hadj (hu.trans (blockCost_one h hb).2.symm)

private theorem center_mem_and_color_ge_two {c : graph.Coloring ℕ} {D : Finset Vertex}
    (h : UpDominates c D) (budget : weight c D ≤ 11) (s : Fin 2) :
    core (center s) ∈ D ∧ 2 ≤ c (core (center s)) := by
  have total := weight_eq_eight c D
  have b0 := blockCost_pos h 0
  have b1 := blockCost_pos h 1
  have b2 := blockCost_pos h 2
  have b3 := blockCost_pos h 3
  have b4 := blockCost_pos h 4
  have b5 := blockCost_pos h 5
  have b6 := blockCost_pos h 6
  have b7 := blockCost_pos h 7
  have hs : core (center s) ∈ D := by
    by_contra hn
    have hfour : 4 ≤ blockCost c D (center s) :=
      centerLeaves_card s ▸ card_le_blockCost_of_leaves h (centerLeaves s)
        (centerLeaves_spec s) hn
    -- All seven other blocks must cost one. Use an edge at the other center.
    have hopen : blockCost c D (otherCenter s) = 1 ∧
        blockCost c D (tip (otherSide s) 0) = 1 := by
      fin_cases s
      · change 4 ≤ blockCost c D 0 at hfour
        change blockCost c D 1 = 1 ∧ blockCost c D 5 = 1
        omega
      · change 4 ≤ blockCost c D 1 at hfour
        change blockCost c D 0 = 1 ∧ blockCost c D 2 = 1
        omega
    have hadj : graph.Adj (core (otherCenter s)) (core (tip (otherSide s) 0)) :=
      tips_adj (otherSide s) 0
    exact c.valid hadj ((blockCost_one h hopen.1).2.trans (blockCost_one h hopen.2).2.symm)
  refine ⟨hs, ?_⟩
  by_contra hn
  have hone : c (core (center s)) = 1 := by have := h.1 _ hs; omega
  have other := blockCost_ge_two_of_adj_color_one h (centers_adj s) hone
  have t0 := blockCost_ge_two_of_adj_color_one h (tips_adj s 0) hone
  have t1 := blockCost_ge_two_of_adj_color_one h (tips_adj s 1) hone
  have t2 := blockCost_ge_two_of_adj_color_one h (tips_adj s 2) hone
  fin_cases s
  · change 2 ≤ blockCost c D 1 at other
    change 2 ≤ blockCost c D 2 at t0
    change 2 ≤ blockCost c D 3 at t1
    change 2 ≤ blockCost c D 4 at t2
    omega
  · change 2 ≤ blockCost c D 0 at other
    change 2 ≤ blockCost c D 5 at t0
    change 2 ≤ blockCost c D 6 at t1
    change 2 ≤ blockCost c D 7 at t2
    omega

private theorem budget_profile {c : graph.Coloring ℕ} {D : Finset Vertex}
    (h : UpDominates c D) (budget : weight c D ≤ 11) :
    weight c D = 11 ∧
    ((c 0 = 2 ∧ c 1 = 3) ∨ (c 0 = 3 ∧ c 1 = 2)) ∧
    blockCost c D 0 = c 0 ∧ blockCost c D 1 = c 1 ∧
    (∀ b : Block, 2 ≤ b.val → blockCost c D b = 1) := by
  have total := weight_eq_eight c D
  have ⟨mem0, lower0⟩ := center_mem_and_color_ge_two h budget 0
  have ⟨mem1, lower1⟩ := center_mem_and_color_ge_two h budget 1
  have cost0 := core_color_le_blockCost (c := c) mem0
  have cost1 := core_color_le_blockCost (c := c) mem1
  change 2 ≤ c 0 at lower0
  change 2 ≤ c 1 at lower1
  change c 0 ≤ blockCost c D 0 at cost0
  change c 1 ≤ blockCost c D 1 at cost1
  have hne := c.valid (centers_adj 0)
  change c 0 ≠ c 1 at hne
  have b2 := blockCost_pos h 2
  have b3 := blockCost_pos h 3
  have b4 := blockCost_pos h 4
  have b5 := blockCost_pos h 5
  have b6 := blockCost_pos h 6
  have b7 := blockCost_pos h 7
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  intro b hb
  have hcases : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 :=
    (show ∀ i : Block, 2 ≤ i.val → i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7
      by decide) b hb
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem weight_lower_bound {c : graph.Coloring ℕ} {D : Finset Vertex}
    (h : UpDominates c D) : 11 ≤ weight c D := by
  by_contra hn
  have hbudget : weight c D ≤ 11 := by omega
  have := (budget_profile h hbudget).1
  omega

private def witnessColor (v : Vertex) : ℕ :=
  if v = 0 then 2 else if v = 1 then 3 else if v.val < 8 then 1 else 0

private def witnessColoring : graph.Coloring ℕ :=
  SimpleGraph.Coloring.mk witnessColor (fun {u v} =>
    (show ∀ x y : Vertex, graph.Adj x y → witnessColor x ≠ witnessColor y by decide) u v)

private def witnessSet : Finset Vertex := univ.filter fun v => v.val < 8

private theorem witness_valid : UpDominates witnessColoring witnessSet := by
  have hpositive : ∀ v ∈ witnessSet, 0 < witnessColor v := by decide
  have hparent : ∀ v ∉ witnessSet,
      parent v ∈ witnessSet ∧ graph.Adj v (parent v) ∧ witnessColor v < witnessColor (parent v) :=
    by decide
  exact ⟨hpositive, fun v hv => ⟨parent v, hparent v hv⟩⟩

private theorem witness_weight : weight witnessColoring witnessSet = 11 := by decide

private theorem witness_optimal : OptimalPair witnessColoring witnessSet := by
  refine ⟨witness_valid, fun c D h => ?_⟩
  rw [witness_weight]
  exact weight_lower_bound h

private theorem block_eq_zero_or_one_or_tip :
    ∀ b : Block, b = 0 ∨ b = 1 ∨ 2 ≤ b.val := by decide

private theorem core_blockOf : ∀ v : Vertex, v.val < 8 → core (blockOf v) = v := by decide

private theorem tipLeaf_block : 2 ≤ (blockOf (16 : Vertex)).val := by decide

private theorem colors_at_most_eleven {c : graph.Coloring ℕ} {D : Finset Vertex}
    (h : UpDominates c D) (budget : weight c D ≤ 11) :
    colorsUsed c = {0, 1, 2, 3} := by
  obtain ⟨_, hcenters, cost0, cost1, costs⟩ := budget_profile h budget
  have hcore (b : Block) : core b ∈ D ∧ blockCost c D b = c (core b) ∧ c (core b) ≤ 3 := by
    rcases block_eq_zero_or_one_or_tip b with rfl | rfl | hb
    · have hm := (center_mem_and_color_ge_two h budget 0).1
      exact ⟨hm, cost0, by change c 0 ≤ 3; rcases hcenters with h | h <;> omega⟩
    · have hm := (center_mem_and_color_ge_two h budget 1).1
      exact ⟨hm, cost1, by change c 1 ≤ 3; rcases hcenters with h | h <;> omega⟩
    · obtain ⟨hm, hc⟩ := blockCost_one h (costs b hb)
      exact ⟨hm, (costs b hb).trans hc.symm, by omega⟩
  have vertexColorBound (v : Vertex) : c v ≤ 3 := by
    by_cases hv : v.val < 8
    · simpa only [core_blockOf v hv] using (hcore (blockOf v)).2.2
    · obtain ⟨hm, he, hle⟩ := hcore (blockOf v)
      exact (leaf_color_lt_core h (by omega) hm he).le.trans hle
  have htip : c 2 = 1 := (blockCost_one h (costs 2 (by decide))).2
  have hleaf : c 16 = 0 := by
    have hblock := blockCost_one h (costs _ tipLeaf_block)
    have hlt : c 16 < c (core (blockOf 16)) :=
      leaf_color_lt_core h (by decide) hblock.1 ((costs _ tipLeaf_block).trans hblock.2.symm)
    omega
  ext k
  simp only [colorsUsed, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨v, rfl⟩
    have := vertexColorBound v
    omega
  · rcases hcenters with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨16, hleaf⟩, ⟨2, htip⟩, ⟨0, hx⟩, ⟨1, hy⟩]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨16, hleaf⟩, ⟨2, htip⟩, ⟨1, hy⟩, ⟨0, hx⟩]

end Blocks

/-- Every finite simple graph is asserted to have a globally minimum-weight
up-color domination coloring using strictly fewer than twice its chromatic number. -/
def claim : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∃ c : G.Coloring ℕ, OptimalColoring c ∧
      ((colorsUsed c).card : ℕ∞) < 2 * G.chromaticNumber

/-- Garrido-Vizuete, Guevara, Márquez and Robles's Problem 5.4 has a negative answer. -/
theorem problem_5_4_false : ¬ claim := by
  intro h
  obtain ⟨c, ⟨D, hD⟩, hlt⟩ := h Vertex graph
  have exactWeight : weight c D = 11 := by
    rw [← witness_weight]
    exact le_antisymm (hD.2 _ _ witness_optimal.1) (witness_optimal.2 _ _ hD.1)
  rw [colors_at_most_eleven hD.1 exactWeight.le, chromatic_number] at hlt
  exact (by decide : ¬ ((({0, 1, 2, 3} : Finset ℕ).card : ℕ∞) < 2 * 2)) hlt

end GarridoUpColorDomination
