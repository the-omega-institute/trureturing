/- GID: D5/S3/Combinatorics/Graph/CycleSystems/Windmill
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CycleSystems/Windmill
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Boolean choices on ordered blade pairs inject into windmill cycle systems. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: D5/S3/Combinatorics/Graph/AdjacencyProduct/WindmillClassification.match_1 sha256:aba5bdc251cdded8b0ff634f33ab885e107ac0762a2db1f336e66ae5bf887ee1, D5/S3/Combinatorics/Graph/AdjacencyProduct/WindmillClassification.windmill sha256:f922655f2feec5eba01db0b6f3f5345d1aa0f6306586a51375003f0cdeaf1de0
fan: proof_shape: bind-only; escape_witness: none; consumers: blade_circuit, bookValue_lt_fan24, fan24_lower, fanEmbedding, fanFamily_system, fan_connected, fan_corank, fan_edges, maximality_false, windmill24_beats_book49.
tip: proof_shape: bind-only; escape_witness: none; consumers: blade, blade_circuit, blade_disjoint, fan_edges.
blade: proof_shape: content; escape_witness: blade; consumers: blade_card, blade_disjoint, blade_nonempty, fanEmbedding, fanFamily, fanFamily_system, fan_corank, fan_edges.
blade_circuit: proof_shape: content; escape_witness: triangle_circuit; consumers: fanFamily_system.
blade_card: proof_shape: bind-only; escape_witness: none; consumers: blade_nonempty, fan_corank.
blade_nonempty: proof_shape: bind-only; escape_witness: none; consumers: fanEmbedding, fanFamily_system.
blade_disjoint: proof_shape: bind-only; escape_witness: none; consumers: fanEmbedding, fanFamily_system, fan_corank.
fan_connected: proof_shape: content; escape_witness: fan_connected; consumers: fan_corank, windmill24_beats_book49.
fan_edges: proof_shape: content; escape_witness: fan_edges; consumers: fan_corank.
fan_vertices: proof_shape: bind-only; escape_witness: none; consumers: fan_corank, windmill24_beats_book49.
fan_corank: proof_shape: content; escape_witness: fan_edges, fan_connected; consumers: fanFamily_system.
Earlier: proof_shape: bind-only; escape_witness: none; consumers: fan24_lower, fanEmbedding, fanFamily, fanFamily_system, le_of_mem_row, row, row_label, self_mem_row.
row: proof_shape: content; escape_witness: row; consumers: fanEmbedding, fanFamily, fanFamily_system, le_of_mem_row, row_label.
self_mem_row: proof_shape: bind-only; escape_witness: none; consumers: fanFamily_system, row_label.
le_of_mem_row: proof_shape: bind-only; escape_witness: none; consumers: fanFamily_system, row_label.
row_label: proof_shape: bind-only; escape_witness: none; consumers: fanEmbedding, fanFamily_system.
fanFamily: proof_shape: content; escape_witness: row; consumers: fanEmbedding, fanFamily_system.
fanFamily_system: proof_shape: content; escape_witness: fanFamily_system; consumers: fanEmbedding.
fanEmbedding: proof_shape: content; escape_witness: fanFamily_system; consumers: fan24_lower.
-/

import D5.S3.Combinatorics.Graph.CycleSystems.GraphicCycleSystem
import D5.S3.Combinatorics.Graph.AdjacencyProduct.WindmillClassification
import Batteries.Tactic.OpenPrivate

/-! The triangular windmill and its cycle-system injection at any blade count. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CorryCycleSystems

open private triangle_circuit corank_connected blocks mem_blocks mem_blocks_iff blocks_injective
  from D5.S3.Combinatorics.Graph.CycleSystems.GraphicCycleSystem

open SimpleGraph
open scoped Sym2
open D5.S3.Combinatorics.Graph.AdjacencyProduct.WindmillClassification (windmill)

private abbrev fan (r : ℕ) : SimpleGraph (Option (Fin r × Fin 2)) := windmill r 3

private def tip {r : ℕ} (i : Fin r) (j : Fin 2) : Option (Fin r × Fin 2) := some (i, j)

private def blade {r : ℕ} (i : Fin r) : Finset (Sym2 (Option (Fin r × Fin 2))) :=
  {s(none, tip i 0), s(tip i 0, tip i 1), s(tip i 1, none)}

private theorem blade_circuit {r : ℕ} (i : Fin r) : Circuit (fan r) (blade i) := by
  exact triangle_circuit (by trivial)
    (by exact ⟨rfl, by change (0 : Fin 2) ≠ 1; decide⟩) (by trivial)

private theorem blade_card {r : ℕ} (i : Fin r) : (blade i).card = 3 := by
  simp [blade, tip, Finset.card_insert_of_notMem]

private theorem blade_nonempty {r : ℕ} (i : Fin r) : (blade i).Nonempty := by
  exact Finset.card_pos.mp (by rw [blade_card]; decide)

private theorem blade_disjoint {r : ℕ} :
    Pairwise (fun i j : Fin r => Disjoint (blade i) (blade j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro e he hf
  simp only [blade, Finset.mem_insert, Finset.mem_singleton] at he hf
  rcases he with he | he | he <;> rcases hf with hf | hf | hf <;>
    have h := he.symm.trans hf <;> simp [tip, hij] at h

private theorem fan_connected (r : ℕ) : (fan r).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨none, ?_⟩
  rintro (_ | x)
  · rfl
  · exact ⟨.cons (by trivial) .nil⟩

private theorem fan_edges (r : ℕ) :
    (fan r).edgeSet = (blocks blade (Finset.univ : Finset (Fin r)) : Set _) := by
  ext e
  obtain ⟨x,y⟩ := e
  change (fan r).Adj x y ↔ s(x,y) ∈ blocks blade Finset.univ
  simp only [mem_blocks, Finset.mem_univ, true_and, blade, Finset.mem_insert, Finset.mem_singleton]
  cases x with
  | none =>
    cases y with
    | none => simp [fan, windmill, tip]
    | some z =>
      obtain ⟨i,j⟩ := z
      fin_cases j <;> simp [fan, windmill, tip]
  | some x =>
    obtain ⟨i,a⟩ := x
    cases y with
    | none => fin_cases a <;> simp [fan, windmill, tip]
    | some y =>
      obtain ⟨j,b⟩ := y
      fin_cases a <;> fin_cases b <;> simp [fan, windmill, tip, eq_comm]

private theorem fan_vertices (r : ℕ) : Nat.card (Option (Fin r × Fin 2)) = 2 * r + 1 := by
  simp [Nat.card_eq_fintype_card, Nat.mul_comm]

private theorem fan_corank (r : ℕ) : corank (fan r) = r := by
  rw [corank_connected (fan_connected r), fan_edges, Nat.card_coe_set_eq, Set.ncard_coe_finset, fan_vertices]
  change (Finset.univ.biUnion blade).card + 1 - (2 * r + 1) = r
  rw [Finset.card_biUnion]
  · simp only [blade_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  · intro i _ j _ hij
    exact blade_disjoint hij

private abbrev Earlier (r : ℕ) := {p : Fin r × Fin r // p.2 < p.1}

private def row {r : ℕ} (f : Earlier r → Bool) (i : Fin r) : Finset (Fin r) :=
  Finset.univ.filter fun j => j = i ∨ ∃ h : j < i, f ⟨(i,j), h⟩ = true

private theorem self_mem_row {r : ℕ} (f : Earlier r → Bool) (i : Fin r) : i ∈ row f i := by
  simp [row]

private theorem le_of_mem_row {r : ℕ} {f : Earlier r → Bool} {i j : Fin r}
    (h : j ∈ row f i) : j ≤ i := by
  simp only [row, Finset.mem_filter, Finset.mem_univ, true_and] at h
  rcases h with rfl | ⟨hlt, _⟩
  · exact le_rfl
  · exact hlt.le

private theorem row_label {r : ℕ} {f g : Earlier r → Bool} {i j : Fin r}
    (h : row f i = row g j) : i = j := by
  apply le_antisymm
  · exact le_of_mem_row (h ▸ self_mem_row f i)
  · exact le_of_mem_row (h.symm ▸ self_mem_row g j)

private def fanFamily {r : ℕ} (f : Earlier r → Bool) : Finset (Finset (Sym2 (Option (Fin r × Fin 2)))) :=
  Finset.univ.image (blocks blade ∘ row f)

private theorem fanFamily_system {r : ℕ} (f : Earlier r → Bool) : IsCycleSystem (fan r) (fanFamily f) := by
  have hrow : Function.Injective (blocks blade ∘ row f) :=
    fun _ _ h => row_label (blocks_injective blade_disjoint blade_nonempty h)
  refine ⟨?_, ?_, ?_⟩
  · rw [fanFamily, Finset.card_image_of_injective _ hrow, Finset.card_univ, Fintype.card_fin, fan_corank]
  · intro A hA e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, hj, hej⟩ := mem_blocks.mp he
    exact ⟨blade j, fun _ hx => mem_blocks.mpr ⟨j,hj,hx⟩, blade_circuit j, hej⟩
  · intro S hS hSne
    obtain ⟨T, _, hT⟩ := Finset.subset_image_iff.mp hS
    have hne : T.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.image_empty] at hT
      exact hSne.ne_empty hT.symm
    let i := T.max' hne
    have hi := T.max'_mem hne
    refine ⟨blade i, blade_circuit i, ?_⟩
    intro e he
    have hmem : e ∈ blocks blade (row f i) := mem_blocks.mpr ⟨i, self_mem_row f i, he⟩
    rw [← hT]
    refine ⟨_, ⟨Finset.mem_image_of_mem _ hi, hmem⟩, ?_⟩
    rintro A ⟨hA, heA⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hA
    have hij : i ≤ j := le_of_mem_row ((mem_blocks_iff blade_disjoint he).mp heA)
    have hji : j ≤ i := T.le_max' j hj
    rw [le_antisymm hji hij]

private def fanEmbedding (r : ℕ) : (Earlier r → Bool) ↪ CycleSystems (fan r) where
  toFun f := ⟨fanFamily f, fanFamily_system f⟩
  inj' := by
    intro f g h
    have hfam := congrArg Subtype.val h
    change fanFamily f = fanFamily g at hfam
    funext p
    obtain ⟨⟨i,j⟩, hji⟩ := p
    have hi : blocks blade (row f i) ∈ fanFamily f := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [hfam] at hi
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hi
    have heq : row g k = row f i := blocks_injective blade_disjoint blade_nonempty hk
    have hki := row_label heq
    subst k
    have he : (j ∈ row g i) ↔ (j ∈ row f i) := by rw [heq]
    simp [row, ne_of_lt hji, hji] at he
    cases hg : g ⟨(i,j),hji⟩ <;> cases hf : f ⟨(i,j),hji⟩ <;> simp_all

end D5.S3.Combinatorics.Graph.CorryCycleSystems
