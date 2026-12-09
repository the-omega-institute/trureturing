/- GID: D5/S3/Combinatorics/Graph/Conductance/LowerStructure
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Connected sides at the half-volume pivot give the two-thirds cut density bound. -/

import D5.S3.Combinatorics.Graph.Conductance.LowerRounding

/-! Connectivity and density in the absence of a cut of conductance at most two thirds. -/

namespace ConductanceLower

open Finset SimpleGraph
open ConductanceUpper (crossing crossing_le_card_of_boundary exists_connected_half_volume_pivot
  exists_zero_crossing_of_not_connected internal internal_add_one_ge_card
  preconnected_delete_of_no_small_single_boundary volume volume_add_compl
  volume_eq_twice_internal_add_crossing)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- On the smaller-volume side, the cut inequality is an internal-edge bound. -/
theorem goodLowerCut_iff_of_volume_le {S : Finset V} (hvol : volume G S ≤ G.edgeFinset.card) :
    GoodLowerCut G S ↔ S.Nonempty ∧ Sᶜ.Nonempty ∧ volume G S ≤ 6 * internal G S := by
  have htotal := volume_add_compl G S
  have hpartition := volume_eq_twice_internal_add_crossing G S
  unfold GoodLowerCut
  rw [min_eq_left (by omega : volume G S ≤ volume G Sᶜ)]
  constructor <;> rintro ⟨ha, hb, h⟩ <;> exact ⟨ha, hb, by omega⟩

theorem high_of_no_goodLowerCut (h : ¬ ∃ S, GoodLowerCut G S) {S : Finset V}
    (hne : S.Nonempty) (hc : Sᶜ.Nonempty) (hvol : volume G S ≤ G.edgeFinset.card) :
    6 * internal G S + 1 ≤ volume G S := by
  by_contra! hlt
  exact h ⟨S, (goodLowerCut_iff_of_volume_le G hvol).2 ⟨hne, hc, by omega⟩⟩

theorem connected_of_no_goodLowerCut [Nonempty V] (h : ¬ ∃ S, GoodLowerCut G S) :
    G.Connected := by
  by_contra hc
  obtain ⟨S, hS, hSc, hcross⟩ := exists_zero_crossing_of_not_connected G hc
  exact h ⟨S, hS, hSc, by simp [hcross]⟩

theorem preconnected_delete_of_no_goodLowerCut (h : ¬ ∃ S, GoodLowerCut G S)
    (hdeg : ∀ x, 2 ≤ G.degree x) (v : V) :
    (G.induce ((univ.erase v : Finset V) : Set V)).Preconnected := by
  apply preconnected_delete_of_no_small_single_boundary G hdeg v
  intro S hc hcard hvol hconn hboundary
  have hhigh := high_of_no_goodLowerCut G h (card_pos.mp (by omega)) hc hvol
  have hint := internal_add_one_ge_card G hconn
  have hcross := crossing_le_card_of_boundary G hboundary
  have hpartition := volume_eq_twice_internal_add_crossing G S
  omega

theorem connected_delete_of_no_goodLowerCut (h : ¬ ∃ S, GoodLowerCut G S)
    (hdeg : ∀ x, 2 ≤ G.degree x) (v : V) :
    (G.induce ((univ.erase v : Finset V) : Set V)).Connected := by
  obtain ⟨x, hx⟩ := (G.degree_pos_iff_exists_adj v).1 (by have := hdeg v; omega)
  exact { preconnected := preconnected_delete_of_no_goodLowerCut G h hdeg v
          nonempty := ⟨⟨x, by simp [hx.ne.symm]⟩⟩ }

/-- Minimum degree two and absence of a lower good cut imply the lower density bound. -/
theorem twice_edges_ge_half_volume_density [Nonempty V]
    (h : ¬ ∃ S, GoodLowerCut G S) (hdeg : ∀ x, 2 ≤ G.degree x) :
    6 * (Fintype.card V - 3) + G.minDegree + 2 ≤ 2 * G.edgeFinset.card := by
  obtain ⟨A, B, v, hvA, hvB, hA, hB, hcard, hvol, hAv, hBv⟩ :=
    exists_connected_half_volume_pivot G hdeg (connected_of_no_goodLowerCut G h).preconnected
      (preconnected_delete_of_no_goodLowerCut G h hdeg)
  have hAne := nonempty_coe_sort.mp hA.nonempty
  have hBne := nonempty_coe_sort.mp hB.nonempty
  have ha := high_of_no_goodLowerCut G h hAne ⟨v, mem_compl.mpr hvA⟩ hAv
  have hb := high_of_no_goodLowerCut G h hBne ⟨v, mem_compl.mpr hvB⟩ hBv
  have hAcard := internal_add_one_ge_card G hA
  have hBcard := internal_add_one_ge_card G hB
  have hδ := G.minDegree_le_degree v
  have hApos := card_pos.mpr hAne
  have hBpos := card_pos.mpr hBne
  omega

end ConductanceLower
