/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest25
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGSparsest25
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest25.connectedArcCounts25_isLeast; premises=D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount
   digest: The minimum arc count of a connected DDMOG on twenty-five vertices is 38. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24

/-!
# Connected DDMOGs of order 25

The degree-sum bound gives at least 38 arcs at order 25. An explicit
connected orientation attains this bound, answering Question 1.15 of
Aceska, Lort, Ripperger and Wilcher (arXiv:2611.10196v1) at this order.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest25

open Finset AceskaLortRippergerSparsest14

section Certificate

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The arcs are in index coordinates. Index `i` carries label `i + 1`. -/
private def arcs : Finset (Fin 25 × Fin 25) :=
  {(0, 22), (1, 8), (1, 15), (2, 4), (2, 9), (3, 0),
   (3, 9), (4, 17), (5, 19), (6, 12), (6, 13), (7, 5),
   (7, 14), (8, 23), (9, 6), (10, 3), (10, 17), (11, 5),
   (11, 12), (12, 18), (13, 23), (14, 2), (14, 4), (15, 19),
   (16, 6), (16, 13), (17, 15), (18, 0), (18, 11), (19, 21),
   (20, 7), (20, 16), (21, 8), (21, 10), (22, 24), (23, 22),
   (24, 1), (24, 20)}

private def witness : Digraph (Fin 25) := ⟨fun u v => (u,v) ∈ arcs⟩

private def labels (v : Fin 25) : ℤ := (v.val : ℤ) + 1

private instance witness_adj_decidable : DecidableRel witness.Adj :=
  inferInstanceAs (DecidableRel (fun u v : Fin 25 => (u,v) ∈ arcs))

private instance underlying_adj_decidable : DecidableRel witness.toSimpleGraphInclusive.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel witness.Adj).Adj)

private theorem witness_oriented : Std.Asymm witness.Adj := by
  apply asymm_def.mpr
  decide +kernel

private theorem labels_consecutive : IsConsecutiveLabeling labels := by
  let shift : ℕ ↪ ℤ := Nat.castEmbedding.trans (addLeftEmbedding 1)
  let shiftedFin : Fin 25 ↪ ℤ := Fin.valEmbedding.trans shift
  have image_eq : shiftedFin '' Set.univ = Set.Icc (1 : ℤ) (↑(25 : ℕ)) := by
    rw [← Finset.coe_univ, ← Finset.coe_map, ← Finset.coe_Icc,
      show shiftedFin = Fin.valEmbedding.trans shift from rfl, ← Finset.map_map,
      Fin.map_valEmbedding_univ, Nat.Iio_eq_range, Int.Icc_eq_finset_map,
      add_sub_cancel_right, Int.toNat_natCast]
  have labels_eq : (shiftedFin : Fin 25 → ℤ) = labels := by
    funext v
    change (1 : ℤ) + (v.val : ℤ) = (v.val : ℤ) + 1
    exact add_comm _ _
  have bijective := shiftedFin.injective.bijOn_image (s := Set.univ)
  rw [image_eq, labels_eq] at bijective
  simpa only [IsConsecutiveLabeling, Fintype.card_fin] using bijective

private theorem witness_weights : ∀ x : Fin 25, weight witness labels x = 0 := by
  intro x
  fin_cases x <;>
    norm_num [weight, witness, arcs, labels, Fin.sum_univ_succ]

private theorem witness_ddm : IsDDMLabeling witness labels := by
  exact ⟨labels_consecutive, 0, witness_weights⟩

private theorem witness_edges : edgeCount witness = 38 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  decide +kernel

private theorem witness_connected : witness.toSimpleGraphInclusive.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨0, ?_⟩
  have h0 : witness.toSimpleGraphInclusive.Reachable 0 0 := SimpleGraph.Reachable.refl _
  have h3 : witness.toSimpleGraphInclusive.Reachable 0 3 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 3 from by decide +kernel).reachable
  have h18 : witness.toSimpleGraphInclusive.Reachable 0 18 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 18 from by decide +kernel).reachable
  have h22 : witness.toSimpleGraphInclusive.Reachable 0 22 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 22 from by decide +kernel).reachable
  have h9 : witness.toSimpleGraphInclusive.Reachable 0 9 :=
    h3.trans (show witness.toSimpleGraphInclusive.Adj 3 9 from by decide +kernel).reachable
  have h10 : witness.toSimpleGraphInclusive.Reachable 0 10 :=
    h3.trans (show witness.toSimpleGraphInclusive.Adj 3 10 from by decide +kernel).reachable
  have h11 : witness.toSimpleGraphInclusive.Reachable 0 11 :=
    h18.trans (show witness.toSimpleGraphInclusive.Adj 18 11 from by decide +kernel).reachable
  have h12 : witness.toSimpleGraphInclusive.Reachable 0 12 :=
    h18.trans (show witness.toSimpleGraphInclusive.Adj 18 12 from by decide +kernel).reachable
  have h23 : witness.toSimpleGraphInclusive.Reachable 0 23 :=
    h22.trans (show witness.toSimpleGraphInclusive.Adj 22 23 from by decide +kernel).reachable
  have h24 : witness.toSimpleGraphInclusive.Reachable 0 24 :=
    h22.trans (show witness.toSimpleGraphInclusive.Adj 22 24 from by decide +kernel).reachable
  have h2 : witness.toSimpleGraphInclusive.Reachable 0 2 :=
    h9.trans (show witness.toSimpleGraphInclusive.Adj 9 2 from by decide +kernel).reachable
  have h6 : witness.toSimpleGraphInclusive.Reachable 0 6 :=
    h9.trans (show witness.toSimpleGraphInclusive.Adj 9 6 from by decide +kernel).reachable
  have h17 : witness.toSimpleGraphInclusive.Reachable 0 17 :=
    h10.trans (show witness.toSimpleGraphInclusive.Adj 10 17 from by decide +kernel).reachable
  have h21 : witness.toSimpleGraphInclusive.Reachable 0 21 :=
    h10.trans (show witness.toSimpleGraphInclusive.Adj 10 21 from by decide +kernel).reachable
  have h5 : witness.toSimpleGraphInclusive.Reachable 0 5 :=
    h11.trans (show witness.toSimpleGraphInclusive.Adj 11 5 from by decide +kernel).reachable
  have h8 : witness.toSimpleGraphInclusive.Reachable 0 8 :=
    h23.trans (show witness.toSimpleGraphInclusive.Adj 23 8 from by decide +kernel).reachable
  have h13 : witness.toSimpleGraphInclusive.Reachable 0 13 :=
    h23.trans (show witness.toSimpleGraphInclusive.Adj 23 13 from by decide +kernel).reachable
  have h1 : witness.toSimpleGraphInclusive.Reachable 0 1 :=
    h24.trans (show witness.toSimpleGraphInclusive.Adj 24 1 from by decide +kernel).reachable
  have h20 : witness.toSimpleGraphInclusive.Reachable 0 20 :=
    h24.trans (show witness.toSimpleGraphInclusive.Adj 24 20 from by decide +kernel).reachable
  have h4 : witness.toSimpleGraphInclusive.Reachable 0 4 :=
    h2.trans (show witness.toSimpleGraphInclusive.Adj 2 4 from by decide +kernel).reachable
  have h14 : witness.toSimpleGraphInclusive.Reachable 0 14 :=
    h2.trans (show witness.toSimpleGraphInclusive.Adj 2 14 from by decide +kernel).reachable
  have h16 : witness.toSimpleGraphInclusive.Reachable 0 16 :=
    h6.trans (show witness.toSimpleGraphInclusive.Adj 6 16 from by decide +kernel).reachable
  have h15 : witness.toSimpleGraphInclusive.Reachable 0 15 :=
    h17.trans (show witness.toSimpleGraphInclusive.Adj 17 15 from by decide +kernel).reachable
  have h19 : witness.toSimpleGraphInclusive.Reachable 0 19 :=
    h21.trans (show witness.toSimpleGraphInclusive.Adj 21 19 from by decide +kernel).reachable
  have h7 : witness.toSimpleGraphInclusive.Reachable 0 7 :=
    h5.trans (show witness.toSimpleGraphInclusive.Adj 5 7 from by decide +kernel).reachable
  intro v
  fin_cases v <;> assumption

end Certificate

/-- The least arc count of a connected DDMOG on 25 vertices is 38
(Aceska, Lort, Ripperger and Wilcher, Question 1.15 at order 25). -/
theorem connectedArcCounts25_isLeast :
    let count := fun D : Digraph (Fin 25) => edgeCount D
    IsLeast {m : ℕ | ∃ (D : Digraph (Fin 25)) (f : Fin 25 → ℤ),
      Std.Asymm D.Adj ∧ D.toSimpleGraphInclusive.Connected ∧
        IsDDMLabeling D f ∧ count D = m} 38 := by
  dsimp only
  classical
  refine ⟨⟨witness, labels, witness_oriented, witness_connected, witness_ddm, witness_edges⟩, ?_⟩
  rintro m ⟨D, f, hasymm, hconn, hlabel, rfl⟩
  have hdegree (v : Fin 25) : 0 < D.toSimpleGraphInclusive.degree v :=
    (SimpleGraph.degree_pos_iff_exists_adj _ _).mpr (hconn.preconnected.exists_adj_of_nontrivial v)
  have h := (DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount D f hasymm hlabel hdegree).1
  simp only [Fintype.card_fin] at h
  change 38 ≤ edgeCount D
  omega

end D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest25
