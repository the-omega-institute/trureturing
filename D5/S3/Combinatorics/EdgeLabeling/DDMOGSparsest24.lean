/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.connectedArcCounts24_isLeast; premises=D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount
   digest: The minimum arc count of a connected DDMOG on twenty-four vertices is 36. -/

/-
three_mul_card_le_two_mul_edgeCount:
  proof_shape: content (weighted balance, local minimum degree, and handshaking).
  escape_witness: three_le_degree, the local degree obstruction from balanced injective labels.
  consumer: connectedArcCounts24_isLeast uses the lower bound.

connectedArcCounts24_isLeast:
  proof_shape: content (general degree bound and finite attainment certificate).
  escape_witness: none.
  admission_basis: open-problem-resolution (#39745, Proved at order 24).

Direct frozen dependency for both public theorems:
  D5/S3/Combinatorics/EdgeLabeling/AceskaLortRippergerSparsest14
  statement_id: sha256:e58a3652319c7dd859df09fcf7f0e677507ccc27cd3416c997c98bdd6a410bcf
-/

import D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Connected DDMOGs of order 24

The order-24 case of Question 1.15 of Aceska, Lort, Ripperger and Wilcher
(arXiv:2611.10196v1). The degree-sum part of Lemma 3.1 supplies the lower bound.
A connected orientation with 36 arcs attains the bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24

open scoped BigOperators
open Finset AceskaLortRippergerSparsest14

variable {V : Type} [Fintype V]

/-- Each arc contributes opposite products of its endpoint labels. -/
private theorem weighted_balance (D : Digraph V) (f : V → ℤ) :
    (∑ v, f v * weight D f v) = 0 := by
  classical
  simp only [weight, Set.mem_ofPred_eq, mul_sub, mul_sum, sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  split <;> simp [mul_comm]

/-- Positive labels on a nonempty digraph force a common DDM weight to vanish. -/
private theorem weight_eq_zero {D : Digraph V} {f : V → ℤ}
    (hlabel : IsDDMLabeling D f) (v : V) : weight D f v = 0 := by
  let : Nonempty V := ⟨v⟩
  obtain ⟨hf, k, hk⟩ := hlabel
  have hsum : 0 < ∑ u, f u := by
    refine sum_pos (fun u _ => ?_) univ_nonempty
    have hu := (hf.mapsTo (Set.mem_univ u)).1
    omega
  have hzero := weighted_balance D f
  simp only [hk, ← sum_mul] at hzero
  rcases mul_eq_zero.mp hzero with h | h
  · exact (ne_of_gt hsum h).elim
  · exact (hk v).trans h

omit [Fintype V] in
private theorem underlying_adj_iff {D : Digraph V} (hasymm : Std.Asymm D.Adj) (u v : V) :
    D.toSimpleGraphInclusive.Adj u v ↔ D.Adj u v ∨ D.Adj v u := by
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h | h <;> exact (asymm_def.mp hasymm h) h

open Classical in
/-- At a vertex of positive degree, balance and positive injective labels require
at least three distinct neighbors. -/
private theorem three_le_degree {D : Digraph V} {f : V → ℤ}
    (hasymm : Std.Asymm D.Adj) (hpos : ∀ v, 0 < f v) (hinj : Function.Injective f)
    (v : V) (hdegree : 0 < D.toSimpleGraphInclusive.degree v)
    (hzero : weight D f v = 0) :
    3 ≤ D.toSimpleGraphInclusive.degree v := by
  let incoming := univ.filter fun u => D.Adj u v
  let outgoing := univ.filter fun u => D.Adj v u
  have hdisj : Disjoint incoming outgoing := by
    refine disjoint_left.mpr fun u hi ho => ?_
    exact (asymm_def.mp hasymm (mem_filter.mp hi).2) (mem_filter.mp ho).2
  have hneighbors : D.toSimpleGraphInclusive.neighborFinset v = incoming ∪ outgoing := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, mem_union, incoming, outgoing, mem_filter,
      mem_univ, true_and, underlying_adj_iff hasymm, or_comm]
  have hcard : D.toSimpleGraphInclusive.degree v = incoming.card + outgoing.card := by
    rw [SimpleGraph.degree, hneighbors, card_union_of_disjoint hdisj]
  have hbalance : (∑ u ∈ incoming, f u) = ∑ u ∈ outgoing, f u := by
    simpa only [weight, Set.mem_ofPred_eq, incoming, outgoing, sum_filter, sub_eq_zero]
      using hzero
  have sum_pos_iff (s : Finset V) : (0 < ∑ u ∈ s, f u) ↔ s.Nonempty := by
    refine ⟨fun h => ?_, fun hn => sum_pos (fun u _ => hpos u) hn⟩
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn] at h
  have both_nonempty : incoming.Nonempty ∧ outgoing.Nonempty := by
    have hiff : incoming.Nonempty ↔ outgoing.Nonempty := by
      rw [← sum_pos_iff incoming, ← sum_pos_iff outgoing, hbalance]
    have hsome : (incoming ∪ outgoing).Nonempty := by
      rw [← hneighbors, ← card_pos]
      exact hdegree
    rcases union_nonempty.mp hsome with hi | ho
    · exact ⟨hi, hiff.mp hi⟩
    · exact ⟨hiff.mpr ho, ho⟩
  have hi := card_pos.mpr both_nonempty.1
  have ho := card_pos.mpr both_nonempty.2
  by_contra hsmall
  obtain ⟨a, ha⟩ := card_eq_one.mp (show incoming.card = 1 by omega)
  obtain ⟨b, hb⟩ := card_eq_one.mp (show outgoing.card = 1 by omega)
  have hab : f a = f b := by simpa [ha, hb] using hbalance
  have : a = b := hinj hab
  subst b
  have hain : a ∈ incoming := by simp [ha]
  have haout : a ∈ outgoing := by simp [hb]
  exact disjoint_left.mp hdisj hain haout

open Classical in
/-- Forgetting the orientation sends each arc bijectively to an underlying edge. -/
private theorem edgeCount_eq_card_edgeFinset (D : Digraph V) (hasymm : Std.Asymm D.Adj) :
    edgeCount D = D.toSimpleGraphInclusive.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset_card, edgeCount]
  let forget : {e : V × V // D.Adj e.1 e.2} → D.toSimpleGraphInclusive.edgeSet :=
    fun e => ⟨s(e.val.1, e.val.2), (SimpleGraph.mem_edgeSet _).mpr
      ((underlying_adj_iff hasymm _ _).mpr (Or.inl e.property))⟩
  apply Fintype.card_of_bijective
  change Function.Bijective forget
  constructor
  · rintro ⟨⟨u, v⟩, huv⟩ ⟨⟨x, y⟩, hxy⟩ h
    have hp : s(u, v) = s(x, y) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ((asymm_def.mp hasymm huv) hxy).elim
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u v =>
      rcases (underlying_adj_iff hasymm _ _).mp ((SimpleGraph.mem_edgeSet _).mp he) with h | h
      · exact ⟨⟨(u, v), h⟩, rfl⟩
      · exact ⟨⟨(v, u), h⟩, Subtype.ext Sym2.eq_swap⟩

open Classical in
private theorem min_degree_no_isolates {D : Digraph V} {f : V → ℤ}
    (hasymm : Std.Asymm D.Adj) (hlabel : IsDDMLabeling D f)
    (hdegree : ∀ v, 0 < D.toSimpleGraphInclusive.degree v) (v : V) :
    3 ≤ D.toSimpleGraphInclusive.degree v := by
  apply three_le_degree hasymm _ _ v (hdegree v) (weight_eq_zero hlabel v)
  · intro u
    have hu := (hlabel.1.mapsTo (Set.mem_univ u)).1
    omega
  · intro u w huw
    exact hlabel.1.injOn (Set.mem_univ u) (Set.mem_univ w) huw

open Classical in
/-- In a DDMOG with no isolated vertices, twice the arc count is at least three times the
order, with equality exactly when the underlying graph is cubic. -/
theorem three_mul_card_le_two_mul_edgeCount (D : Digraph V) (f : V → ℤ)
    (hasymm : Std.Asymm D.Adj) (hlabel : IsDDMLabeling D f)
    (hdegree : ∀ v, 0 < D.toSimpleGraphInclusive.degree v) :
    let m := edgeCount D
    3 * Fintype.card V ≤ 2 * m ∧
      (3 * Fintype.card V = 2 * m ↔ D.toSimpleGraphInclusive.IsRegularOfDegree 3) := by
  dsimp only
  have hmin (v : V) := min_degree_no_isolates hasymm hlabel hdegree v
  have hsum : (∑ v, D.toSimpleGraphInclusive.degree v) = 2 * edgeCount D := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, edgeCount_eq_card_edgeFinset D hasymm]
  have hconst : (∑ _v : V, (3 : ℕ)) = 3 * Fintype.card V := by simp [Nat.mul_comm]
  rw [← hconst, ← hsum]
  refine ⟨sum_le_sum (fun v _ => hmin v), ?_⟩
  rw [sum_eq_sum_iff_of_le (fun v _ => hmin v)]
  unfold SimpleGraph.IsRegularOfDegree
  simp only [mem_univ, forall_true_left, eq_comm]

section Certificate

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def arcs : Finset (Fin 24 × Fin 24) :=
  {(0, 9), (7, 0), (7, 5), (5, 19), (6, 7), (6, 14),
   (11, 5), (11, 14), (14, 18), (18, 23), (8, 2), (8, 18),
   (20, 4), (20, 11), (4, 2), (4, 17), (2, 13), (16, 1),
   (16, 20), (1, 0), (1, 15), (17, 15), (15, 19), (19, 21),
   (13, 12), (9, 13), (10, 3), (10, 17), (3, 23), (12, 3),
   (12, 9), (21, 8), (21, 10), (22, 6), (22, 16), (23, 22)}

private def witness : Digraph (Fin 24) := ⟨fun u v => (u,v) ∈ arcs⟩

private def labels (v : Fin 24) : ℤ := (v.val : ℤ) + 1

private instance witness_adj_decidable : DecidableRel witness.Adj :=
  inferInstanceAs (DecidableRel (fun u v : Fin 24 => (u,v) ∈ arcs))

private instance underlying_adj_decidable : DecidableRel witness.toSimpleGraphInclusive.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel witness.Adj).Adj)

private theorem witness_oriented : Std.Asymm witness.Adj := by
  apply asymm_def.mpr
  decide +kernel

private theorem labels_consecutive : IsConsecutiveLabeling labels := by
  let shift : ℕ ↪ ℤ := Nat.castEmbedding.trans (addLeftEmbedding 1)
  let shiftedFin : Fin 24 ↪ ℤ := Fin.valEmbedding.trans shift
  have image_eq : shiftedFin '' Set.univ = Set.Icc (1 : ℤ) (↑(24 : ℕ)) := by
    rw [← Finset.coe_univ, ← Finset.coe_map, ← Finset.coe_Icc,
      show shiftedFin = Fin.valEmbedding.trans shift from rfl, ← Finset.map_map,
      Fin.map_valEmbedding_univ, Nat.Iio_eq_range, Int.Icc_eq_finset_map,
      add_sub_cancel_right, Int.toNat_natCast]
  have labels_eq : (shiftedFin : Fin 24 → ℤ) = labels := by
    funext v
    change (1 : ℤ) + (v.val : ℤ) = (v.val : ℤ) + 1
    exact add_comm _ _
  have bijective := shiftedFin.injective.bijOn_image (s := Set.univ)
  rw [image_eq, labels_eq] at bijective
  simpa only [IsConsecutiveLabeling, Fintype.card_fin] using bijective

private theorem witness_weights : ∀ x : Fin 24, weight witness labels x = 0 := by
  intro x
  fin_cases x <;>
    norm_num [weight, witness, arcs, labels, Fin.sum_univ_succ]

private theorem witness_ddm : IsDDMLabeling witness labels := by
  exact ⟨labels_consecutive, 0, witness_weights⟩

private theorem witness_edges : edgeCount witness = 36 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  decide +kernel

private theorem witness_connected : witness.toSimpleGraphInclusive.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨0, ?_⟩
  have h0 : witness.toSimpleGraphInclusive.Reachable 0 0 := SimpleGraph.Reachable.refl _
  have h9 : witness.toSimpleGraphInclusive.Reachable 0 9 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 9 from by decide +kernel).reachable
  have h7 : witness.toSimpleGraphInclusive.Reachable 0 7 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 7 from by decide +kernel).reachable
  have h1 : witness.toSimpleGraphInclusive.Reachable 0 1 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 1 from by decide +kernel).reachable
  have h13 : witness.toSimpleGraphInclusive.Reachable 0 13 :=
    h9.trans (show witness.toSimpleGraphInclusive.Adj 9 13 from by decide +kernel).reachable
  have h12 : witness.toSimpleGraphInclusive.Reachable 0 12 :=
    h9.trans (show witness.toSimpleGraphInclusive.Adj 9 12 from by decide +kernel).reachable
  have h5 : witness.toSimpleGraphInclusive.Reachable 0 5 :=
    h7.trans (show witness.toSimpleGraphInclusive.Adj 7 5 from by decide +kernel).reachable
  have h6 : witness.toSimpleGraphInclusive.Reachable 0 6 :=
    h7.trans (show witness.toSimpleGraphInclusive.Adj 7 6 from by decide +kernel).reachable
  have h16 : witness.toSimpleGraphInclusive.Reachable 0 16 :=
    h1.trans (show witness.toSimpleGraphInclusive.Adj 1 16 from by decide +kernel).reachable
  have h15 : witness.toSimpleGraphInclusive.Reachable 0 15 :=
    h1.trans (show witness.toSimpleGraphInclusive.Adj 1 15 from by decide +kernel).reachable
  have h2 : witness.toSimpleGraphInclusive.Reachable 0 2 :=
    h13.trans (show witness.toSimpleGraphInclusive.Adj 13 2 from by decide +kernel).reachable
  have h3 : witness.toSimpleGraphInclusive.Reachable 0 3 :=
    h12.trans (show witness.toSimpleGraphInclusive.Adj 12 3 from by decide +kernel).reachable
  have h19 : witness.toSimpleGraphInclusive.Reachable 0 19 :=
    h5.trans (show witness.toSimpleGraphInclusive.Adj 5 19 from by decide +kernel).reachable
  have h11 : witness.toSimpleGraphInclusive.Reachable 0 11 :=
    h5.trans (show witness.toSimpleGraphInclusive.Adj 5 11 from by decide +kernel).reachable
  have h14 : witness.toSimpleGraphInclusive.Reachable 0 14 :=
    h6.trans (show witness.toSimpleGraphInclusive.Adj 6 14 from by decide +kernel).reachable
  have h22 : witness.toSimpleGraphInclusive.Reachable 0 22 :=
    h6.trans (show witness.toSimpleGraphInclusive.Adj 6 22 from by decide +kernel).reachable
  have h20 : witness.toSimpleGraphInclusive.Reachable 0 20 :=
    h16.trans (show witness.toSimpleGraphInclusive.Adj 16 20 from by decide +kernel).reachable
  have h17 : witness.toSimpleGraphInclusive.Reachable 0 17 :=
    h15.trans (show witness.toSimpleGraphInclusive.Adj 15 17 from by decide +kernel).reachable
  have h8 : witness.toSimpleGraphInclusive.Reachable 0 8 :=
    h2.trans (show witness.toSimpleGraphInclusive.Adj 2 8 from by decide +kernel).reachable
  have h4 : witness.toSimpleGraphInclusive.Reachable 0 4 :=
    h2.trans (show witness.toSimpleGraphInclusive.Adj 2 4 from by decide +kernel).reachable
  have h10 : witness.toSimpleGraphInclusive.Reachable 0 10 :=
    h3.trans (show witness.toSimpleGraphInclusive.Adj 3 10 from by decide +kernel).reachable
  have h23 : witness.toSimpleGraphInclusive.Reachable 0 23 :=
    h3.trans (show witness.toSimpleGraphInclusive.Adj 3 23 from by decide +kernel).reachable
  have h21 : witness.toSimpleGraphInclusive.Reachable 0 21 :=
    h19.trans (show witness.toSimpleGraphInclusive.Adj 19 21 from by decide +kernel).reachable
  have h18 : witness.toSimpleGraphInclusive.Reachable 0 18 :=
    h14.trans (show witness.toSimpleGraphInclusive.Adj 14 18 from by decide +kernel).reachable
  intro v
  fin_cases v <;> assumption

end Certificate

/-- The least arc count of a connected DDMOG on 24 vertices is 36
(Aceska, Lort, Ripperger and Wilcher, Question 1.15 at order 24). -/
theorem connectedArcCounts24_isLeast :
    let count := fun D : Digraph (Fin 24) => edgeCount D
    IsLeast {m : ℕ | ∃ (D : Digraph (Fin 24)) (f : Fin 24 → ℤ),
      Std.Asymm D.Adj ∧ D.toSimpleGraphInclusive.Connected ∧
        IsDDMLabeling D f ∧ count D = m} 36 := by
  dsimp only
  classical
  refine ⟨⟨witness, labels, witness_oriented, witness_connected, witness_ddm, witness_edges⟩, ?_⟩
  rintro m ⟨D, f, hasymm, hconn, hlabel, rfl⟩
  have hdegree (v : Fin 24) : 0 < D.toSimpleGraphInclusive.degree v :=
    (SimpleGraph.degree_pos_iff_exists_adj _ _).mpr (hconn.preconnected.exists_adj_of_nontrivial v)
  have h := (three_mul_card_le_two_mul_edgeCount D f hasymm hlabel hdegree).1
  simp only [Fintype.card_fin] at h
  change 36 ≤ edgeCount D
  omega

end D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
