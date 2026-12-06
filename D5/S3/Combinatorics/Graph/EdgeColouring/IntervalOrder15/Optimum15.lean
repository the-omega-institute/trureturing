/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The greatest attainable span of an order-15 interval edge coloring is 23. -/

/-
admission_basis: open-problem-resolution
Direct frozen dependencies: none.
proof_shape and live content
witness23_edge_count: content, by the certified list and typed pair-injection proof.
exactOptimum15: content, by construction of an attaining coloring and the event-window obstruction.
The order-15 case is named by Lin, arXiv:2612.05310v1, §11, p. 31 (trureturing #40692).
-/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder15.Events15
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder15.Witness15

/-! Attainment and the universal upper bound for the order-15 maximum span. -/

set_option autoImplicit false

namespace IntervalOrder15
open Finset

private abbrev RawEdge := LinOrder15.Edge
private abbrev rawEdges := LinOrder15.edges

private theorem rawCertificate : LinOrder15.Certificate rawEdges :=
  LinOrder15.certificate_sound rawEdges LinOrder15.lowerEndpoint LinOrder15.certificateAccepted_edges


private def witnessPair (e : RawEdge) : Pair :=
  (⟨e.u % 15, Nat.mod_lt _ (by decide)⟩, ⟨e.v % 15, Nat.mod_lt _ (by decide)⟩)

private lemma witnessPair_vals (e : RawEdge) (he : e ∈ rawEdges) :
    (witnessPair e).1.val = e.u ∧ (witnessPair e).2.val = e.v := by
  have h := rawCertificate.edgeBounds e he
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h.2.1⟩

private lemma witnessPair_unique (e : RawEdge) (he : e ∈ rawEdges) (f : RawEdge)
    (hf : f ∈ rawEdges) (h : witnessPair e = witnessPair f) : e = f := by
  have he' := witnessPair_vals e he
  have hf' := witnessPair_vals f hf
  apply List.inj_on_of_nodup_map rawCertificate.simplePairs he hf
  exact Prod.ext (by simpa only [he'.1, hf'.1] using congrArg (fun p : Pair => p.1.val) h)
    (by simpa only [he'.2, hf'.2] using congrArg (fun p : Pair => p.2.val) h)

private def witnessEdges : Finset Pair := (rawEdges.map witnessPair).toFinset

private def witnessColor (p : Pair) : ℕ :=
  ((rawEdges.find? fun e => witnessPair e == p).map LinOrder15.Edge.color).getD 0

private lemma mem_witnessEdges (p : Pair) :
    p ∈ witnessEdges ↔ ∃ e ∈ rawEdges, witnessPair e = p := by
  simp [witnessEdges]

private lemma witnessColor_pair (e : RawEdge) (he : e ∈ rawEdges) :
    witnessColor (witnessPair e) = e.color := by
  unfold witnessColor
  cases hf : rawEdges.find? (fun f => witnessPair f == witnessPair e) with
  | none =>
    have h := List.find?_eq_none.mp hf e he
    simp at h
  | some f =>
    have htest : (witnessPair f == witnessPair e) = true :=
      List.find?_some (p := fun g => witnessPair g == witnessPair e) hf
    have heq : witnessPair f = witnessPair e := beq_iff_eq.mp htest
    have hmem : f ∈ rawEdges := List.mem_of_find?_eq_some hf
    rw [witnessPair_unique f hmem e he heq]
    rfl

private def rawIncident (v : Vertex) (e : RawEdge) : Bool := (e.u == v.val) || (e.v == v.val)

private lemma mem_ends_witnessPair (v : Vertex) (e : RawEdge) (he : e ∈ rawEdges) :
    v ∈ ends (witnessPair e) ↔ rawIncident v e = true := by
  have h := witnessPair_vals e he
  simp only [ends, mem_insert, mem_singleton, ← Fin.val_inj, h.1, h.2, rawIncident,
    Bool.or_eq_true, beq_iff_eq, or_congr (eq_comm) (eq_comm)]

private theorem witness_spectrum (v : Vertex) (t : ℕ) :
    (∃ p ∈ witnessEdges, witnessColor p = t ∧ v ∈ ends p) ↔
      t ∈ LinOrder15.incidentColors rawEdges v.val := by
  change _ ↔ t ∈ (rawEdges.filter (rawIncident v)).map LinOrder15.Edge.color
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨p, hp, hc, hv⟩
    obtain ⟨e, he, rfl⟩ := (mem_witnessEdges p).mp hp
    exact ⟨e, ⟨he, (mem_ends_witnessPair v e he).mp hv⟩, (witnessColor_pair e he).symm.trans hc⟩
  · rintro ⟨e, ⟨he, hv⟩, hc⟩
    exact ⟨witnessPair e, (mem_witnessEdges _).mpr ⟨e, he, rfl⟩,
      (witnessColor_pair e he).trans hc, (mem_ends_witnessPair v e he).mpr hv⟩

private noncomputable def witnessStart (v : Vertex) : ℕ :=
  Classical.choose (rawCertificate.contiguous v.val v.isLt)

private noncomputable def witnessLength (v : Vertex) : ℕ :=
  Classical.choose (Classical.choose_spec (rawCertificate.contiguous v.val v.isLt))

/-- The registered 92-edge certificate, interpreted in the upper bound's coloring type. -/
noncomputable def witness23 : Coloring 23 where
  edges := witnessEdges
  color := witnessColor
  ordered p hp := by
    obtain ⟨e, he, rfl⟩ := (mem_witnessEdges p).mp hp
    have hv := witnessPair_vals e he
    exact (show (witnessPair e).1.val < (witnessPair e).2.val by
      rw [hv.1, hv.2]
      exact (rawCertificate.edgeBounds e he).1)
  palette p hp := by
    obtain ⟨e, he, rfl⟩ := (mem_witnessEdges p).mp hp
    rw [witnessColor_pair e he]
    exact (rawCertificate.edgeBounds e he).2.2
  proper p hp q hq v hvp hvq h := by
    obtain ⟨e, he, rfl⟩ := (mem_witnessEdges p).mp hp
    obtain ⟨f, hf, rfl⟩ := (mem_witnessEdges q).mp hq
    rw [witnessColor_pair e he, witnessColor_pair f hf] at h
    have hn := rawCertificate.proper v.val v.isLt
    change ((rawEdges.filter (rawIncident v)).map LinOrder15.Edge.color).Nodup at hn
    have hp' := List.mem_filter.mpr ⟨he, (mem_ends_witnessPair v e he).mp hvp⟩
    have hq' := List.mem_filter.mpr ⟨hf, (mem_ends_witnessPair v f hf).mp hvq⟩
    exact congrArg witnessPair (List.inj_on_of_nodup_map hn hp' hq' h)
  covers t ht ht' := by
    obtain ⟨e, he, hc⟩ := List.mem_map.mp (rawCertificate.allColors t ht ht')
    exact ⟨witnessPair e, (mem_witnessEdges _).mpr ⟨e, he, rfl⟩, (witnessColor_pair e he).trans hc⟩
  first := witnessStart
  stop v := witnessStart v + witnessLength v
  spectrum v t := (witness_spectrum v t).trans
    (Classical.choose_spec (Classical.choose_spec (rawCertificate.contiguous v.val v.isLt)) t)

theorem witness23_edge_count : witness23.edges.card = 92 := by
  have hn := (List.Nodup.of_map _ rawCertificate.simplePairs).map_on witnessPair_unique
  change ((rawEdges.map witnessPair).toFinset).card = 92
  rw [List.toFinset_card_of_nodup hn, List.length_map, rawCertificate.edgeCount]

/-- The largest interval edge-coloring span of any simple graph on fifteen vertices is 23. -/
theorem exactOptimum15 : IsGreatest {span : ℕ | Nonempty (Coloring span)} 23 := by
  refine ⟨⟨witness23⟩, ?_⟩
  rintro span ⟨G⟩
  exact span_le23 G

end IntervalOrder15
