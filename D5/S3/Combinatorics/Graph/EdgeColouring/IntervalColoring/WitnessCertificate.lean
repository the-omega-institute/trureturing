/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.List.Nodup]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.exactOptimum15; instance=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.certificateAccepted_edges
   digest: A list checker constructs an interval coloring with a specified edge count. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.
proof_shape and live content
certificate_sound proves the Boolean checker sound over arbitrary supplied lists.
Certificate.toColoring uses the typed pair injection and transports exact spectra and edge count.
The mathematical source is Lin, arXiv:2612.05310v1, §§1–3. The Lean proof is repository-derived.
-/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.Coloring
import Mathlib.Data.List.Nodup

/-! A checked list of ordered, colored edges constructs a coloring with an exact edge count. -/

set_option autoImplicit false

namespace IntervalColoring

structure WitnessEdge where
  u : Nat
  v : Nat
  color : Nat

private def incidentColors (data : List WitnessEdge) (v : Nat) : List Nat :=
  (data.filter fun e => (e.u == v) || (e.v == v)).map WitnessEdge.color

private def interval (data : List WitnessEdge) (starts : List Nat) (v : Nat) : List Nat :=
  List.range' starts[v]! (incidentColors data v).length

/-- The lower-bound certificate checks lists of ordered, colored endpoint pairs. -/
def certificateAccepted (n span count : ℕ) (data : List WitnessEdge) (starts : List Nat) : Bool :=
  data.all (fun e => decide (e.u < e.v ∧ e.v < n ∧ 1 ≤ e.color ∧ e.color ≤ span)) &&
  decide (data.map fun e => (e.u, e.v)).Nodup &&
  (List.range' 1 span).all (fun c => decide (c ∈ data.map WitnessEdge.color)) &&
  (List.range n).all (fun v => decide ((incidentColors data v).Perm (interval data starts v))) &&
  decide (data.length = count)

structure Certificate (n span count : ℕ) (data : List WitnessEdge) (starts : List Nat) : Prop where
  edgeBounds : ∀ e ∈ data, e.u < e.v ∧ e.v < n ∧ 1 ≤ e.color ∧ e.color ≤ span
  simplePairs : (data.map fun e => (e.u, e.v)).Nodup
  allColors : ∀ c : Nat, 1 ≤ c → c ≤ span → c ∈ data.map WitnessEdge.color
  proper : ∀ v : Nat, v < n → (incidentColors data v).Nodup
  contiguous : ∀ v : Nat, v < n → ∀ c : Nat,
    c ∈ incidentColors data v ↔ starts[v]! ≤ c ∧ c < starts[v]! + (incidentColors data v).length
  edgeCount : data.length = count

theorem certificate_sound {n span count : ℕ} (data : List WitnessEdge) (starts : List Nat)
    (accepted : certificateAccepted n span count data starts = true) : Certificate n span count data starts := by
  simp only [certificateAccepted, Bool.and_eq_true, decide_eq_true_eq] at accepted
  rcases accepted with ⟨⟨⟨⟨hBounds, hPairs⟩, hColors⟩, hPerm⟩, hCount⟩
  have incidentPerm (v : Nat) (hv : v < n) :
      (incidentColors data v).Perm (interval data starts v) := by
    simpa only [decide_eq_true_eq] using
      (List.all_eq_true.mp hPerm v (List.mem_range.mpr hv))
  refine ⟨?_, hPairs, ?_, ?_, ?_, hCount⟩
  · intro e he
    simpa only [decide_eq_true_eq] using (List.all_eq_true.mp hBounds e he)
  · intro c hc₁ hc₂
    have hc : c ∈ List.range' 1 span :=
      List.mem_range'_1.mpr ⟨hc₁, by omega⟩
    simpa only [decide_eq_true_eq] using (List.all_eq_true.mp hColors c hc)
  · intro v hv
    exact (incidentPerm v hv).nodup_iff.mpr List.nodup_range'
  · intro v hv c
    exact (incidentPerm v hv).mem_iff.trans List.mem_range'_1

open Finset

variable {n span count : ℕ} {data : List WitnessEdge} {starts : List Nat}

/-- Endpoint bounds type each list member directly as a pair of vertices. -/
private def typedPair (cert : Certificate n span count data starts)
    (e : {e // e ∈ data}) : Pair n :=
  let bounds := cert.edgeBounds e.val e.property
  (⟨e.val.u, bounds.1.trans bounds.2.1⟩, ⟨e.val.v, bounds.2.1⟩)

private theorem typedPair_injective (cert : Certificate n span count data starts) :
    Function.Injective (typedPair cert) := by
  intro e f h
  apply Subtype.ext
  apply List.inj_on_of_nodup_map cert.simplePairs e.property f.property
  exact Prod.ext (congrArg (fun p : Pair n => p.1.val) h)
    (congrArg (fun p : Pair n => p.2.val) h)

private def typedEdges (cert : Certificate n span count data starts) : Finset (Pair n) :=
  (data.attach.map (typedPair cert)).toFinset

private theorem mem_typedEdges (cert : Certificate n span count data starts) (p : Pair n) :
    p ∈ typedEdges cert ↔ ∃ e : {e // e ∈ data}, typedPair cert e = p := by
  simp [typedEdges]

private def typedColor (cert : Certificate n span count data starts) (p : Pair n) : ℕ :=
  ((data.attach.find? fun e => typedPair cert e == p).map (fun e => e.val.color)).getD 0

private theorem typedColor_pair (cert : Certificate n span count data starts)
    (e : {e // e ∈ data}) : typedColor cert (typedPair cert e) = e.val.color := by
  unfold typedColor
  cases hf : data.attach.find? (fun f => typedPair cert f == typedPair cert e) with
  | none =>
    have h := List.find?_eq_none.mp hf e (List.mem_attach _ _)
    simp at h
  | some f =>
    have htest := List.find?_some (p := fun g => typedPair cert g == typedPair cert e) hf
    rw [typedPair_injective cert (beq_iff_eq.mp htest)]
    rfl

private def incident (v : Vertex n) (e : WitnessEdge) : Bool :=
  (e.u == v.val) || (e.v == v.val)

private theorem mem_ends_typedPair (cert : Certificate n span count data starts)
    (v : Vertex n) (e : {e // e ∈ data}) :
    v ∈ ends (typedPair cert e) ↔ incident v e.val = true := by
  simp only [ends, mem_insert, mem_singleton, ← Fin.val_inj, typedPair, incident,
    Bool.or_eq_true, beq_iff_eq, or_congr (eq_comm) (eq_comm)]

private theorem typed_spectrum (cert : Certificate n span count data starts) (v : Vertex n) (t : ℕ) :
    (∃ p ∈ typedEdges cert, typedColor cert p = t ∧ v ∈ ends p) ↔
      t ∈ incidentColors data v.val := by
  change _ ↔ t ∈ (data.filter (incident v)).map WitnessEdge.color
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨p, hp, hc, hv⟩
    obtain ⟨e, rfl⟩ := (mem_typedEdges cert p).mp hp
    exact ⟨e.val, ⟨e.property, (mem_ends_typedPair cert v e).mp hv⟩,
      (typedColor_pair cert e).symm.trans hc⟩
  · rintro ⟨e, ⟨he, hv⟩, hc⟩
    let member : {e // e ∈ data} := ⟨e, he⟩
    exact ⟨typedPair cert member, (mem_typedEdges cert _).mpr ⟨member, rfl⟩,
      (typedColor_pair cert member).trans hc, (mem_ends_typedPair cert v member).mpr hv⟩

/-- Interpret a valid certificate in the same carrier used by the upper bound. -/
def Certificate.toColoring (cert : Certificate n span count data starts) :
    {G : Coloring n span // G.edges.card = count} := by
  refine ⟨{
    edges := typedEdges cert
    color := typedColor cert
    ordered := ?_
    palette := ?_
    proper := ?_
    covers := ?_
    first v := starts[v.val]!
    stop v := starts[v.val]! + (incidentColors data v.val).length
    spectrum v t := (typed_spectrum cert v t).trans (cert.contiguous v.val v.isLt t)
  }, ?_⟩
  · intro p hp
    obtain ⟨e, rfl⟩ := (mem_typedEdges cert p).mp hp
    exact (cert.edgeBounds e.val e.property).1
  · intro p hp
    obtain ⟨e, rfl⟩ := (mem_typedEdges cert p).mp hp
    rw [typedColor_pair cert e]
    exact (cert.edgeBounds e.val e.property).2.2
  · intro p hp q hq v hvp hvq hc
    obtain ⟨e, rfl⟩ := (mem_typedEdges cert p).mp hp
    obtain ⟨f, rfl⟩ := (mem_typedEdges cert q).mp hq
    rw [typedColor_pair cert e, typedColor_pair cert f] at hc
    have hn := cert.proper v.val v.isLt
    change ((data.filter (incident v)).map WitnessEdge.color).Nodup at hn
    have he := List.mem_filter.mpr ⟨e.property, (mem_ends_typedPair cert v e).mp hvp⟩
    have hf := List.mem_filter.mpr ⟨f.property, (mem_ends_typedPair cert v f).mp hvq⟩
    exact congrArg (typedPair cert) (Subtype.ext (List.inj_on_of_nodup_map hn he hf hc))
  · intro t ht ht'
    obtain ⟨e, he, hc⟩ := List.mem_map.mp (cert.allColors t ht ht')
    let member : {e // e ∈ data} := ⟨e, he⟩
    exact ⟨typedPair cert member, (mem_typedEdges cert _).mpr ⟨member, rfl⟩,
      (typedColor_pair cert member).trans hc⟩
  · have hn := (List.nodup_attach.mpr (List.Nodup.of_map _ cert.simplePairs)).map
      (typedPair_injective cert)
    change (typedEdges cert).card = count
    rw [typedEdges, List.toFinset_card_of_nodup hn, List.length_map, List.length_attach,
      cert.edgeCount]

end IntervalColoring
