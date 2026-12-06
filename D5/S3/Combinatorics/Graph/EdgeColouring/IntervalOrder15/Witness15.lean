/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.exactOptimum15; instance=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.certificateAccepted_edges
   digest: The concrete span-23 edge list has checked bounds and interval spectra. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.
proof_shape and live content
certificate_sound: content, by passing from Boolean range and permutation checks
to endpoint bounds, palette coverage and full interval spectra for a supplied list.
certificateAccepted_edges: content, the concrete kernel-checked input used by Optimum15.
-/

/-! The edge list and soundness proof for the order-15 span-23 witness. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace LinOrder15

structure Edge where
  u : Nat
  v : Nat
  color : Nat

def edges : List Edge :=
  [
    ⟨0, 1, 1⟩, ⟨0, 2, 2⟩, ⟨0, 3, 3⟩, ⟨0, 4, 4⟩,
    ⟨0, 5, 11⟩, ⟨0, 6, 6⟩, ⟨0, 7, 5⟩, ⟨0, 8, 8⟩,
    ⟨0, 9, 7⟩, ⟨0, 10, 9⟩, ⟨0, 11, 10⟩, ⟨0, 12, 13⟩,
    ⟨0, 13, 12⟩, ⟨1, 2, 3⟩, ⟨1, 3, 2⟩, ⟨1, 4, 5⟩,
    ⟨1, 5, 4⟩, ⟨1, 6, 7⟩, ⟨1, 7, 6⟩, ⟨1, 8, 9⟩,
    ⟨1, 9, 8⟩, ⟨1, 10, 10⟩, ⟨1, 11, 11⟩, ⟨1, 12, 12⟩,
    ⟨1, 13, 13⟩, ⟨2, 3, 4⟩, ⟨2, 4, 6⟩, ⟨2, 5, 5⟩,
    ⟨2, 6, 8⟩, ⟨2, 7, 9⟩, ⟨2, 8, 7⟩, ⟨2, 9, 13⟩,
    ⟨2, 10, 11⟩, ⟨2, 11, 12⟩, ⟨2, 12, 10⟩, ⟨2, 13, 14⟩,
    ⟨3, 4, 7⟩, ⟨3, 5, 6⟩, ⟨3, 6, 5⟩, ⟨3, 7, 8⟩,
    ⟨3, 8, 10⟩, ⟨3, 9, 9⟩, ⟨3, 10, 12⟩, ⟨3, 11, 13⟩,
    ⟨3, 12, 14⟩, ⟨3, 13, 11⟩, ⟨4, 5, 8⟩, ⟨4, 6, 9⟩,
    ⟨4, 7, 10⟩, ⟨4, 8, 11⟩, ⟨4, 9, 12⟩, ⟨4, 10, 13⟩,
    ⟨4, 11, 14⟩, ⟨4, 13, 15⟩, ⟨5, 6, 13⟩, ⟨5, 7, 7⟩,
    ⟨5, 8, 12⟩, ⟨5, 9, 14⟩, ⟨5, 10, 15⟩, ⟨5, 11, 9⟩,
    ⟨5, 13, 10⟩, ⟨6, 7, 12⟩, ⟨6, 8, 14⟩, ⟨6, 9, 10⟩,
    ⟨6, 10, 17⟩, ⟨6, 11, 15⟩, ⟨6, 12, 11⟩, ⟨6, 13, 16⟩,
    ⟨7, 8, 13⟩, ⟨7, 9, 11⟩, ⟨7, 10, 14⟩, ⟨7, 11, 16⟩,
    ⟨7, 12, 15⟩, ⟨7, 13, 17⟩, ⟨8, 9, 15⟩, ⟨8, 10, 18⟩,
    ⟨8, 11, 17⟩, ⟨8, 12, 16⟩, ⟨8, 13, 19⟩, ⟨9, 10, 16⟩,
    ⟨9, 11, 19⟩, ⟨9, 12, 17⟩, ⟨9, 13, 18⟩, ⟨10, 11, 20⟩,
    ⟨10, 12, 19⟩, ⟨10, 13, 22⟩, ⟨10, 14, 21⟩, ⟨11, 12, 18⟩,
    ⟨11, 13, 21⟩, ⟨11, 14, 22⟩, ⟨12, 13, 20⟩, ⟨13, 14, 23⟩
  ]

def incidentColors (data : List Edge) (v : Nat) : List Nat :=
  (data.filter fun e => (e.u == v) || (e.v == v)).map Edge.color

def lowerEndpoint : List Nat :=
  [1, 1, 2, 2, 4, 4, 5, 5, 7, 7, 9, 9, 10, 10, 21]

private def interval (data : List Edge) (starts : List Nat) (v : Nat) : List Nat :=
  List.range' starts[v]! (incidentColors data v).length

/-- The lower-bound certificate checks lists of ordered, colored endpoint pairs. -/
def certificateAccepted (data : List Edge) (starts : List Nat) : Bool :=
  data.all (fun e => decide (e.u < e.v ∧ e.v < 15 ∧ 1 ≤ e.color ∧ e.color ≤ 23)) &&
  decide (data.map fun e => (e.u, e.v)).Nodup &&
  (List.range' 1 23).all (fun c => decide (c ∈ data.map Edge.color)) &&
  (List.range 15).all (fun v => decide ((incidentColors data v).Perm (interval data starts v))) &&
  decide (data.length = 92)

structure Certificate (data : List Edge) : Prop where
  edgeBounds : ∀ e ∈ data, e.u < e.v ∧ e.v < 15 ∧ 1 ≤ e.color ∧ e.color ≤ 23
  simplePairs : (data.map fun e => (e.u, e.v)).Nodup
  allColors : ∀ c : Nat, 1 ≤ c → c ≤ 23 → c ∈ data.map Edge.color
  proper : ∀ v : Nat, v < 15 → (incidentColors data v).Nodup
  contiguous : ∀ v : Nat, v < 15 → ∃ first length : Nat, ∀ c : Nat,
    c ∈ incidentColors data v ↔ first ≤ c ∧ c < first + length
  edgeCount : data.length = 92

theorem certificate_sound (data : List Edge) (starts : List Nat)
    (accepted : certificateAccepted data starts = true) : Certificate data := by
  simp only [certificateAccepted, Bool.and_eq_true, decide_eq_true_eq] at accepted
  rcases accepted with ⟨⟨⟨⟨hBounds, hPairs⟩, hColors⟩, hPerm⟩, hCount⟩
  have incidentPerm (v : Nat) (hv : v < 15) :
      (incidentColors data v).Perm (interval data starts v) := by
    simpa only [decide_eq_true_eq] using
      (List.all_eq_true.mp hPerm v (List.mem_range.mpr hv))
  refine ⟨?_, hPairs, ?_, ?_, ?_, hCount⟩
  · intro e he
    simpa only [decide_eq_true_eq] using (List.all_eq_true.mp hBounds e he)
  · intro c hc₁ hc₂
    have hc : c ∈ List.range' 1 23 :=
      List.mem_range'_1.mpr ⟨hc₁, Nat.lt_succ_of_le hc₂⟩
    simpa only [decide_eq_true_eq] using (List.all_eq_true.mp hColors c hc)
  · intro v hv
    exact (incidentPerm v hv).nodup_iff.mpr List.nodup_range'
  · intro v hv
    refine ⟨starts[v]!, (incidentColors data v).length, fun c => ?_⟩
    exact (incidentPerm v hv).mem_iff.trans List.mem_range'_1

theorem certificateAccepted_edges : certificateAccepted edges lowerEndpoint = true := by decide

end LinOrder15
