/- GID: D5/S3/Combinatorics/Graph/HoffmanLondon/PathFour
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HoffmanLondon/PathFour
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Maps to the four-vertex path count orientations and independent sets. -/

module

public import D5.S3.Combinatorics.Graph.HoffmanLondon.HomCounts
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HoffmanLondon

open SimpleGraph

private def side (v : Fin 4) : Bool := decide (v.val % 2 = 1)
private def endpoint (v : Fin 4) : Bool := decide (v.val = 0 ∨ v.val = 3)

private def vertex : Bool → Bool → Fin 4
  | false, true => 0
  | true, false => 1
  | false, false => 2
  | true, true => 3

private theorem side_vertex : ∀ a b, side (vertex a b) = a := by decide
private theorem endpoint_vertex : ∀ a b, endpoint (vertex a b) = b := by decide
private theorem vertex_side_endpoint : ∀ v, vertex (side v) (endpoint v) = v := by decide
private theorem edge_iff : ∀ v w : Fin 4,
    (pathGraph 4).Adj v w ↔ side v ≠ side w ∧ ¬ (endpoint v = true ∧ endpoint w = true) := by
  decide

private theorem orientation {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    (c d : V → Bool) (h : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v ∧ d u ≠ d v)
    (r v : V) : (c v == d v) = (c r == d r) := by
  obtain ⟨p⟩ := hc v r
  induction p with
  | nil => rfl
  | @cons a b _ hab _ ih =>
    have h' := h hab
    have e : (c a == d a) = (c b == d b) := by
      cases ca : c a <;> cases cb : c b <;> cases da : d a <;> cases db : d b <;>
        simp_all
    exact e.trans ih

/-- Maps to the four-vertex path choose an orientation and an independent
set of vertices mapped to the endpoints. -/
theorem homCount_pathFour {V : Type*} [Finite V] (G : SimpleGraph V)
    (hc : G.Connected) (hb : G.IsBipartite) :
    homCount G (pathGraph 4) = 2 * Nat.card {s : Set V // G.IsIndepSet s} := by
  classical
  obtain ⟨r⟩ := hc.nonempty
  obtain ⟨c'⟩ := hb
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c'
  have hc' {u v : V} (h : G.Adj u v) : c u ≠ c v := c.valid h
  let oriented (b : Bool) (v : V) := if b then c v else !(c v)
  have sides (b : Bool) {u v : V} (h : G.Adj u v) : oriented b u ≠ oriented b v := by
    cases b <;> simpa [oriented] using hc' h
  let encode (f : G →g pathGraph 4) : Bool × {s : Set V // G.IsIndepSet s} :=
    ((side (f r) == c r),
     ⟨{v | endpoint (f v) = true}, fun u hu v hv _ h =>
       ((edge_iff _ _).mp (f.map_adj h)).2 ⟨hu, hv⟩⟩)
  let decode (q : Bool × {s : Set V // G.IsIndepSet s}) : G →g pathGraph 4 :=
    ⟨fun v => vertex (oriented q.1 v) (decide (v ∈ q.2.val)), fun {u v} h => by
      apply (edge_iff _ _).mpr
      simp only [side_vertex, endpoint_vertex, decide_eq_true_eq]
      exact ⟨sides q.1 h, fun ⟨hu, hv⟩ => q.2.property hu hv h.ne h⟩⟩
  have left (f : G →g pathGraph 4) : decode (encode f) = f := by
    apply RelHom.ext
    intro v
    have e := orientation hc (fun u => side (f u)) (fun u => c u)
      (fun {_ _} h => ⟨((edge_iff _ _).mp (f.map_adj h)).1, hc' h⟩) r v
    have ev : oriented (encode f).1 v = side (f v) := by
      change (if (side (f r) == c r) then c v else !(c v)) = side (f v)
      rw [← e]
      cases side (f v) <;> cases c v <;> rfl
    dsimp [decode]
    rw [ev]
    have ed : (@decide (v ∈ (encode f).2.val) (Classical.propDecidable _)) =
        endpoint (f v) := by
      change (@decide (endpoint (f v) = true) (Classical.propDecidable _)) = _
      generalize endpoint (f v) = b
      cases b <;> simp
    rw [ed, vertex_side_endpoint]
  have right (q : Bool × {s : Set V // G.IsIndepSet s}) : encode (decode q) = q := by
    apply Prod.ext
    · change (side (vertex (oriented q.1 r) _) == c r) = q.1
      rw [side_vertex]
      unfold oriented
      cases q.1 <;> cases c r <;> rfl
    · apply Subtype.ext
      ext v
      change endpoint (vertex (oriented q.1 v) (decide (v ∈ q.2.val))) = true ↔ v ∈ q.2.val
      rw [endpoint_vertex, decide_eq_true_eq]
  unfold homCount
  let e : (G →g pathGraph 4) ≃ Bool × {s : Set V // G.IsIndepSet s} :=
    ⟨encode, decode, left, right⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

end D5.S3.Combinatorics.Graph.HoffmanLondon
