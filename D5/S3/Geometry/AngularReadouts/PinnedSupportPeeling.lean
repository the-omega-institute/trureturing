/- GID: D5/S3/Geometry/AngularReadouts/PinnedSupportPeeling
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PinnedSupportPeeling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every supported partial address assignment lifts over fourteen remaining neighbors, while fourteen shared pins can obstruct two adjacent free vertices. -/
import D5.S3.Geometry.AngularReadouts.SupportExtension
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Removing a free angular vertex

An assignment on a set satisfies its pin data and every edge within that set.
A lift keeps every old address. Two adjacent vertices can both be forced to
the center by the same fourteen pinned neighbors.
-/

namespace D5.S3.Geometry.AngularReadouts.PinnedSupportPeeling

open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open D5.S3.Geometry.AngularReadouts.SupportExtension
set_option autoImplicit false

def Compatible {V : Type*} (G : SimpleGraph V) (t : V → V → ℚ)
    (pins : V → Option Address) (s : Set V) (a : V → Address) : Prop :=
  (∀ v ∈ s, ∀ i, pins v = some i → a v = i) ∧
  ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → coupling (t u v) (a u) (a v) ≠ 0

private theorem coupling_symm (t : ℚ) (i j : Address) : coupling t i j = coupling t j i := by
  unfold coupling
  simp only [D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame.Vertex.dot]
  ac_rfl

/-- Given any cover of the old neighbors with at most fourteen slots, every
compatible assignment lifts without changing old vertices. -/
theorem lift_vertex {V : Type*} (G : SimpleGraph V) (t : V → V → ℚ) (ht : ∀ u v, t u v = t v u)
    (pins : V → Option Address) (s : Set V) (x : V) (hx : x ∉ s) (free : pins x = none)
    {n : ℕ} (hn : n ≤ 14) (next : Fin n → V)
    (covers : ∀ v ∈ s, G.Adj v x → ∃ k, next k = v)
    (a : V → Address) (ha : Compatible G t pins s a) :
    ∃ b : V → Address, Compatible G t pins (insert x s) b ∧ ∀ v ∈ s, b v = a v := by
  classical
  obtain ⟨j,hj⟩ := extend hn (fun k => a (next k)) (fun k => t (next k) x)
  let b := Function.update a x j
  have old (v : V) (hv : v ∈ s) : b v = a v :=
    Function.update_of_ne (show v ≠ x by intro he; subst v; exact hx hv) _ _
  have newval : b x = j := Function.update_self ..
  have incident (v : V) (hv : v ∈ s) (edge : G.Adj v x) :
      coupling (t v x) (b v) (b x) ≠ 0 := by
    obtain ⟨k,hk⟩ := covers v hv edge
    simpa only [old v hv,newval,hk] using hj k
  refine ⟨b, ⟨?_, ?_⟩, old⟩
  · intro v hv i hi
    rcases Set.mem_insert_iff.mp hv with rfl | hs
    · simp [free] at hi
    · exact (old v hs).trans (ha.1 v hs i hi)
  · intro u hu v hv e
    rcases Set.mem_insert_iff.mp hu with rfl | hsu <;>
      rcases Set.mem_insert_iff.mp hv with rfl | hsv
    · exact (G.loopless.irrefl _ e).elim
    · rw [ht, coupling_symm]
      exact incident v hsv e.symm
    · exact incident u hsu e
    · simpa only [old u hsu,old v hsv] using ha.2 u hsu v hsv e

/-- A row of a reverse elimination order adds one unpinned vertex with a cover
of its previously present neighbors. -/
inductive InsertStep {V : Type*} (G : SimpleGraph V) (pins : V → Option Address) :
    Set V → Set V → Prop where
  | vertex (s : Set V) (x : V) (hx : x ∉ s) (free : pins x = none)
      {n : ℕ} (hn : n ≤ 14) (neighbors : Fin n → V)
      (covers : ∀ v ∈ s, G.Adj v x → ∃ k, neighbors k = v) :
      InsertStep G pins s (insert x s)

/-- Every solution of the remaining instance extends along an elimination
order and keeps the chosen values throughout the remaining instance. -/
theorem lift_order {V : Type*} {G : SimpleGraph V} {t : V → V → ℚ} (ht : ∀ u v, t u v = t v u)
    {pins : V → Option Address} {s u : Set V}
    (order : Relation.ReflTransGen (InsertStep G pins) s u) {a : V → Address}
    (ha : Compatible G t pins s a) :
    ∃ b : V → Address, Compatible G t pins u b ∧ ∀ v ∈ s, b v = a v := by
  have aux : ∃ b : V → Address,
      Compatible G t pins u b ∧ s ⊆ u ∧ ∀ v ∈ s, b v = a v := by
    induction order with
    | refl => exact ⟨a,ha,Set.Subset.rfl,fun _ _ => rfl⟩
    | tail _ add ih =>
      obtain ⟨b,hb,sub,old⟩ := ih
      cases add with
      | vertex x hx free hn neighbors covers =>
        obtain ⟨c,hc,eq⟩ := lift_vertex G t ht pins _ x hx free hn neighbors covers b hb
        exact ⟨c,hc,sub.trans (Set.subset_insert x _),
          fun v hv => (eq v (sub hv)).trans (old v hv)⟩
  obtain ⟨b,hb,_,old⟩ := aux
  exact ⟨b,hb,old⟩

/-- Each of the fourteen nontrivial center levels removes its own fiber. -/
def sharedPins : List ℚ := pinLevels.filter (· != 1)

theorem force_center : sharedPins.length = 14 ∧
    ∀ j : Address, survives sharedPins j = true ↔ j = center := by decide +kernel

/-- Two free endpoints forced by the same fourteen center pins cannot meet
a nonzero raw edge of parameter zero. -/
theorem shared_obstruction : ¬ ∃ i j : Address, survives sharedPins i = true ∧
    survives sharedPins j = true ∧ coupling 0 i j ≠ 0 := by
  rintro ⟨i,j,hi,hj,he⟩
  rw [(force_center.2 i).1 hi,(force_center.2 j).1 hj] at he
  exact he (by decide +kernel)

/-- At parameter zero the supported assignments are exactly proper address
colorings. This identifies the integer witness count on an unpinned graph. -/
theorem zero_edge (i j : Address) : coupling 0 i j ≠ 0 ↔ i ≠ j := by
  let check (u : Address) := (List.finRange 64).all fun v : Address =>
    decide (coupling 0 u v = 0) == decide (u = v)
  have h : (List.finRange 64).all check = true := by decide +kernel
  have row := List.all_eq_true.mp h i (by simp)
  have entry := List.all_eq_true.mp row j (by simp)
  have e : (coupling 0 i j = 0) ↔ i = j := by
    simpa only [beq_iff_eq,decide_eq_decide] using entry
  exact not_congr e

/-- On an unpinned graph the identity on assignments identifies the supported
witnesses at parameter zero with the proper 64-colorings. -/
theorem zero_graph {V : Type*} (G : SimpleGraph V) (a : V → Address) :
    Compatible G (fun _ _ => 0) (fun _ => none) Set.univ a ↔
      ∀ u v, G.Adj u v → a u ≠ a v := by
  constructor
  · intro h u v edge
    exact (zero_edge _ _).1 (h.2 u (Set.mem_univ _) v (Set.mem_univ _) edge)
  · intro h
    constructor
    · intro v _ i hi
      cases hi
    · intro u _ v _ edge
      exact (zero_edge _ _).2 (h u v edge)

end D5.S3.Geometry.AngularReadouts.PinnedSupportPeeling
