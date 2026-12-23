/- GID: D5/S3/Combinatorics/Graph/Incidence/GraphObservationFiber
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Incidence/GraphObservationFiber
   mirror-E: none(waiver:registration-template-not-established)
   anchors: []
   utility: none
   digest: Edge differences, pinned vertex values, and a total sum give an exact description of the ambiguity in a vertex function. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Field.Basic

/-!
# Fibers of graph observations

Edge differences determine a vertex function up to component constants.
Vertex observations pin those constants. Prescribing the total sum then
imposes the component-cardinality-weighted relation. Component cardinalities
may vanish in the coefficient ring, as occurs in characteristic three.
-/

set_option autoImplicit false

public section

namespace SimpleGraph

open scoped BigOperators

universe u v

variable {V : Type u} {K : Type v} [Fintype V]

/-- Sum a component pullback by weighting each value by the number of vertices
in that component, cast into the coefficient semiring. In positive characteristic
this weight may be zero even though the component is nonempty. -/
theorem sum_component_pullback [Semiring K] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (f : G.ConnectedComponent → K) :
    (∑ x : V, f (G.connectedComponentMk x)) =
      ∑ c : G.ConnectedComponent, (Nat.card c.supp : K) * f c := by
  classical
  calc
    (∑ x : V, f (G.connectedComponentMk x)) =
        ∑ c : G.ConnectedComponent,
          ∑ _x : {x : V // G.connectedComponentMk x = c}, f c :=
      (Fintype.sum_fiberwise' G.connectedComponentMk f).symm
    _ = ∑ c : G.ConnectedComponent, (Nat.card c.supp : K) * f c := by
      apply Finset.sum_congr rfl
      intro c _
      change (∑ _x : c.supp, f c) = (Nat.card c.supp : K) * f c
      simp only [Finset.sum_const, Finset.card_univ,
        Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- Two vertex functions have identical edge differences, total sum, and
pinned values iff their difference is the pullback of a unique function on
components which vanishes on every component containing a pin and satisfies
the single component-cardinality-weighted relation.

There are no connectivity or nonvanishing-size hypotheses. Empty vertex sets,
empty pin sets, and component sizes divisible by the characteristic are included. -/
theorem observation_fiber_iff_existsUnique [Ring K] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (pins : Set V) (a b : V → K) :
    ((∀ x y : V, G.Adj x y → a x - a y = b x - b y) ∧
      (∑ x : V, a x) = (∑ x : V, b x) ∧
      (∀ x ∈ pins, a x = b x)) ↔
    ∃! f : G.ConnectedComponent → K,
      (∀ x : V, a x - b x = f (G.connectedComponentMk x)) ∧
      (∀ c : G.ConnectedComponent,
        (∃ x ∈ pins, G.connectedComponentMk x = c) → f c = 0) ∧
      (∑ c : G.ConnectedComponent, (Nat.card c.supp : K) * f c) = 0 := by
  classical
  constructor
  · rintro ⟨hedge, htotal, hpins⟩
    have hwalk {x y : V} (p : G.Walk x y) : a x - b x = a y - b y := by
      induction p with
      | nil => rfl
      | @cons x y z hxy _ ih =>
        exact (sub_eq_sub_iff_sub_eq_sub.mp (hedge x y hxy)).trans ih
    let f : G.ConnectedComponent → K := ConnectedComponent.lift
      (fun x => a x - b x) (fun _ _ p _ => hwalk p)
    have hrep (x : V) : a x - b x = f (G.connectedComponentMk x) := rfl
    refine ⟨f, ⟨hrep, ?_, ?_⟩, ?_⟩
    · intro c hc
      rcases hc with ⟨x, hx, hxc⟩
      rw [← hxc]
      change a x - b x = 0
      exact sub_eq_zero.mpr (hpins x hx)
    · calc
        (∑ c : G.ConnectedComponent, (Nat.card c.supp : K) * f c) =
            ∑ x : V, f (G.connectedComponentMk x) :=
          (sum_component_pullback G f).symm
        _ = ∑ x : V, (a x - b x) :=
          Finset.sum_congr rfl (fun x _ => (hrep x).symm)
        _ = (∑ x : V, a x) - (∑ x : V, b x) := by
          rw [Finset.sum_sub_distrib]
        _ = 0 := sub_eq_zero.mpr htotal
    · intro f' hf'
      funext c
      refine c.ind fun x => ?_
      exact (hf'.1 x).symm.trans (hrep x)
  · rintro ⟨f, ⟨hrep, hpins, hweighted⟩, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      apply sub_eq_sub_iff_sub_eq_sub.mpr
      rw [hrep x, hrep y, ConnectedComponent.sound hxy.reachable]
    · apply sub_eq_zero.mp
      calc
        (∑ x : V, a x) - (∑ x : V, b x) =
            ∑ x : V, (a x - b x) := by rw [Finset.sum_sub_distrib]
        _ = ∑ x : V, f (G.connectedComponentMk x) :=
          Finset.sum_congr rfl (fun x _ => hrep x)
        _ = ∑ c : G.ConnectedComponent, (Nat.card c.supp : K) * f c :=
          sum_component_pullback G f
        _ = 0 := hweighted
    · intro x hx
      apply sub_eq_zero.mp
      exact (hrep x).trans (hpins _ ⟨x, hx, rfl⟩)

/-- On a connected finite graph, edge differences and total sum determine the
vertex function when the vertex count is nonzero in the field. No pins are needed.
The explicit scalar condition cannot be replaced merely by positive cardinality. -/
theorem eq_of_connected_edge_differences_and_sum [Field K] (G : SimpleGraph V)
    (hG : G.Connected) (hcard : (Fintype.card V : K) ≠ 0) (a b : V → K)
    (hedge : ∀ x y : V, G.Adj x y → a x - a y = b x - b y)
    (htotal : (∑ x : V, a x) = (∑ x : V, b x)) : a = b := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨f, ⟨hrep, _, hweighted⟩, _⟩ :=
    (observation_fiber_iff_existsUnique G (∅ : Set V) a b).mp
      ⟨hedge, htotal, by simp⟩
  funext x
  have hsum : (∑ y : V, f (G.connectedComponentMk y)) = 0 :=
    (sum_component_pullback G f).trans hweighted
  have hconst (y : V) : f (G.connectedComponentMk y) =
      f (G.connectedComponentMk x) :=
    congrArg f (ConnectedComponent.sound (hG y x))
  have hmul : (Fintype.card V : K) * f (G.connectedComponentMk x) = 0 := by
    have hs : (∑ y : V, f (G.connectedComponentMk y)) =
        (Fintype.card V : K) * f (G.connectedComponentMk x) := by
      simp_rw [hconst]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact hs.symm.trans hsum
  exact sub_eq_zero.mp ((hrep x).trans ((mul_eq_zero.mp hmul).resolve_left hcard))

end SimpleGraph
