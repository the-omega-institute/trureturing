/- GID: D5/S3/Combinatorics/CleanHandshake/ComponentDeficit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/CleanHandshake/ComponentDeficit
   mirror-E: none(waiver:no-independent-evidence-module)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: A finite edge family with deficit greater than one leaves unmarked vertices in two
   components outside a distinguished vertex. -/


import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Lean.Elab.Tactic.Omega

/-! Finite endpoint components and the two-component deficit lemma. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.CleanHandshake

open SimpleGraph
open scoped BigOperators

variable {V E : Type*}

/-- The simple graph of a family of unordered endpoints. The family itself still
counts loops and parallel edges. -/
def endpointGraph (left right : E → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e, (left e = x ∧ right e = y) ∨ (left e = y ∧ right e = x)
  symm := ⟨by
    rintro x y ⟨hne, e, he⟩
    exact ⟨hne.symm, e, he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Each listed edge has both endpoints in the same component. -/
theorem endpoint_component (left right : E → V) (e : E) :
    (endpointGraph left right).connectedComponentMk (left e) =
      (endpointGraph left right).connectedComponentMk (right e) := by
  by_cases h : left e = right e
  · rw [h]
  · exact ConnectedComponent.connectedComponentMk_eq_of_adj ⟨h, e, Or.inl ⟨rfl, rfl⟩⟩

private theorem component_card_le [Finite V] [Finite E] (left right : E → V)
    (C : (endpointGraph left right).ConnectedComponent) :
    Nat.card C ≤
      Nat.card {e // (endpointGraph left right).connectedComponentMk (left e) = C} + 1 := by
  let G := endpointGraph left right
  let F := {e // G.connectedComponentMk (left e) = C}
  let pair (e : F) : Sym2 C :=
    s(⟨left e, e.property⟩, ⟨right e, (endpoint_component left right e).symm.trans e.property⟩)
  have witness (edge : C.toSimpleGraph.edgeSet) : ∃ e : F, edge.val = pair e := by
    rcases edge with ⟨edge, hedge⟩
    induction edge using Sym2.inductionOn with
    | hf x y =>
      obtain ⟨_, e, h⟩ := (C.toSimpleGraph.mem_edgeSet.mp hedge :
        (endpointGraph left right).Adj x.val y.val)
      rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · refine ⟨⟨e, hl ▸ x.property⟩, ?_⟩
        exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hl.symm, Subtype.ext hr.symm⟩)
      · refine ⟨⟨e, hl ▸ y.property⟩, ?_⟩
        exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hr.symm, Subtype.ext hl.symm⟩)
  classical
  let chooseEdge (edge : C.toSimpleGraph.edgeSet) : F := (witness edge).choose
  have hchoose (edge : C.toSimpleGraph.edgeSet) : edge.val = pair (chooseEdge edge) :=
    (witness edge).choose_spec
  have inj : Function.Injective chooseEdge := by
    intro e f hef
    apply Subtype.ext
    exact (hchoose e).trans ((congrArg pair hef).trans (hchoose f).symm)
  exact C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one.trans
    (Nat.add_le_add_right (Nat.card_le_card_of_injective chooseEdge inj) 1)

private theorem sum_card_fibers {A B : Type*} [Fintype A] [Fintype B] (f : A → B) :
    ∑ b, Nat.card {a // f a = b} = Fintype.card A := by
  classical
  let (b : B) : Fintype {a // f a = b} := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card, Fintype.card_sigma] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv f)

/-- If the number of listed edges is at least three less than the vertex count, two
different components outside the distinguished vertex each have an unmarked vertex.
Each of the two markings independently chooses one endpoint of each listed edge. -/
theorem exists_unmarked_of_card_add_two_lt [Fintype V] [Fintype E]
    (left right first last : E → V) (root : V)
    (hfirst : ∀ e, first e = left e ∨ first e = right e)
    (hlast : ∀ e, last e = left e ∨ last e = right e)
    (hcard : Fintype.card E + 2 < Fintype.card V) :
    ∃ x y,
      (endpointGraph left right).connectedComponentMk x ≠
        (endpointGraph left right).connectedComponentMk y ∧
      (endpointGraph left right).connectedComponentMk x ≠
        (endpointGraph left right).connectedComponentMk root ∧
      (endpointGraph left right).connectedComponentMk y ≠
        (endpointGraph left right).connectedComponentMk root ∧
      (∀ e, first e ≠ x) ∧ (∀ e, last e ≠ y) := by
  classical
  let G := endpointGraph left right
  let comp := G.connectedComponentMk
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let v (C : G.ConnectedComponent) := Nat.card C
  let e (C : G.ConnectedComponent) := Nat.card {i // comp (left i) = C}
  let tight := Finset.univ.filter (fun C : G.ConnectedComponent =>
    C ≠ comp root ∧ v C = e C + 1)
  have hvertices : ∑ C, v C = Fintype.card V := sum_card_fibers comp
  have hedges : ∑ C, e C = Fintype.card E := sum_card_fibers (comp ∘ left)
  have hsum : ∑ C, v C ≤ ∑ C : G.ConnectedComponent,
      (e C + (if C ∈ tight then 1 else 0) + (if C = comp root then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro C _
    have h := component_card_le left right C
    change v C ≤ e C + 1 at h
    by_cases hroot : C = comp root
    · simpa [tight, hroot] using h
    · by_cases ht : v C = e C + 1
      · simp [tight, hroot, ht]
      · simp only [tight, Finset.mem_filter, Finset.mem_univ, hroot, ht,
          and_false, ite_false, add_zero]
        omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hvertices, hedges] at hsum
  have htight : (∑ C : G.ConnectedComponent, if C ∈ tight then 1 else 0) = tight.card := by
    rw [← Finset.sum_filter]
    simp
  rw [htight, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at hsum
  have hmany : 1 < tight.card := by omega
  obtain ⟨C, hC, D, hD, hCD⟩ := Finset.one_lt_card.mp hmany
  have unmarked (K : G.ConnectedComponent) (hK : K ∈ tight) (mark : E → V)
      (hmark : ∀ i, mark i = left i ∨ mark i = right i) :
      ∃ z : K, ∀ i, mark i ≠ z.val := by
    let F := {i // comp (left i) = K}
    have hm (i : E) : comp (mark i) = comp (left i) := by
      rcases hmark i with h | h
      · rw [h]
      · rw [h]
        exact (endpoint_component left right i).symm
    let f (i : F) : K := ⟨mark i, (hm i).trans i.property⟩
    by_contra! h
    have hs : Function.Surjective f := by
      intro z
      obtain ⟨i, hi⟩ := h z
      exact ⟨⟨i, (hm i).symm.trans (hi ▸ z.property)⟩, Subtype.ext hi⟩
    have hc := Nat.card_le_card_of_surjective f hs
    have heq := (Finset.mem_filter.mp hK).2.2
    change v K ≤ e K at hc
    omega
  obtain ⟨x, hx⟩ := unmarked C hC first hfirst
  obtain ⟨y, hy⟩ := unmarked D hD last hlast
  refine ⟨x.val, y.val, ?_, ?_, ?_, hx, hy⟩
  · change comp x.val ≠ comp y.val
    simpa only [show comp x.val = C from x.property, show comp y.val = D from y.property] using hCD
  · change comp x.val ≠ comp root
    simpa only [show comp x.val = C from x.property] using (Finset.mem_filter.mp hC).2.1
  · change comp y.val ≠ comp root
    simpa only [show comp y.val = D from y.property] using (Finset.mem_filter.mp hD).2.1

end D5.S3.Combinatorics.CleanHandshake
