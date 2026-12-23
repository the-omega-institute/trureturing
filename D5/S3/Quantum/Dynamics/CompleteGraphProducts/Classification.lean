/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/Classification
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/Classification
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Cartesian and direct products of up to three complete graphs have equivalent sedentariness. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.PointwiseClassification

set_option autoImplicit false

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

/-- An ordered family of at most three complete graphs, with shifted orders.
The graph associated to `a` is `K_(a+1)`. -/
inductive CompleteFamily where
  | empty
  | one (a : ℕ)
  | two (a b : ℕ)
  | three (a b c : ℕ)

def CompleteFamily.shiftedOrders : CompleteFamily → List ℕ
  | .empty => []
  | .one a => [a]
  | .two a b => [a,b]
  | .three a b c => [a,b,c]

def CompleteFamily.Vertex : CompleteFamily → Type
  | .empty => Unit
  | .one a => Fin (a+1)
  | .two a b => Fin (a+1) × Fin (b+1)
  | .three a b c => (Fin (a+1) × Fin (b+1)) × Fin (c+1)

instance (f : CompleteFamily) : Fintype f.Vertex := by
  cases f <;> dsimp [CompleteFamily.Vertex] <;> infer_instance

instance (f : CompleteFamily) : DecidableEq f.Vertex := by
  cases f <;> dsimp [CompleteFamily.Vertex] <;> infer_instance

instance (f : CompleteFamily) : Inhabited f.Vertex := by
  cases f <;> dsimp [CompleteFamily.Vertex] <;> infer_instance

def CompleteFamily.cartesian : (f : CompleteFamily) → SimpleGraph f.Vertex
  | .empty => ⊥
  | .one a => complete a
  | .two a b => boxPair a b
  | .three a b c => boxTriple a b c

def CompleteFamily.direct : (f : CompleteFamily) → SimpleGraph f.Vertex
  | .empty => ⊥
  | .one a => complete a
  | .two a b => pairGraph a b
  | .three a b c => tripleGraph a b c

private theorem empty_product_sedentary (u : Unit) : SedentaryAt (⊥ : SimpleGraph Unit) u :=
  ⟨1, zero_lt_one, fun t _ => by rw [empty_product_amplitude, norm_one]⟩

/-- Meagher–Monterde–Nguyen §9 for all families of orders at least two
and arity at most three. Both products are sedentary exactly when
all factor orders are at least three. -/
theorem complete_family_sedentariness (f : CompleteFamily)
    (h : ∀ a ∈ f.shiftedOrders, 1 ≤ a) :
    ((∀ u, SedentaryAt f.cartesian u) ↔ (∀ a ∈ f.shiftedOrders, 2 ≤ a)) ∧
    ((∀ u, SedentaryAt f.direct u) ↔ (∀ a ∈ f.shiftedOrders, 2 ≤ a)) := by
  have pointwise (u : f.Vertex) :
      (SedentaryAt f.cartesian u ↔ (∀ a ∈ f.shiftedOrders, 2 ≤ a)) ∧
      (SedentaryAt f.direct u ↔ (∀ a ∈ f.shiftedOrders, 2 ≤ a)) := by
    cases f with
    | empty =>
      have hu := empty_product_sedentary u
      simp only [CompleteFamily.shiftedOrders, List.not_mem_nil, false_implies, implies_true]
      with_unfolding_all exact ⟨iff_true_intro hu, iff_true_intro hu⟩
    | one a =>
      have ha : 1 ≤ a := h _ (by simp [CompleteFamily.shiftedOrders])
      simp only [CompleteFamily.shiftedOrders, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq]
      with_unfolding_all exact ⟨complete_sedentary_iff a ha u, complete_sedentary_iff a ha u⟩
    | two a b =>
      have ha : 1 ≤ a := h _ (by simp [CompleteFamily.shiftedOrders])
      have hb : 1 ≤ b := h _ (by simp [CompleteFamily.shiftedOrders])
      simp only [CompleteFamily.shiftedOrders, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      with_unfolding_all exact ⟨box_pair_sedentary_iff a b ha hb u,
        tensor_pair_sedentary_iff a b ha hb u⟩
    | three a b c =>
      have ha : 1 ≤ a := h _ (by simp [CompleteFamily.shiftedOrders])
      have hb : 1 ≤ b := h _ (by simp [CompleteFamily.shiftedOrders])
      have hc : 1 ≤ c := h _ (by simp [CompleteFamily.shiftedOrders])
      simp only [CompleteFamily.shiftedOrders, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      with_unfolding_all exact ⟨box_triple_sedentary_iff a b c ha hb hc u,
        tensor_triple_sedentary_iff a b c ha hb hc u⟩
  exact ⟨⟨fun hs => (pointwise default).1.mp (hs default), fun hx u => (pointwise u).1.mpr hx⟩,
    ⟨fun hs => (pointwise default).2.mp (hs default), fun hx u => (pointwise u).2.mpr hx⟩⟩


end D5.S3.Quantum.Dynamics.CompleteGraphProducts
