/- GID: D5/S3/Combinatorics/Graph/Kempe/Swaps
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kempe/Swaps
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex]
   utility: none
   digest: Connected two-color subgraphs confine Kempe moves to global color permutations. -/

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Kempe moves on proper colorings with a fixed palette. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Kempe

open SimpleGraph

variable {V α : Type*} {G : SimpleGraph V}

/-- The vertex set of the subgraph induced by two colors. -/
def twoColors (C : G.Coloring α) (a b : α) : Set V :=
  C.colorClass a ∪ C.colorClass b

/-- One proper Kempe swap, on the support of a single connected component. -/
def Swap [DecidableEq α] (C D : G.Coloring α) : Prop :=
  ∃ a b : α, a ≠ b ∧
    ∃ K : (G.induce (twoColors C a b)).ConnectedComponent,
      ∀ v : V,
        (v ∈ Subtype.val '' K.supp → D v = Equiv.swap a b (C v)) ∧
        (v ∉ Subtype.val '' K.supp → D v = C v)

/-- Reachability by a finite sequence of proper Kempe swaps, including the empty sequence. -/
abbrev Equivalent [DecidableEq α] (C D : G.Coloring α) : Prop :=
  Relation.ReflTransGen Swap C D

instance swapSymmetric [DecidableEq α] : Std.Symm (Swap (G := G) (α := α)) where
  symm := by
    intro C D step
    obtain ⟨a, b, hab, K, hK⟩ := step
    have hsets : twoColors D a b = twoColors C a b := by
      ext v
      by_cases hv : v ∈ Subtype.val '' K.supp
      · obtain ⟨x, hx, rfl⟩ := hv
        have hD := (hK x).1 ⟨x, hx, rfl⟩
        have hC : C x = a ∨ C x = b := x.property
        change D x = a ∨ D x = b ↔ C x = a ∨ C x = b
        rw [hD]
        rcases hC with h | h
        · simp [h]
        · simp [h]
      · change D v = a ∨ D v = b ↔ C v = a ∨ C v = b
        rw [(hK v).2 hv]
    have hcomponent : ∃ L : (G.induce (twoColors D a b)).ConnectedComponent,
        Subtype.val '' L.supp = Subtype.val '' K.supp := by
      rw [hsets]
      exact ⟨K, rfl⟩
    obtain ⟨L, hL⟩ := hcomponent
    refine ⟨a, b, hab, L, fun v => ?_⟩
    rw [hL]
    exact ⟨fun hv => by rw [(hK v).1 hv, Equiv.swap_apply_self], fun hv => ((hK v).2 hv).symm⟩

private theorem preconnected_of_relabel {C D : G.Coloring α} {σ : Equiv.Perm α}
    (hD : ∀ v, D v = σ (C v))
    (h : ∀ a b : α, a ≠ b → (G.induce (twoColors C a b)).Preconnected)
    (a b : α) (hab : a ≠ b) :
    (G.induce (twoColors D a b)).Preconnected := by
  have hs : twoColors D a b = twoColors C (σ.symm a) (σ.symm b) := by
    ext v
    change D v = a ∨ D v = b ↔ C v = σ.symm a ∨ C v = σ.symm b
    simp only [hD, ← σ.eq_symm_apply]
  rw [hs]
  exact h _ _ (fun he => hab (σ.symm.injective he))

private theorem swap_eq_global [DecidableEq α] {C D : G.Coloring α}
    (h : ∀ a b : α, a ≠ b → (G.induce (twoColors C a b)).Preconnected)
    (step : Swap C D) :
    ∃ σ : Equiv.Perm α, ∀ v : V, D v = σ (C v) := by
  obtain ⟨a, b, hab, K, hK⟩ := step
  have hcomponent (x : twoColors C a b) : x ∈ K.supp := by
    induction K using ConnectedComponent.ind with
    | h y =>
      exact (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound (h a b hab x y))
  refine ⟨Equiv.swap a b, fun v => ?_⟩
  by_cases hv : v ∈ twoColors C a b
  · exact (hK v).1 ⟨⟨v, hv⟩, hcomponent ⟨v, hv⟩, rfl⟩
  · have ha : C v ≠ a := fun he => hv (Or.inl he)
    have hb : C v ≠ b := fun he => hv (Or.inr he)
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    exact (hK v).2 (fun ⟨x, _, hx⟩ => hv (hx ▸ x.property))

/-- If every two-color induced subgraph is preconnected, every reachable coloring
is a permutation of the starting coloring. -/
theorem exists_perm_of_equivalent [DecidableEq α] {C D : G.Coloring α}
    (h : ∀ a b : α, a ≠ b → (G.induce (twoColors C a b)).Preconnected)
    (hCD : Equivalent C D) :
    ∃ σ : Equiv.Perm α, ∀ v : V, D v = σ (C v) := by
  induction hCD with
  | refl => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | tail _ step ih =>
    obtain ⟨σ, hσ⟩ := ih
    obtain ⟨τ, hτ⟩ := swap_eq_global (preconnected_of_relabel hσ h) step
    exact ⟨σ.trans τ, fun v => by rw [hτ, hσ]; rfl⟩

end D5.S3.Combinatorics.Graph.Kempe
