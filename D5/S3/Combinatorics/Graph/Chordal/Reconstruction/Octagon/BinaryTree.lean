/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/BinaryTree
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Chordal graphs of binary prefixes with their leaves pinned. -/

import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedCertificates.Elimination
import Mathlib.Data.Vector.Basic

/-! # The chordal binary prefix graph -/

compile_only_with_mathlib

namespace OctagonReconstruction.BinaryTree

/-- The old clique consists of the words of length `d`. -/
abbrev Leaf (d : ℕ) := List.Vector Bool d

/-- The fresh vertices are all proper prefixes. -/
abbrev Fresh (d : ℕ) := {p : List Bool // p.length < d}

abbrev Vertex (d : ℕ) := Leaf d ⊕ Fresh d

variable {d : ℕ}

instance : Fintype (Leaf d) :=
  Fintype.ofEquiv (Fin d → Bool) (Equiv.vectorEquivFin Bool d).symm

private def freshEquiv : Fresh d ≃ (s : Fin d) × Leaf s.val where
  toFun p := ⟨⟨p.val.length, p.property⟩, ⟨p.val, rfl⟩⟩
  invFun p := ⟨p.2.toList, by simpa only [List.Vector.toList_length] using p.1.isLt⟩
  left_inv p := rfl
  right_inv := by
    rintro ⟨⟨s, hs⟩, ⟨p, hp⟩⟩
    cases hp
    rfl

instance : Fintype (Fresh d) :=
  Fintype.ofEquiv ((s : Fin d) × Leaf s.val) freshEquiv.symm

abbrev Child (p q : List Bool) : Prop := ∃ b : Bool, q = p ++ [b]

private def related (d : ℕ) : Vertex d → Vertex d → Prop
  | .inl _, .inl _ => True
  | .inl x, .inr p => p.val <+: x.toList
  | .inr p, .inl x => p.val <+: x.toList
  | .inr p, .inr q => Child p.val q.val ∨ Child q.val p.val

/-- Leaves form a clique, and fresh vertices meet their descendant leaves and tree neighbours. -/
def graph (d : ℕ) : SimpleGraph (Vertex d) where
  Adj a b := a ≠ b ∧ related d a b
  symm := ⟨fun a b h => by
    refine ⟨h.1.symm, ?_⟩
    cases a <;> cases b <;> first | exact h.2 | exact h.2.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem old_adj {x y : Leaf d} :
    (graph d).Adj (.inl x) (.inl y) ↔ x ≠ y := by
  simp [graph, related]

@[simp] theorem spoke_adj {p : Fresh d} {x : Leaf d} :
    (graph d).Adj (.inr p) (.inl x) ↔ p.val <+: x.toList := by
  simp [graph, related]

@[simp] theorem fresh_adj {p q : Fresh d} :
    (graph d).Adj (.inr p) (.inr q) ↔ Child p.val q.val ∨ Child q.val p.val := by
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    intro he
    cases Sum.inr.inj he
    rcases h with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      have := congrArg List.length hb <;> simp at this

theorem old_clique (d : ℕ) :
    (graph d).IsClique (Set.range (Sum.inl : Leaf d → Vertex d)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  exact old_adj.mpr (fun he => h (congrArg Sum.inl he))

theorem child_length {p q : List Bool} (h : Child p q) : q.length = p.length + 1 := by
  obtain ⟨b, rfl⟩ := h
  simp

theorem child_prefix {p q : List Bool} (h : Child p q) : p <+: q := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨[b], rfl⟩

theorem append_bit_injective {p q : List Bool} {b c : Bool}
    (h : p ++ [b] = q ++ [c]) : p = q ∧ b = c := by
  have hr : b :: p.reverse = c :: q.reverse := by
    simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append] using
      congrArg List.reverse h
  obtain ⟨hb, hp⟩ := List.cons.inj hr
  exact ⟨by simpa using congrArg List.reverse hp, hb⟩

private theorem parent_unique {p q z : List Bool} (hp : Child p z) (hq : Child q z) :
    p = q := by
  obtain ⟨b, hb⟩ := hp
  obtain ⟨c, hc⟩ := hq
  exact (append_bit_injective (hb.symm.trans hc)).1

/-- Every nonempty induced subgraph has a simplicial vertex at maximal fresh depth. -/
theorem graph_chordal (d : ℕ) : (graph d).IsChordal := by
  classical
  suffices ∃ order : Vertex d → ℕ, (graph d).IsPEO order by
    obtain ⟨order, horder⟩ := this
    exact SimpleGraph.PinnedElimination.isChordal_of_isPEO horder
  apply SimpleGraph.exists_isPEO_of_simplicial_in_finset
  intro U hU
  let depth : Vertex d → ℕ := Sum.elim (fun _ => 0) (fun p => p.val.length + 1)
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image U depth hU
  refine ⟨z, hz, ?_⟩
  intro x hx y hy hzx hzy hxy
  cases z with
  | inl a =>
    have hold (v : Vertex d) (hv : v ∈ U) : ∃ b, v = .inl b := by
      cases v with
      | inl b => exact ⟨b, rfl⟩
      | inr b =>
        have h := hmax (.inr b) hv
        dsimp [depth] at h
        omega
    obtain ⟨x, rfl⟩ := hold x hx
    obtain ⟨y, rfl⟩ := hold y hy
    exact old_adj.mpr (fun h => hxy (congrArg Sum.inl h))
  | inr p =>
    have hparent (q : Fresh d) (hq : Sum.inr q ∈ U)
        (hpq : (graph d).Adj (.inr p) (.inr q)) : Child q.val p.val := by
      rcases fresh_adj.mp hpq with h | h
      · have hlt := child_length h
        have hle := hmax (.inr q) hq
        dsimp [depth] at hle
        omega
      · exact h
    cases x with
    | inl a =>
      cases y with
      | inl b => exact old_adj.mpr (fun h => hxy (congrArg Sum.inl h))
      | inr q =>
        apply SimpleGraph.Adj.symm
        exact spoke_adj.mpr ((child_prefix (hparent q hy hzy)).trans (spoke_adj.mp hzx))
    | inr q =>
      have hq := hparent q hx hzx
      cases y with
      | inl b =>
        exact spoke_adj.mpr ((child_prefix hq).trans (spoke_adj.mp hzy))
      | inr r =>
        exact (hxy (congrArg Sum.inr (Subtype.ext (parent_unique hq (hparent r hy hzy))))).elim

end OctagonReconstruction.BinaryTree
