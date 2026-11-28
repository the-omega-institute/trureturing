import OmegaBuild.Commands
import D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree

/-!
# Nonisomorphism after replacing one child of a cotree node

A graph isomorphism matches the components of the graph at a union cut
and of its complement at a join cut. A replacement that changes one
child's isomorphism class lowers the multiplicity of the old class by one.

This is the step from a changed child to its parent for issue #35187.
-/

compile_only_with_mathlib

namespace D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree

open SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

private def cutGraphIso (φ : G ≃g H) (join : Bool) :
    cutGraph G join ≃g cutGraph H join := by
  cases join
  · exact φ
  · exact ⟨φ.toEquiv, by
      intro u v
      change (φ u ≠ φ v ∧ ¬H.Adj (φ u) (φ v)) ↔ (u ≠ v ∧ ¬G.Adj u v)
      rw [φ.injective.ne_iff, φ.map_adj_iff]⟩

/-- Matching cut components inherit an isomorphism of the ambient induced
graphs, including at joins where the cut itself uses the complement. -/
private def cutChildIso (φ : G ≃g H) (join : Bool)
    (C : (cutGraph G join).ConnectedComponent) :
    G.induce C.supp ≃g H.induce ((cutGraphIso φ join).connectedComponentEquiv C).supp where
  toEquiv := ConnectedComponent.isoEquivSupp (cutGraphIso φ join) C
  map_rel_iff' := by
    intro u v
    cases join <;> exact φ.map_adj_iff

/-- At a common union or join cut, replacing one child by a nonisomorphic
graph changes the parent isomorphism class. The equivalence of cut components
tracks the replacement and matches every unchanged child up to isomorphism.
It need not agree with the permutation induced by an ambient isomorphism. -/
theorem not_iso_of_cut_child_swap [Finite V] [Finite W] (join : Bool)
    (replacement : (cutGraph G join).ConnectedComponent ≃
      (cutGraph H join).ConnectedComponent)
    (changed : (cutGraph G join).ConnectedComponent)
    (hchanged : ¬Nonempty (G.induce changed.supp ≃g H.induce (replacement changed).supp))
    (hothers : ∀ C, C ≠ changed →
      Nonempty (G.induce C.supp ≃g H.induce (replacement C).supp)) :
    ¬Nonempty (G ≃g H) := by
  classical
  let Source := (cutGraph G join).ConnectedComponent
  let Target := (cutGraph H join).ConnectedComponent
  let : Fintype Source := Fintype.ofFinite _
  let : Fintype Target := Fintype.ofFinite _
  let old := G.induce changed.supp
  let weight {X : Type} (K : SimpleGraph X) : ℕ := if Nonempty (old ≃g K) then 1 else 0
  have weight_eq {X Y : Type} {K : SimpleGraph X} {L : SimpleGraph Y} (e : K ≃g L) :
      weight K = weight L := by
    have h : Nonempty (old ≃g K) ↔ Nonempty (old ≃g L) :=
      ⟨fun ⟨f⟩ => ⟨f.trans e⟩, fun ⟨f⟩ => ⟨f.trans e.symm⟩⟩
    simp only [weight, h]
  let a (C : Source) := weight (G.induce C.supp)
  let b (D : Target) := weight (H.induce D.supp)
  rintro ⟨φ⟩
  have hiso : ∑ C : Source, a C = ∑ D : Target, b D :=
    Fintype.sum_equiv (cutGraphIso φ join).connectedComponentEquiv a b
      (fun C => weight_eq (cutChildIso φ join C))
  have hreindex : ∑ C : Source, b (replacement C) = ∑ D : Target, b D :=
    Fintype.sum_equiv replacement _ _ (fun _ => rfl)
  have hsum : ∑ C : Source, a C = ∑ C : Source, b (replacement C) :=
    hiso.trans hreindex.symm
  have hrest : ∑ C ∈ (Finset.univ : Finset Source).erase changed, a C =
      ∑ C ∈ (Finset.univ : Finset Source).erase changed, b (replacement C) := by
    apply Finset.sum_congr rfl
    intro C hC
    obtain ⟨e⟩ := hothers C (Finset.mem_erase.mp hC).1
    exact weight_eq e
  have ha : a changed = 1 := ite_eq_left ⟨Iso.refl⟩
  have hb : b (replacement changed) = 0 := ite_eq_right hchanged
  have hsplit :
      (∑ C ∈ (Finset.univ : Finset Source).erase changed, a C) + a changed =
        (∑ C ∈ (Finset.univ : Finset Source).erase changed, b (replacement C)) +
          b (replacement changed) :=
    (Finset.sum_erase_add _ a (Finset.mem_univ changed)).trans
      (hsum.trans (Finset.sum_erase_add _ (fun C => b (replacement C))
        (Finset.mem_univ changed)).symm)
  rw [hrest, ha, hb] at hsplit
  omega

/-- A replacement on the same vertex set preserves the canonical cut
partition if it changes edges only inside the selected child and the new
child is connected in the cut graph. In particular, at a join the required
connectivity is in the complement of the replacement. -/
theorem not_iso_of_induced_child_swap [Finite V] {H : SimpleGraph V} (join : Bool)
    (changed : (cutGraph G join).ConnectedComponent)
    (houtside : ∀ u v, u ∉ changed.supp ∨ v ∉ changed.supp → (G.Adj u v ↔ H.Adj u v))
    (hconnected : ((cutGraph H join).induce changed.supp).Connected)
    (hchanged : ¬Nonempty (G.induce changed.supp ≃g H.induce changed.supp)) :
    ¬Nonempty (G ≃g H) := by
  have hcut (u v : V) (h : u ∉ changed.supp ∨ v ∉ changed.supp) :
      (cutGraph G join).Adj u v ↔ (cutGraph H join).Adj u v := by
    have hAdj := houtside u v h
    cases join
    · exact hAdj
    · change (u ≠ v ∧ ¬G.Adj u v) ↔ (u ≠ v ∧ ¬H.Adj u v)
      rw [hAdj]
  let A := cutGraph G join
  let B := cutGraph H join
  have transfer {K L : SimpleGraph V} (hedge : ∀ u v, K.Adj u v → L.Reachable u v)
      {u v : V} (h : K.Reachable u v) : L.Reachable u v := by
    have walk := (K.reachable_iff_reflTransGen u v).mp h
    clear h
    induction walk with
    | refl => exact .rfl
    | tail _ edge ih => exact ih.trans (hedge _ _ edge)
  have hreach (u v : V) : A.Reachable u v ↔ B.Reachable u v := by
    refine ⟨transfer (K := A) (L := B) ?_, transfer (K := B) (L := A) ?_⟩
    · intro x y hxy
      by_cases hx : x ∈ changed.supp
      · have hy := (changed.mem_supp_congr_adj hxy).mp hx
        exact (hconnected.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map
          (Embedding.induce changed.supp).toHom
      · exact ((hcut x y (.inl hx)).mp hxy).reachable
    · intro x y hxy
      by_cases h : x ∉ changed.supp ∨ y ∉ changed.supp
      · exact ((hcut x y h).mpr hxy).reachable
      · push Not at h
        exact ConnectedComponent.exact (h.1.trans h.2.symm)
  let replacement : A.ConnectedComponent ≃ B.ConnectedComponent := Quot.congrRight hreach
  have hsupp (C : A.ConnectedComponent) : (replacement C).supp = C.supp := by
    induction C using ConnectedComponent.ind with
    | h c =>
      ext v
      change B.connectedComponentMk v = B.connectedComponentMk c ↔
        A.connectedComponentMk v = A.connectedComponentMk c
      simpa only [ConnectedComponent.eq] using (hreach v c).symm
  apply not_iso_of_cut_child_swap join replacement changed
  · rw [hsupp changed]
    exact hchanged
  · intro C hC
    rw [hsupp C]
    have hsame : G.induce C.supp = H.induce C.supp := by
      ext u v
      exact houtside u v (.inl fun hu => hC (C.eq_of_common_vertex u.property hu))
    rw [hsame]
    exact ⟨Iso.refl⟩

end D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree
