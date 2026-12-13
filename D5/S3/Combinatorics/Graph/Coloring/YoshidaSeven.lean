/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaSeven
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaSeven
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Seven is the ordinary and target Ramsey number of the graph E?ro. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.Catalog

/-! The threshold-seven case of Yoshida's six-edge target Ramsey question. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven

open SimpleGraph Set YoshidaCycleProbe YoshidaTargetRamsey ChainWitness

private def avoidMask : Nat := 31744

private theorem avoidMask_isStar : ∀ (a b : Fin 6), a ≠ b →
    (packedColoring 6 avoidMask s(a, b) = true ↔ a = 5 ∨ b = 5) := by decide

private theorem ero_incident :
    ∀ v : Fin 6, ∃ i : Fin 6, v = (eroEdges i).1 ∨ v = (eroEdges i).2 := by decide

private theorem avoidMask_noMono (f : Fin 6 ↪ Fin 6) (b : Bool) :
    ¬ (∀ i, avoidMask.testBit (edgeIndex (placed eroEdges f i)) = b) := by
  intro hm
  have adj (i : Fin 6) : f (eroEdges i).1 ≠ f (eroEdges i).2 := by
    have hEdge : ero.Adj (eroEdges i).1 (eroEdges i).2 := ⟨i, Finset.mem_univ _, rfl⟩
    exact f.injective.ne hEdge.ne
  cases b with
  | false =>
    obtain ⟨v, hv⟩ := Finite.surjective_of_injective f.injective (5 : Fin 6)
    obtain ⟨i, hi⟩ := ero_incident v
    have hi' : f (eroEdges i).1 = 5 ∨ f (eroEdges i).2 = 5 := by
      rcases hi with h | h
      · exact Or.inl (h ▸ hv)
      · exact Or.inr (h ▸ hv)
    have h := (avoidMask_isStar _ _ (adj i)).mpr hi'
    exact Bool.noConfusion ((hm i).symm.trans h)
  | true =>
    have h₀ : f 0 = 5 ∨ f 4 = 5 := (avoidMask_isStar _ _ (adj 0)).mp (hm 0)
    have h₃ : f 1 = 5 ∨ f 5 = 5 := (avoidMask_isStar _ _ (adj 3)).mp (hm 3)
    rcases h₀ with h | h <;> rcases h₃ with k | k <;>
      exact absurd (f.injective (h.trans k.symm)) (by decide)

private def redGraph {n : Nat} (c : Coloring n) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ c s(a, b) = true
  symm.symm _ _ h := ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

private theorem redGraph_color {n : Nat} (c : Coloring n) {b : Bool} {a d : Fin n} (hne : a ≠ d) :
    (colorGraph (redGraph c) b).Adj a d ↔ c s(a, d) = b := by
  cases b <;> simp [colorGraph, redGraph, hne]

private theorem ero_not_forces {n : Nat} (hn : n ≤ 6) : ¬ OrdinaryForces ero n := by
  let f : Fin n ↪ Fin 6 := Fin.castLEEmb hn
  let c : Coloring n := packedColoring 6 avoidMask ∘ Sym2.map f
  intro h
  obtain ⟨b, ⟨g⟩⟩ := h (redGraph c)
  apply avoidMask_noMono (g.toEmbedding.trans f) b
  intro i
  have hEdge : ero.Adj (eroEdges i).1 (eroEdges i).2 :=
    ⟨i, Finset.mem_univ _, rfl⟩
  have hMono := g.toHom.map_adj hEdge
  exact (redGraph_color c hMono.ne).mp hMono

/-- The ordinary and target Ramsey numbers of `E?ro` are both seven. -/
theorem ero_exact :
    IsLeast {n | 0 < n ∧ OrdinaryForces ero n} 7 ∧
    IsLeast {n | 0 < n ∧ TargetForces ero n} 7 := by
  have lower (n : Nat) (h : OrdinaryForces ero n) : 7 ≤ n := by
    by_contra hn
    exact ero_not_forces (by omega) h
  exact ⟨⟨⟨by decide, ero_forces.ordinary⟩, fun n hn => lower n hn.2⟩,
    ⟨⟨by decide, ero_forces⟩, fun n hn => lower n hn.2.ordinary⟩⟩

/-- The edges of the graph6 word `E?No`, in graph6 order. -/
def enoEdges : Edges 6 := ![(2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5)]
private theorem eno_ne : ∀ i, (enoEdges i).1 ≠ (enoEdges i).2 := by decide
abbrev eno := graph enoEdges eno_ne

private def relabel : Fin 6 → Fin 6 := ![2, 3, 0, 1, 4, 5]
private theorem relabel_involutive : Function.Involutive relabel := by
  change ∀ i, relabel (relabel i) = i
  decide
private theorem relabel_adj (a b : Fin 6) :
    eno.Adj (relabel a) (relabel b) ↔ ero.Adj a b := by
  change (∃ i ∈ Finset.univ, ChainWitness.edge enoEdges i = s(relabel a, relabel b)) ↔
    (∃ i ∈ Finset.univ, ChainWitness.edge eroEdges i = s(a, b))
  decide +revert

/-- Swapping vertices 0 and 2, and 1 and 3, gives the other graph6 labeling. -/
def eroIsoEno : ero ≃g eno where
  toEquiv := ⟨relabel, relabel, relabel_involutive, relabel_involutive⟩
  map_rel_iff' := relabel_adj _ _

/-- The same forcing orders for the graph6 labeling `E?No`. -/
theorem eno_exact :
    IsLeast {n | 0 < n ∧ OrdinaryForces eno n} 7 ∧
    IsLeast {n | 0 < n ∧ TargetForces eno n} 7 := by
  have ordinary : {n | 0 < n ∧ OrdinaryForces ero n} = {n | 0 < n ∧ OrdinaryForces eno n} :=
    Set.ext fun n => and_congr_right fun _ => (forces_congr eroIsoEno n).1
  have target : {n | 0 < n ∧ TargetForces ero n} = {n | 0 < n ∧ TargetForces eno n} :=
    Set.ext fun n => and_congr_right fun _ => (forces_congr eroIsoEno n).2
  rw [← ordinary, ← target]
  exact ero_exact

end D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven
