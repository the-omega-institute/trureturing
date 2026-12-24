/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every real weighting of the cube admits a separating bijection from its unordered edges to 1 through 12. -/

import D5.S3.Combinatorics.Graph.Hypercube
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic

open D5.S3.Combinatorics.Graph.Hypercube (hypercube hypercube_edge_count)

open scoped Classical
open D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal
open Function

noncomputable section

private abbrev CubeVertex := Fin 3 → Bool
private abbrev CubeEdge := (hypercube 3).edgeSet

private def bits (v : Vertex) : CubeVertex := fun i => v.val.testBit i.val

private theorem bits_injective : Injective bits := by
  intro v w
  fin_cases v <;> fin_cases w <;> decide +kernel

private def vertices : Vertex ≃ CubeVertex :=
  Equiv.ofBijective bits <| (Fintype.bijective_iff_injective_and_card bits).2
    ⟨bits_injective, by simp⟩

private def toEdge (e : Edge) : CubeEdge :=
  ⟨s(bits (ends e).1, bits (ends e).2), by
    change hammingDist (bits (ends e).1) (bits (ends e).2) = 1
    fin_cases e <;> decide +kernel⟩

private theorem ends_unique (e f : Edge)
    (h : ends e = ends f ∨ ends e = (ends f).swap) : e = f := by
  revert h
  fin_cases e <;> fin_cases f <;> decide +kernel

private theorem toEdge_injective : Injective toEdge := by
  intro e f h
  apply ends_unique
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with hd | hs
  · exact Or.inl (Prod.ext (bits_injective hd.1) (bits_injective hd.2))
  · exact Or.inr (Prod.ext (bits_injective hs.1) (bits_injective hs.2))

private def edges : Edge ≃ CubeEdge :=
  Equiv.ofBijective toEdge <| (Fintype.bijective_iff_injective_and_card toEdge).2
    ⟨toEdge_injective, by
      rw [SimpleGraph.card_edgeSet, hypercube_edge_count, Fintype.card_fin]
      decide +kernel⟩

private theorem transport_sum (l : Edge → ℕ) (v : Vertex) :
    incidentSum l v =
      ∑ e : CubeEdge, if vertices v ∈ (e : Sym2 CubeVertex) then l (edges.symm e) else 0 := by
  symm
  apply Fintype.sum_equiv edges.symm
  intro e
  obtain ⟨e, rfl⟩ := edges.surjective e
  change (if bits v ∈ s(bits (ends e).1, bits (ends e).2) then l (edges.symm (edges e)) else 0) =
    if incident v (edges.symm (edges e)) then l (edges.symm (edges e)) else 0
  simp only [Equiv.symm_apply_apply, Sym2.mem_iff, bits_injective.eq_iff]
  simp [incident]

/-- Every real weighting of the three-dimensional Boolean hypercube admits a bijective
labeling of its unordered edges by 1 through 12 with distinct weighted incident sums. -/
theorem deng_yu_cube (w : (Fin 3 → Bool) → ℝ) :
    ∃ l : (hypercube 3).edgeSet ≃ ↥(Set.Icc (1 : ℕ) 12),
      Injective fun v => w v +
        ((∑ e : (hypercube 3).edgeSet, if v ∈ (e : Sym2 (Fin 3 → Bool)) then
          (l e : ℕ) else 0 : ℕ) : ℝ) := by
  obtain ⟨l, hvalid, hsurj, hsep⟩ :=
    modular_cover (normalized (fun i => ⌊w (vertices i)⌋)) (normalized_zero _)
  have hreal := real_bridge (w ∘ vertices) l hsep
  let label (e : Edge) : ↥(Set.Icc (1 : ℕ) 12) := ⟨l e, hvalid.2 e⟩
  have hlabel : Bijective label := by
    refine ⟨fun e f h => hvalid.1 (congrArg Subtype.val h), ?_⟩
    intro k
    obtain ⟨e, he⟩ := hsurj k.val k.property
    exact ⟨e, Subtype.ext he⟩
  refine ⟨edges.symm.trans (Equiv.ofBijective label hlabel), ?_⟩
  intro v w' hvw
  obtain ⟨i, rfl⟩ := vertices.surjective v
  obtain ⟨j, rfl⟩ := vertices.surjective w'
  apply congrArg vertices
  apply hreal
  simpa only [Function.comp_apply, transport_sum, Equiv.trans_apply,
    Equiv.ofBijective_apply, label] using hvw

end

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic
