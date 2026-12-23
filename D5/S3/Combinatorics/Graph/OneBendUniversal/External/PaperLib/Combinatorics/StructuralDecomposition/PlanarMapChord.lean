/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapChord
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapChord
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/google-deepmind/formal-papers/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapChord.lean.
License: docs/reports/licenses/OneBendPaperLib-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

module

public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChordCore

@[expose] public section

open Equiv Equiv.Perm

namespace SimpleGraph

section ChordSplitMain

variable {V : Type*}

/-- **Crossing-Diagonal Exclusion**: along any face of length at least `4` in a `2`-connected
planar map, two crossing diagonals `(v₀, v₂)` and `(v₁, v₃)` cannot both be edges of `G`. -/
theorem PlanarMap.not_adj_of_face_quad [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {d₀ : G.Dart}
    (h4 : (M.facePerm ^ 3) d₀ ≠ d₀)
    (h02 : G.Adj d₀.fst ((M.facePerm ^ 2) d₀).fst) :
    ¬ G.Adj (M.facePerm d₀).fst ((M.facePerm ^ 3) d₀).fst := by
  let d₁ := M.facePerm d₀
  let d₂ := (M.facePerm ^ 2) d₀
  let d₃ := (M.facePerm ^ 3) d₀
  let e : G.Dart := ⟨(d₀.fst, d₂.fst), h02⟩
  have hface02 : M.SameFace d₀ d₂ := ⟨2, rfl⟩
  have hnot_e : ¬ M.SameFace d₀ e := fun h ↦ by
    have hEq : d₀ = e := M.eq_of_sameFace_of_fst_eq hG h rfl
    have hf12 : d₁.fst = d₂.fst := by
      change (M.facePerm d₀).fst = d₂.fst
      rw [M.facePerm_fst, congrArg (fun a : G.Dart ↦ a.snd) hEq]
    have h12 : d₁ = d₂ := M.eq_of_sameFace_of_fst_eq hG ⟨1, rfl⟩ hf12
    have h01 : d₀ = d₁ := M.facePerm.injective (by simpa [d₁, d₂, pow_two] using h12)
    exact d₀.adj.ne ((congrArg (fun a : G.Dart ↦ a.fst) h01).trans (M.facePerm_fst d₀))
  have hnot_es : ¬ M.SameFace d₀ e.symm := fun h ↦ by
    have hEq : d₂ = e.symm := M.eq_of_sameFace_of_fst_eq hG (hface02.symm.trans h) rfl
    have hf03 : d₀.fst = d₃.fst := by
      change d₀.fst = (M.facePerm d₂).fst
      rw [M.facePerm_fst, congrArg (fun a : G.Dart ↦ a.snd) hEq]
      rfl
    exact h4 (M.eq_of_sameFace_of_fst_eq hG ⟨3, rfl⟩ hf03).symm
  obtain ⟨cs⟩ := M.splitAlongChord hG (b_u := d₀) (b_w := d₂) (e := e)
    hface02 rfl rfl hnot_e hnot_es
  intro h13
  have hv1 : d₁.fst ∈ cs.V₁ ∧ d₁.fst ∉ cs.V₂ := by
    change (M.facePerm d₀).fst ∈ cs.V₁ ∧ (M.facePerm d₀).fst ∉ cs.V₂
    rw [M.facePerm_fst]; exact cs.bu_snd_mem
  have hv3 : d₃.fst ∈ cs.V₂ ∧ d₃.fst ∉ cs.V₁ := by
    change (M.facePerm d₂).fst ∈ cs.V₂ ∧ (M.facePerm d₂).fst ∉ cs.V₁
    rw [M.facePerm_fst]; exact cs.bw_snd_mem
  rcases cs.adj_subset h13 with ⟨_, h31⟩ | ⟨h12, _⟩
  · exact hv3.2 h31
  · exact hv1.2 h12

end ChordSplitMain

end SimpleGraph
