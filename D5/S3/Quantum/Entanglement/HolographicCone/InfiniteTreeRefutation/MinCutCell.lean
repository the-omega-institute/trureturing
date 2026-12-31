/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/MinCutCell
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/MinCutCell
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Residual capacities in a minimum cut cell -/

module

public import D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel

import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Scaling

/-! Residual capacities in a minimum cut cell -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine.maxLineLength 140
open scoped BigOperators

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

public section

/-- All capacity assignments on the same finite colored vertex set. -/
structure Weighting {N : ℕ} (G : GraphModel N) where
  w : Fin G.numVerts → Fin G.numVerts → ℝ
  nonneg : ∀ u v, 0 ≤ w u v
  symm : ∀ u v, w u v = w v u
  diag : ∀ u, w u u = 0

noncomputable abbrev Weighting.graph {N : ℕ} {G : GraphModel N} (W : Weighting G) : GraphModel N where
  numVerts := G.numVerts
  w := W.w
  nonneg := W.nonneg
  symm := W.symm
  diag := W.diag
  label := G.label
  appears := G.appears

/-- The same topological support and exactly the same complete sets of min-cuts. -/
def SameMinCutCell {N : ℕ} (G : GraphModel N) (W : Weighting G) : Prop :=
  support W.graph = support G ∧ ∀ X A, cutFeasible G X A →
    (cutCost W.graph A = entropy W.graph X ↔ cutCost G A = entropy G X)

noncomputable def Weighting.original {N : ℕ} (G : GraphModel N) : Weighting G :=
  ⟨G.w,G.nonneg,G.symm,G.diag⟩

theorem sameMinCutCell_original {N : ℕ} (G : GraphModel N) :
    SameMinCutCell G (Weighting.original G) := by
  exact ⟨rfl,fun _ _ _ => Iff.rfl⟩

/-- A finite family of nonnegative quantities with common zeros is dominated
by a single positive scalar. This covers every edge and every cut slack. -/
theorem finite_positive_dominance {ι : Type} [Finite ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hz : ∀ i, a i = 0 → b i = 0) :
    ∃ c > 0, ∀ i, b i ≤ c * a i := by
  classical
  let := Fintype.ofFinite ι
  let r : ι → ℝ := fun i => b i / a i
  have hr : ∀ i, 0 ≤ r i := fun i => div_nonneg (hb i) (ha i)
  have hs : 0 ≤ ∑ i, r i := Finset.sum_nonneg (fun i _ => hr i)
  refine ⟨1 + ∑ i, r i, by linarith only [hs], ?_⟩
  intro i
  by_cases hi : a i = 0
  · rw [hi,hz i hi]; simp
  · have hai : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hi)
    have hl : r i ≤ ∑ j, r j := Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)
    apply (div_le_iff₀ hai).mp
    exact hl.trans (by linarith only [hs])

noncomputable def Weighting.residual {N : ℕ} {G : GraphModel N} (W : Weighting G)
    (c : ℝ) (h : ∀ u v, W.w u v ≤ c * G.w u v) : Weighting G where
  w u v := c * G.w u v - W.w u v
  nonneg u v := sub_nonneg.mpr (h u v)
  symm u v := by rw [G.symm u v,W.symm u v]
  diag u := by simp [G.diag,W.diag]

theorem cutCost_residual {N : ℕ} {G : GraphModel N} (W : Weighting G)
    (c : ℝ) (h : ∀ u v, W.w u v ≤ c * G.w u v)
    (A : Finset (Fin G.numVerts)) :
    cutCost (W.residual c h).graph A = c * cutCost G A - cutCost W.graph A := by
  simp only [cutCost,Weighting.graph,Weighting.residual]
  simp_rw [Finset.sum_sub_distrib,← Finset.mul_sum]

/-- Every assignment in a min-cut cell can be subtracted from a sufficiently
large multiple of its interior representative, preserving its minimizing cuts. -/
theorem sameCell_residual {N : ℕ} (G : GraphModel N) (W : Weighting G)
    (hcell : SameMinCutCell G W) :
    ∃ (c : ℝ) (_hc : 0 < c) (hdom : ∀ u v, W.w u v ≤ c * G.w u v),
      ∀ X, entropy (W.residual c hdom).graph X = c * entropy G X - entropy W.graph X := by
  classical
  let P := Finset (Fin (N+1))
  let Q := Finset (Fin G.numVerts)
  let a : (Fin G.numVerts × Fin G.numVerts) ⊕ (P × Q) → ℝ :=
    Sum.elim (fun uv => G.w uv.1 uv.2)
      (fun xc => if cutFeasible G xc.1 xc.2 then cutCost G xc.2 - entropy G xc.1 else 0)
  let b : (Fin G.numVerts × Fin G.numVerts) ⊕ (P × Q) → ℝ :=
    Sum.elim (fun uv => W.w uv.1 uv.2)
      (fun xc => if cutFeasible G xc.1 xc.2 then cutCost W.graph xc.2 - entropy W.graph xc.1 else 0)
  have ha : ∀ i, 0 ≤ a i := by
    rintro (⟨u,v⟩ | ⟨X,C⟩)
    · exact G.nonneg u v
    · dsimp [a]; split
      · exact sub_nonneg.mpr (entropy_le (by assumption))
      · exact le_rfl
  have hb : ∀ i, 0 ≤ b i := by
    rintro (⟨u,v⟩ | ⟨X,C⟩)
    · exact W.nonneg u v
    · dsimp [b]; split
      · exact sub_nonneg.mpr (entropy_le (G := W.graph) (by assumption))
      · exact le_rfl
  have hz : ∀ i, a i = 0 → b i = 0 := by
    rintro (⟨u,v⟩ | ⟨X,C⟩) h
    · change G.w u v = 0 at h
      have hw : ¬ 0 < W.w u v := by
        intro hp
        have hp' : (support W.graph).Adj u v := hp
        rw [hcell.1] at hp'
        change 0 < G.w u v at hp'
        exact (ne_of_gt hp') h
      exact le_antisymm (le_of_not_gt hw) (W.nonneg u v)
    · dsimp [a,b] at h ⊢
      by_cases hf : cutFeasible G X C
      · simp only [ite_eq_left hf] at h ⊢
        exact sub_eq_zero.mpr ((hcell.2 X C hf).mpr (sub_eq_zero.mp h))
      · simp only [ite_eq_right hf]
  obtain ⟨c,hc,hd⟩ := finite_positive_dominance a b ha hb hz
  have hdom : ∀ u v, W.w u v ≤ c * G.w u v := fun u v => hd (Sum.inl (u,v))
  refine ⟨c,hc,hdom,?_⟩
  intro X
  obtain ⟨A,hA,hval⟩ := exists_min (G := G) X
  have hval' := (hcell.2 X A hA).mpr hval
  have hAcost : cutCost (W.residual c hdom).graph A = c * entropy G X - entropy W.graph X := by
    rw [cutCost_residual,hval,hval']
  apply le_antisymm
  · rw [← hAcost]; exact entropy_le (G := (W.residual c hdom).graph) hA
  · obtain ⟨C,hC,heC⟩ := exists_min (G := (W.residual c hdom).graph) X
    have hh := hd (Sum.inr (X,C))
    change cutFeasible G X C at hC
    simp only [a,b,Sum.elim_inr,ite_eq_left hC] at hh
    rw [← heC,cutCost_residual]
    nlinarith only [hh]

/-- Extremality is inherited by all representatives of the same min-cut cell. -/
theorem sameCell_entropy_on_ray {N : ℕ} (G : GraphModel N) (W : Weighting G)
    (hcell : SameMinCutCell G W) (hext : IsExtremeRayHEC N (entropy G)) :
    ∃ c ≥ 0, ∀ X, entropy W.graph X = c * entropy G X := by
  obtain ⟨c,hc,hd,he⟩ := sameCell_residual G W hcell
  have hext' := extreme_scale hext c hc
  have hsum : ∀ X, c * entropy G X = entropy W.graph X + entropy (W.residual c hd).graph X := by
    intro X; rw [he]; ring
  obtain ⟨a,ha,_,_,hA,_⟩ := hext'.2 (entropy W.graph) (entropy (W.residual c hd).graph)
    ⟨W.graph,fun _ => rfl⟩ ⟨(W.residual c hd).graph,fun _ => rfl⟩ hsum
  refine ⟨a*c,mul_nonneg ha hc.le,?_⟩
  intro X; rw [hA]; ring

end
end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
