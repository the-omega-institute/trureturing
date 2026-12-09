/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: First real L² Kirchhoff eigenvalue and all opposite extrema on a finite metric tree with a diametral spine. -/

/-
proof_shape: content
admission_basis: open-problem-resolution (#42339, Proved)
Source: Pineda Montoya et al., arXiv:2612.02764v1, Question 9.2.
-/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Operator.Topology

set_option autoImplicit false
noncomputable section
open Set MeasureTheory SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339

variable {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
variable [Fintype V] [DecidableRel G.Adj]
variable (ht : G.IsTree)
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

/-- The finite real L² Kirchhoff operator on its Sobolev domain. -/
def kirchhoffLaplacian (f : {f : GraphL2 G w // Nonempty (KirchhoffDomain ht hw f)}) :
    GraphL2 G w :=
  (Classical.choice f.property).laplacian

theorem KirchhoffDomain.kirchhoffLaplacian_eq {f : GraphL2 G w} (U : KirchhoffDomain ht hw f) :
    kirchhoffLaplacian ht hw ⟨f,⟨U⟩⟩ = U.laplacian :=
  (Classical.choice (show Nonempty (KirchhoffDomain ht hw f) from ⟨U⟩)).laplacian_unique U

theorem l2PositiveSpectrum_eq_operator :
    l2PositiveSpectrum ht hw =
      {ev | 0 < ev ∧ ∃ f : {f : GraphL2 G w // Nonempty (KirchhoffDomain ht hw f)},
        f.val ≠ 0 ∧ kirchhoffLaplacian ht hw f = ev • f.val} := by
  ext ev
  constructor
  · rintro ⟨hev,f,U,hf,hOp⟩
    exact ⟨hev,⟨f,⟨U⟩⟩,hf,(U.kirchhoffLaplacian_eq ht hw).trans hOp⟩
  · rintro ⟨hev,⟨f,⟨U⟩⟩,hf,hOp⟩
    exact ⟨hev,f,U,hf,(U.kirchhoffLaplacian_eq ht hw).symm.trans hOp⟩

section
variable {D : ℝ} (hD : 0 < D)
variable (γ : Icc 0 D → Realization ht w) (hγ : Isometry γ)
variable (hbound : ∀ P Q : Realization ht w, dist P Q ≤ D)
variable (hbranch : ∀ v, 3 ≤ G.degree v → vertex ht w v ∈ range γ)

include hD hγ hbound hbranch in
theorem diametral_tree_exists_first_l2_eigenvalue :
    ∃ ev, IsLeast (l2PositiveSpectrum ht hw) ev := by
  classical
  obtain ⟨a,b,_,_,s,hs,hn,_,hd,hbranch,ha,hb⟩ :=
    diametral_walk_from_interval ht w hw hD γ hγ hbound hbranch
  have hEdges : ∃ x y, G.Adj x y := ⟨a,s.snd,s.adj_snd hn⟩
  obtain ⟨A⟩ := graphLayout_exists (ht := ht) (hw := hw) hs hn hd (componentPath ht s hbranch)
  rw [l2PositiveSpectrum_eq ht hw hEdges,physicalPositiveSpectrum_eq ht hw]
  exact A.exists_first_graph_eigenvalue ht hw hs hn ha hb hd hbranch

include hD hγ hbound hbranch in
/-- Pineda et al., Question 9.2, for the actual finite real metric tree
and its L² Kirchhoff Laplacian. Extrema use the continuous representative
on the graph, whose values include all the vertex traces. -/
theorem first_l2_kirchhoff_eigenfunction_all_extrema
    {ev : ℝ} (hfirst : IsLeast (l2PositiveSpectrum ht hw) ev)
    {f : GraphL2 G w} (U : KirchhoffDomain ht hw f) (hf : f ≠ 0)
    (hOp : kirchhoffLaplacian ht hw ⟨f,⟨U⟩⟩ = ev • f)
    (p q : Realization ht w)
    (hp : ∀ r, U.value r ≤ U.value p) (hq : ∀ r, U.value q ≤ U.value r) :
    dist p q = Metric.diam (univ : Set (Realization ht w)) := by
  obtain ⟨a,b,_,_,s,_,hn,_,_,_,_,_⟩ :=
    diametral_walk_from_interval ht w hw hD γ hγ hbound hbranch
  have hEdges : ∃ x y, G.Adj x y := ⟨a,s.snd,s.adj_snd hn⟩
  rw [l2PositiveSpectrum_eq ht hw hEdges] at hfirst
  exact first_physical_eigenfunction_all_extrema ht hw hD γ hγ hbound hbranch hfirst
    (U.toClassical ((U.kirchhoffLaplacian_eq ht hw).symm.trans hOp))
    (U.value_nonzero_of_L2_nonzero hf) p q hp hq

end

end Pineda42339
