/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Operator/Topology
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Topology. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Operator.L2

set_option autoImplicit false
noncomputable section
open Set MeasureTheory SimpleGraph PinedaMetric
open scoped Sym2
namespace Pineda42339

variable {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
variable [Fintype V] [DecidableRel G.Adj]
variable (ht : G.IsTree)
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

omit [DecidableRel G.Adj] in
def canonicalEdge (e : G.edgeSet) (t : Icc 0 (w e.val)) : Realization ht w :=
  edge ht w (ends_adj e) ⟨t.val,t.property.1,by rw [ends_eq e]; exact t.property.2⟩

omit [DecidableRel G.Adj] in
include hw in
theorem canonicalEdge_isometry (e : G.edgeSet) : Isometry (canonicalEdge ht e (w := w)) :=
  Isometry.of_dist_eq fun p q => edge_dist ht w hw (ends_adj e) ⟨p.val,p.property.1,by rw [ends_eq e]; exact p.property.2⟩
    ⟨q.val,q.property.1,by rw [ends_eq e]; exact q.property.2⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem canonicalValue_chart (u : Realization ht w → ℝ) (e : G.edgeSet) (t : Icc 0 (w e.val)) :
    canonicalValue ht hw u e t.val = u (canonicalEdge ht e t) :=
  edgeValues_on ht hw u (ends_adj e) ⟨t.val,t.property.1,by rw [ends_eq e]; exact t.property.2⟩

omit [DecidableRel G.Adj] in
include hw in
theorem canonicalEdge_cover (hEdges : ∃ x y, G.Adj x y) (P : Realization ht w) :
    ∃ (e : G.edgeSet) (t : Icc 0 (w e.val)), canonicalEdge ht e t = P := by
  obtain ⟨Q,rfl⟩ := (normalEquiv ht w hw).surjective P
  rcases Q with v | ⟨e,t⟩
  · obtain ⟨a,b,hab⟩ := hEdges
    have hx : ∃ y, G.Adj v y := by
      by_cases ha : v = a
      · exact ⟨b,ha.symm ▸ hab⟩
      exact (mem_support G).mp (mem_support_of_reachable ha (ht.connected v a))
    obtain ⟨y,hy⟩ := hx
    let e : G.edgeSet := ⟨s(v,y),hy⟩
    rcases Sym2.eq_iff.mp (ends_eq e) with ⟨hv,_⟩ | ⟨_,hv⟩
    · refine ⟨e,⟨0,le_rfl,(hw _ e.property).le⟩,?_⟩
      exact (edge_zero_vertex ht w hw (ends_adj e)).trans (congrArg (vertex ht w) hv)
    · refine ⟨e,⟨w e.val,(hw _ e.property).le,le_rfl⟩,?_⟩
      have he := congrArg w (ends_eq e)
      have h' : canonicalEdge ht e ⟨w e.val,(hw _ e.property).le,le_rfl⟩ =
          edge ht w (ends_adj e) ⟨w s((ends e).1,(ends e).2),(hw _ (ends_adj e)).le,le_rfl⟩ :=
        congrArg (edge ht w (ends_adj e)) (Subtype.ext he.symm)
      exact h'.trans ((edge_length_vertex ht w hw (ends_adj e)).trans (congrArg (vertex ht w) hv))
  · exact ⟨e,⟨t.val,t.property.1.le,t.property.2.le⟩,rfl⟩

namespace KirchhoffDomain
variable {ht hw} {f : GraphL2 G w}

theorem representative_unique (U T : KirchhoffDomain ht hw f)
    (hEdges : ∃ x y, G.Adj x y) : U.value = T.value := by
  funext p
  obtain ⟨e,t,rfl⟩ := canonicalEdge_cover ht hw hEdges p
  rw [← canonicalValue_chart ht hw U.value e t, ← canonicalValue_chart ht hw T.value e t]
  exact U.canonical_eqOn T e t.property

theorem continuous_value (U : KirchhoffDomain ht hw f)
    (hEdges : ∃ x y, G.Adj x y) : Continuous U.value := by
  classical
  rw [continuous_iff_isClosed]
  intro S hS
  let A (e : G.edgeSet) : Set (Icc 0 (w e.val)) :=
    (fun t => canonicalValue ht hw U.value e t.val) ⁻¹' S
  have ha (e : G.edgeSet) : IsCompact (A e) := by
    have he : IsClosed (A e) := hS.preimage (U.canonical_continuous e).domRestrict
    exact he.isCompact
  have hcover : U.value ⁻¹' S = ⋃ e, canonicalEdge ht e '' A e := by
    ext P
    constructor
    · intro hP
      obtain ⟨e,t,rfl⟩ := canonicalEdge_cover ht hw hEdges P
      exact mem_iUnion.2 ⟨e,t,by simpa only [A,mem_preimage,canonicalValue_chart] using hP,rfl⟩
    · intro hP
      obtain ⟨e,t,ht',rfl⟩ := mem_iUnion.1 hP
      change canonicalValue ht hw U.value e t.val ∈ S at ht'
      rwa [canonicalValue_chart] at ht'
  rw [hcover]
  exact isClosed_iUnion_of_finite (fun e => ((ha e).image (canonicalEdge_isometry ht hw e).continuous).isClosed)

theorem exists_global_extrema (U : KirchhoffDomain ht hw f)
    (hEdges : ∃ x y, G.Adj x y) :
    ∃ p q, (∀ r, U.value r ≤ U.value p) ∧ ∀ r, U.value q ≤ U.value r := by
  have hcomp : IsCompact (univ : Set (Realization ht w)) := by
    apply isCompact_iff_isCompact_univ.mp
    exact realization_isCompact ht w
  have hne : (univ : Set (Realization ht w)).Nonempty := by
    obtain ⟨v,_,_⟩ := hEdges
    exact ⟨vertex ht w v,mem_univ _⟩
  obtain ⟨p,_,hp⟩ := hcomp.exists_isMaxOn hne (U.continuous_value hEdges).continuousOn
  obtain ⟨q,_,hq⟩ := hcomp.exists_isMinOn hne (U.continuous_value hEdges).continuousOn
  exact ⟨p,q,fun r => hp (mem_univ r),fun r => hq (mem_univ r)⟩

end KirchhoffDomain
end Pineda42339
