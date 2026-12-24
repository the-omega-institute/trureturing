/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Operator/L2
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: L2. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Operator.L2Domain

set_option autoImplicit false
noncomputable section
open Set MeasureTheory SimpleGraph PinedaMetric
open scoped Sym2 BigOperators
namespace Pineda42339

variable {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
variable [Fintype V] [DecidableRel G.Adj]
variable (ht : G.IsTree)
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

namespace KirchhoffDomain
variable {ht hw} {f : GraphL2 G w}

theorem canonical_continuous (U : KirchhoffDomain ht hw f) (e : G.edgeSet) :
    ContinuousOn (canonicalValue ht hw U.value e) (Icc 0 (w e.val)) := by
  have h := (U.value_ac (ends_adj e)).continuousOn
  rw [uIcc_of_le (hw s((ends e).1,(ends e).2) (ends_adj e)).le] at h
  have he := congrArg (Icc (0 : ℝ)) (congrArg w (ends_eq e))
  rw [← he]
  exact h

theorem canonical_eqOn (U T : KirchhoffDomain ht hw f) (e : G.edgeSet) :
    EqOn (canonicalValue ht hw U.value e) (canonicalValue ht hw T.value e) (Icc 0 (w e.val)) :=
  Measure.eqOn_of_ae_eq ((U.represents e).symm.trans (T.represents e))
    (U.canonical_continuous e) (T.canonical_continuous e)
    (by rw [closure_interior_Icc (hw _ e.property).ne])

theorem laplacian_unique (U T : KirchhoffDomain ht hw f) : U.laplacian = T.laplacian := by
  funext e
  apply Lp.ext
  apply (U.laplacian_rep e).trans
  refine Filter.EventuallyEq.trans ?_ (T.laplacian_rep e).symm
  change (fun t => -deriv (U.slope (ends_adj e)) t) =ᵐ[volume.restrict (Icc 0 (w e.val))]
    fun t => -deriv (T.slope (ends_adj e)) t
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]
  have he := congrArg w (ends_eq e)
  have hE : EqOn (edgeValues ht hw U.value (ends_adj e)) (edgeValues ht hw T.value (ends_adj e))
      (Icc 0 (w s((ends e).1,(ends e).2))) := by
    rw [he]
    exact U.canonical_eqOn T e
  have heq : EqOn (U.slope (ends_adj e)) (T.slope (ends_adj e))
      (Icc 0 (w s((ends e).1,(ends e).2))) := by
    intro t hI
    have hdiff := uniqueDiffOn_Icc (hw s((ends e).1,(ends e).2) (ends_adj e)) t hI
    have hu := ((U.firstDeriv (ends_adj e) t hI).congr_of_mem hE.symm hI).derivWithin hdiff
    have hv := (T.firstDeriv (ends_adj e) t hI).derivWithin hdiff
    exact hu.symm.trans hv
  rw [he] at heq
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht'
  have hnear : U.slope (ends_adj e) =ᶠ[nhds t] T.slope (ends_adj e) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht') (fun r hr => heq (Ioo_subset_Icc_self hr))
  rw [hnear.deriv_eq]

theorem value_eq_zero_of_L2_zero (U : KirchhoffDomain ht hw f)
    (hEdges : ∃ x y, G.Adj x y) (hf : f = 0) : ∀ P, U.value P = 0 := by
  have hcan (e : G.edgeSet) : EqOn (canonicalValue ht hw U.value e) 0 (Icc 0 (w e.val)) := by
    have h := U.represents e
    have hz := congrFun hf e
    rw [hz] at h
    apply Measure.eqOn_of_ae_eq (h.symm.trans (Lp.coeFn_zero ℝ 2 (edgeMeasure w e)))
      (U.canonical_continuous e) continuousOn_const
    rw [closure_interior_Icc (hw _ e.property).ne]
  have hvertex (v : V) : U.value (vertex ht w v) = 0 := by
    obtain ⟨a,b,hab⟩ := hEdges
    have hx : ∃ y, G.Adj v y := by
      by_cases ha : v = a
      · exact ⟨b,ha.symm ▸ hab⟩
      exact (mem_support G).mp (mem_support_of_reachable ha (ht.connected v a))
    obtain ⟨y,hy⟩ := hx
    let e : G.edgeSet := ⟨s(v,y),hy⟩
    let X := (ends e).1
    let Y := (ends e).2
    have hl : 0 < w s(X,Y) := hw _ (ends_adj e)
    have h0 := hcan e (show 0 ∈ Icc 0 (w e.val) from ⟨le_rfl,(hw _ e.property).le⟩)
    have hL' : w s(X,Y) = w e.val := congrArg w (ends_eq e)
    have hL := hcan e (show w s(X,Y) ∈ Icc 0 (w e.val) from ⟨hl.le,hL'.le⟩)
    change edgeValues ht hw U.value (ends_adj e) 0 = 0 at h0
    change edgeValues ht hw U.value (ends_adj e) (w s(X,Y)) = 0 at hL
    rw [edgeValues_zero] at h0
    rw [edgeValues_on ht hw U.value (ends_adj e) (⟨w s(X,Y),hl.le,le_rfl⟩ : Icc 0 (w s(X,Y))),
      edge_length_vertex ht w hw] at hL
    rcases Sym2.eq_iff.mp (ends_eq e) with ⟨hv,_⟩ | ⟨_,hv⟩
    · exact (congrArg (U.value ∘ vertex ht w) hv).symm.trans h0
    · exact (congrArg (U.value ∘ vertex ht w) hv).symm.trans hL
  intro P
  obtain ⟨Q,rfl⟩ := (normalEquiv ht w hw).surjective P
  rcases Q with x | ⟨e,t⟩
  · exact hvertex x
  · let T : Icc 0 (w s((ends e).1,(ends e).2)) :=
      ⟨t.val,t.property.1.le,by rw [ends_eq e]; exact t.property.2.le⟩
    exact (edgeValues_on ht hw U.value (ends_adj e) T).symm.trans
      (hcan e ⟨t.property.1.le,t.property.2.le⟩)

end KirchhoffDomain

namespace SobolevGraphEigenfunction
variable {ht hw} {u : Realization ht w → ℝ} {ev : ℝ}

private theorem canonical_mem (U : SobolevGraphEigenfunction ht hw u ev) (e : G.edgeSet) :
    MemLp (canonicalValue ht hw u e) 2 (edgeMeasure w e) := by
  have hc := (U.value_ac (ends_adj e)).continuousOn
  rw [uIcc_of_le (hw s((ends e).1,(ends e).2) (ends_adj e)).le] at hc
  have he := congrArg (Icc (0 : ℝ)) (congrArg w (ends_eq e))
  rw [he] at hc
  exact memLp_of_continuousOn_Icc hc

def toL2 (U : SobolevGraphEigenfunction ht hw u ev) : GraphL2 G w :=
  fun e => (U.canonical_mem e).toLp _

private theorem second_ae_neg (U : SobolevGraphEigenfunction ht hw u ev) (e : G.edgeSet) :
    (fun t => -deriv (U.slope (ends_adj e)) t) =ᵐ[edgeMeasure w e]
      (fun t => ev * canonicalValue ht hw u e t) := by
  have h := U.slope_ae (ends_adj e)
  have he := congrArg (fun l : ℝ => volume.restrict (Icc 0 l)) (congrArg w (ends_eq e))
  rw [he] at h
  filter_upwards [h] with t ht'
  change -deriv (U.slope (ends_adj e)) t = ev * edgeValues ht hw u (ends_adj e) t
  rw [ht']
  ring

def toDomain (U : SobolevGraphEigenfunction ht hw u ev) : KirchhoffDomain ht hw U.toL2 where
  value := u
  slope := U.slope
  value_ac := U.value_ac
  slope_ac := U.slope_ac
  value_ae := U.value_ae
  kirchhoff := U.kirchhoff
  represents e := (U.canonical_mem e).coeFn_toLp
  second_mem e := MemLp.ae_eq (U.second_ae_neg e).symm (by
    change MemLp (ev • canonicalValue ht hw u e) 2 (edgeMeasure w e)
    exact (U.canonical_mem e).const_smul ev)

theorem laplacian_toDomain (U : SobolevGraphEigenfunction ht hw u ev) :
    U.toDomain.laplacian = ev • U.toL2 := by
  funext e
  apply Lp.ext
  have h := U.toDomain.laplacian_rep e
  have hr := U.toDomain.represents e
  have hs := Lp.coeFn_smul ev (U.toL2 e)
  filter_upwards [h, U.second_ae_neg e, hr, hs] with t ht' h2 hv hd
  change (U.toDomain.laplacian e : ℝ → ℝ) t = (ev • U.toL2 e : Lp ℝ 2 (edgeMeasure w e)) t
  rw [ht', hd, Pi.smul_apply,smul_eq_mul,hv]
  exact h2

end SobolevGraphEigenfunction

/-- Positive eigenvalues of the edgewise negative second derivative on the
Kirchhoff domain of the finite real L² graph. -/
def l2PositiveSpectrum : Set ℝ :=
  {ev | 0 < ev ∧ ∃ (f : GraphL2 G w) (U : KirchhoffDomain ht hw f), f ≠ 0 ∧ U.laplacian = ev • f}

theorem l2PositiveSpectrum_eq (hEdges : ∃ x y, G.Adj x y) :
    l2PositiveSpectrum ht hw = physicalPositiveSpectrum ht hw := by
  ext ev
  constructor
  · rintro ⟨hev,f,U,hf,hOp⟩
    exact ⟨hev,U.value,⟨U.toClassical hOp⟩,U.value_nonzero_of_L2_nonzero hf⟩
  · rintro ⟨hev,u,⟨U⟩,x,hx⟩
    let S := SobolevGraphEigenfunction.ofClassical U
    refine ⟨hev,S.toL2,S.toDomain,?_,S.laplacian_toDomain⟩
    exact fun h => hx (S.toDomain.value_eq_zero_of_L2_zero hEdges h x)

end Pineda42339
