/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Operator/L2Domain
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: L2Domain. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Operator.Sobolev
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

set_option autoImplicit false
noncomputable section
open Set MeasureTheory SimpleGraph PinedaMetric
open scoped Sym2 BigOperators
namespace Pineda42339

variable {V : Type*} {G : SimpleGraph V}
variable {w : Sym2 V → ℝ}

abbrev edgeMeasure (w : Sym2 V → ℝ) (e : G.edgeSet) : Measure ℝ :=
  volume.restrict (Icc 0 (w e.val))

/-- The real quantum graph Hilbert carrier, with one Lebesgue interval per
unoriented graph edge. A finite product is the finite direct sum. -/
abbrev GraphL2 (G : SimpleGraph V) (w : Sym2 V → ℝ) :=
  ∀ e : G.edgeSet, Lp ℝ 2 (edgeMeasure w e)

theorem memLp_of_continuousOn_Icc {L : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) : MemLp g 2 (volume.restrict (Icc 0 L)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_mem measurableSet_Icc).mono hC)

variable [Fintype V] [DecidableRel G.Adj]
variable (ht : G.IsTree)
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

def canonicalValue (u : Realization ht w → ℝ) (e : G.edgeSet) : ℝ → ℝ :=
  edgeValues ht hw u (ends_adj e)

/-- A domain representative for the finite Kirchhoff Laplacian. On each
edge both the value and the first derivative have absolutely continuous
representatives, the second derivative is square integrable, vertex values
agree, and the outbound first-derivative traces sum to zero. -/
structure KirchhoffDomain (f : GraphL2 G w) where
  value : Realization ht w → ℝ
  slope : ∀ {x y : V}, G.Adj x y → ℝ → ℝ
  value_ac : ∀ {x y : V} (h : G.Adj x y),
    AbsolutelyContinuousOnInterval (edgeValues ht hw value h) 0 (w s(x,y))
  slope_ac : ∀ {x y : V} (h : G.Adj x y),
    AbsolutelyContinuousOnInterval (slope h) 0 (w s(x,y))
  value_ae : ∀ {x y : V} (h : G.Adj x y),
    deriv (edgeValues ht hw value h) =ᵐ[volume.restrict (Icc 0 (w s(x,y)))] slope h
  kirchhoff : ∀ v, ∑ y : G.neighborSet v, slope y.property 0 = 0
  represents : ∀ e, (f e : ℝ → ℝ) =ᵐ[edgeMeasure w e] canonicalValue ht hw value e
  second_mem : ∀ e, MemLp (fun t => -deriv (slope (ends_adj e)) t) 2 (edgeMeasure w e)

namespace KirchhoffDomain
variable {ht hw} {f : GraphL2 G w}

def laplacian (U : KirchhoffDomain ht hw f) : GraphL2 G w :=
  fun e => (U.second_mem e).toLp (fun t => -deriv (U.slope (ends_adj e)) t)

theorem laplacian_rep (U : KirchhoffDomain ht hw f) (e : G.edgeSet) :
    (U.laplacian e : ℝ → ℝ) =ᵐ[edgeMeasure w e] fun t => -deriv (U.slope (ends_adj e)) t :=
  (U.second_mem e).coeFn_toLp

theorem firstDeriv (U : KirchhoffDomain ht hw f) {x y : V} (h : G.Adj x y)
    (t : ℝ) (hi : t ∈ Icc 0 (w s(x,y))) :
    HasDerivWithinAt (edgeValues ht hw U.value h) (U.slope h t) (Icc 0 (w s(x,y))) t :=
  closed_interval_derivative_of_ac (hw _ h).le (U.value_ac h)
    (by simpa only [uIcc_of_le (hw s(x,y) h).le] using (U.slope_ac h).continuousOn) (U.value_ae h) t hi

theorem canonical_second_ae (U : KirchhoffDomain ht hw f) {ev : ℝ}
    (h : U.laplacian = ev • f) (e : G.edgeSet) :
    deriv (U.slope (ends_adj e)) =ᵐ[edgeMeasure w e] fun t => -ev * canonicalValue ht hw U.value e t := by
  have he : U.laplacian e = ev • f e := congrFun h e
  have h' := U.laplacian_rep e
  rw [he] at h'
  filter_upwards [h', Lp.coeFn_smul ev (f e), U.represents e] with t ht' hs hv
  rw [hs, Pi.smul_apply, smul_eq_mul, hv] at ht'
  linarith

theorem canonical_second (U : KirchhoffDomain ht hw f) {ev : ℝ}
    (h : U.laplacian = ev • f) (e : G.edgeSet) (t : ℝ)
    (hi : t ∈ Icc 0 (w s((ends e).1,(ends e).2))) :
    HasDerivWithinAt (U.slope (ends_adj e)) (-ev * canonicalValue ht hw U.value e t)
      (Icc 0 (w s((ends e).1,(ends e).2))) t := by
  have h' := U.canonical_second_ae h e
  change deriv (U.slope (ends_adj e)) =ᵐ[volume.restrict (Icc 0 (w e.val))] _ at h'
  have h'' : deriv (U.slope (ends_adj e)) =ᵐ[volume.restrict (Icc 0 (w s((ends e).1,(ends e).2)))]
      (fun t => -ev * edgeValues ht hw U.value (ends_adj e) t) := by
    have he := congrArg (fun l : ℝ => volume.restrict (Icc 0 l)) (congrArg w (ends_eq e))
    rw [he]
    exact h'
  exact (closed_interval_eigen_derivatives (hw _ (ends_adj e)).le (U.value_ac (ends_adj e))
    (U.slope_ac (ends_adj e)) (U.value_ae (ends_adj e)) h'').2 t hi

theorem slope_reverse (U : KirchhoffDomain ht hw f) {x y : V} (h : G.Adj x y)
    (t : ℝ) (hI : t ∈ Icc 0 (w s(x,y))) :
    U.slope h.symm (w s(x,y)-t) = - U.slope h t := by
  let l := w s(x,y)
  have hw' : w s(y,x) = l := congrArg w Sym2.eq_swap
  have hm : MapsTo (fun s : ℝ => l-s) (Icc 0 l) (Icc 0 (w s(y,x))) := by
    rw [hw']
    exact fun s hs => ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have hd := (U.firstDeriv h.symm (l-t) (hm hI)).comp t
    (((hasDerivAt_id t).const_sub l).hasDerivWithinAt) hm
  have hd' := hd.congr_of_mem (fun t ht' => (edgeValues_reverse ht hw U.value h t ht').symm) hI
  have hdiff := uniqueDiffOn_Icc (hw _ h) t hI
  have he := (hd'.derivWithin hdiff).symm.trans ((U.firstDeriv h t hI).derivWithin hdiff)
  linarith

theorem second_of_reverse (U : KirchhoffDomain ht hw f) {ev : ℝ} {x y : V} (h : G.Adj x y)
    (hd : ∀ t ∈ Icc 0 (w s(x,y)), HasDerivWithinAt (U.slope h)
      (-ev * edgeValues ht hw U.value h t) (Icc 0 (w s(x,y))) t) :
    ∀ t ∈ Icc 0 (w s(y,x)), HasDerivWithinAt (U.slope h.symm)
      (-ev * edgeValues ht hw U.value h.symm t) (Icc 0 (w s(y,x))) t := by
  intro t ht'
  let l := w s(y,x)
  have hw' : w s(x,y) = l := congrArg w Sym2.eq_swap
  have hm : MapsTo (fun s : ℝ => l-s) (Icc 0 l) (Icc 0 (w s(x,y))) := by
    rw [hw']
    exact fun s hs => ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have he := ((hd (l-t) (hm ht')).comp t (((hasDerivAt_id t).const_sub l).hasDerivWithinAt) hm).neg
  have hfun (z : ℝ) (hz : z ∈ Icc 0 l) : U.slope h.symm z = (-(U.slope h ∘ fun s => l-s)) z := by
    have hr := U.slope_reverse h.symm z hz
    change U.slope h (l-z) = -U.slope h.symm z at hr
    change U.slope h.symm z = -U.slope h (l-z)
    linarith
  have hr := he.congr_of_mem hfun ht'
  have hv := edgeValues_reverse ht hw U.value h.symm t ht'
  change edgeValues ht hw U.value h (l-t) = edgeValues ht hw U.value h.symm t at hv
  convert hr using 1
  rw [hv]
  ring

def toClassical (U : KirchhoffDomain ht hw f) {ev : ℝ}
    (hOp : U.laplacian = ev • f) : ClassicalGraphEigenfunction ht hw U.value ev where
  slope := U.slope
  valueDeriv h := U.firstDeriv h
  slopeDeriv {x y} h := by
    have he : ∃ e : G.edgeSet, s((ends e).1,(ends e).2) = s(x,y) :=
      ⟨⟨s(x,y),h⟩, ends_eq ⟨s(x,y),h⟩⟩
    obtain ⟨e,he⟩ := he
    rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · subst x
      subst y
      exact U.canonical_second hOp e
    · subst x
      subst y
      exact U.second_of_reverse (ends_adj e) (U.canonical_second hOp e)
  kirchhoff := U.kirchhoff

theorem value_nonzero_of_L2_nonzero (U : KirchhoffDomain ht hw f) (hf : f ≠ 0) :
    ∃ x, U.value x ≠ 0 := by
  by_contra! h
  apply hf
  funext e
  apply Lp.ext
  have hz : canonicalValue ht hw U.value e = 0 := funext fun _ => h _
  have hr := U.represents e
  rw [hz] at hr
  exact hr.trans (Lp.coeFn_zero ℝ 2 (edgeMeasure w e)).symm

end KirchhoffDomain
end Pineda42339
