/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Operator/Physical
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Physical. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Operator.Regularity

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric
open scoped Sym2 BigOperators
namespace Pineda42339

variable {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [DecidableRel G.Adj]
variable (ht : G.IsTree) {w : Sym2 V → ℝ}
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

def edgeValues (u : Realization ht w → ℝ) {x y : V} (h : G.Adj x y) (t : ℝ) : ℝ :=
  u (edge ht w h (projIcc 0 (w s(x,y)) (hw _ h).le t))

omit [Fintype V] [DecidableRel G.Adj] in
theorem edgeValues_on (u : Realization ht w → ℝ) {x y : V} (h : G.Adj x y)
    (t : Icc 0 (w s(x,y))) : edgeValues ht hw u h t.val = u (edge ht w h t) := by
  have he : projIcc 0 (w s(x,y)) (hw _ h).le t.val = t := by
    apply Subtype.ext
    rw [coe_projIcc,min_eq_right t.property.2,max_eq_right t.property.1]
  rw [edgeValues,he]

omit [Fintype V] [DecidableRel G.Adj] in
theorem edgeValues_zero (u : Realization ht w → ℝ) {x y : V} (h : G.Adj x y) :
    edgeValues ht hw u h 0 = u (vertex ht w x) := by
  rw [edgeValues_on ht hw u h (⟨0,le_rfl,(hw _ h).le⟩ : Icc 0 (w s(x,y))),edge_zero_vertex ht w hw]

omit [Fintype V] [DecidableRel G.Adj] in
theorem edgeValues_reverse (u : Realization ht w → ℝ) {x y : V}
    (h : G.Adj x y) (t : ℝ) (hI : t ∈ Icc 0 (w s(x,y))) :
    edgeValues ht hw u h.symm (w s(x,y)-t) = edgeValues ht hw u h t := by
  have hw' : w s(y,x) = w s(x,y) := congrArg w Sym2.eq_swap
  have hr : w s(x,y)-t ∈ Icc 0 (w s(y,x)) := by
    rw [hw']
    exact ⟨sub_nonneg.mpr hI.2,sub_le_self _ hI.1⟩
  rw [edgeValues_on ht hw u h.symm ⟨_,hr⟩,edgeValues_on ht hw u h ⟨t,hI⟩]
  exact congrArg u (edge_reverse ht w h ⟨t,hI⟩)

/-- The real edgewise classical differential equation on the original graph.
At each oriented start, the derivative is the outward derivative at that vertex. -/
structure ClassicalGraphEigenfunction (u : Realization ht w → ℝ) (ev : ℝ) where
  slope : ∀ {x y : V}, G.Adj x y → ℝ → ℝ
  valueDeriv : ∀ {x y : V} (h : G.Adj x y) t (_hi : t ∈ Icc 0 (w s(x,y))),
    HasDerivWithinAt (edgeValues ht hw u h) (slope h t) (Icc 0 (w s(x,y))) t
  slopeDeriv : ∀ {x y : V} (h : G.Adj x y) t (_hi : t ∈ Icc 0 (w s(x,y))),
    HasDerivWithinAt (slope h) (-ev * edgeValues ht hw u h t) (Icc 0 (w s(x,y))) t
  kirchhoff : ∀ v, ∑ y : G.neighborSet v, slope y.property 0 = 0

namespace ClassicalGraphEigenfunction
variable {ht hw}
variable {u : Realization ht w → ℝ} {ev : ℝ}
variable (U : ClassicalGraphEigenfunction ht hw u ev)

theorem slope_reverse {x y : V} (h : G.Adj x y) (t : ℝ) (hI : t ∈ Icc 0 (w s(x,y))) :
    U.slope h.symm (w s(x,y)-t) = - U.slope h t := by
  let l := w s(x,y)
  have hw' : w s(y,x) = l := congrArg w Sym2.eq_swap
  have hm : MapsTo (fun s : ℝ => l-s) (Icc 0 l) (Icc 0 (w s(y,x))) := by
    rw [hw']
    exact fun s hs => ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have hd := (U.valueDeriv h.symm (l-t) (hm hI)).comp t
    (((hasDerivAt_id t).const_sub l).hasDerivWithinAt) hm
  have hd' := hd.congr_of_mem (fun t ht' => (edgeValues_reverse ht hw u h t ht').symm) hI
  have hdiff := uniqueDiffOn_Icc (hw _ h) t hI
  have he := (hd'.derivWithin hdiff).symm.trans ((U.valueDeriv h t hI).derivWithin hdiff)
  linarith

def toMode (hev : 0 < ev) : GraphMode (G := G) w (Real.sqrt ev) where
  vertexValue := u ∘ vertex ht w
  profile {x y} h :=
    CauchyEdge.ofClassical (Real.sqrt_pos.2 hev).ne' (edgeValues ht hw u h) (U.slope h)
      (U.valueDeriv h) (by simp only [Real.sq_sqrt hev.le]; exact U.slopeDeriv h)
  starts h := edgeValues_zero ht hw u h
  reverse h t hi := by
    apply Prod.ext
    · exact edgeValues_reverse ht hw u h t hi
    · change -U.slope h.symm (_-t) / Real.sqrt ev = -(-U.slope h t / Real.sqrt ev)
      rw [U.slope_reverse h t hi]
      ring
  kirchhoff v := by
    simp only [CauchyEdge.ofClassical]
    rw [← Finset.sum_div, Finset.sum_neg_distrib, U.kirchhoff, neg_zero, zero_div]

theorem toMode_valueOn (hev : 0 < ev) : (U.toMode hev).valueOn ht hw = u := by
  funext P
  obtain ⟨Q,rfl⟩ := (normalEquiv ht w hw).surjective P
  rcases Q with x | ⟨e,t⟩
  · exact (U.toMode hev).valueOn_vertex ht hw x
  · let T : Icc 0 (w s((ends e).1,(ends e).2)) := ⟨t.val,t.property.1.le,by rw [ends_eq e]; exact t.property.2.le⟩
    exact ((U.toMode hev).valueOn_edge ht hw (ends_adj e) T).trans (edgeValues_on ht hw u (ends_adj e) T)

end ClassicalGraphEigenfunction

namespace GraphMode

theorem physical_eigenfunction {k : ℝ} (f : GraphMode (G := G) w k) :
    Nonempty (ClassicalGraphEigenfunction ht hw (f.valueOn ht hw) (k^2)) := by
  have heq {x y : V} (h : G.Adj x y) (t : ℝ) (ht' : t ∈ Icc 0 (w s(x,y))) :
      edgeValues ht hw (f.valueOn ht hw) h t = (f.profile h).value t :=
    (edgeValues_on ht hw _ h ⟨t,ht'⟩).trans (f.valueOn_edge ht hw h ⟨t,ht'⟩)
  refine ⟨⟨fun h => (f.profile h).slope, ?_, ?_, f.kirchhoff_physical⟩⟩
  · intro x y h t hI
    exact ((f.profile h).valueDeriv t hI).congr_of_mem (heq h) hI
  · intro x y h t hI
    rw [heq h t hI]
    exact (f.profile h).slope_deriv hI

end GraphMode

def physicalPositiveSpectrum : Set ℝ :=
  {ev | 0 < ev ∧ ∃ u : Realization ht w → ℝ, Nonempty (ClassicalGraphEigenfunction ht hw u ev) ∧ ∃ x, u x ≠ 0}

theorem physicalPositiveSpectrum_eq :
    physicalPositiveSpectrum ht hw = GraphMode.positiveSpectrum ht hw := by
  ext ev
  constructor
  · rintro ⟨hev,u,⟨U⟩,hne⟩
    exact ⟨hev,U.toMode hev,by rwa [U.toMode_valueOn hev]⟩
  · rintro ⟨hev,f,hne⟩
    have h := f.physical_eigenfunction ht hw
    rw [Real.sq_sqrt hev.le] at h
    exact ⟨hev,f.valueOn ht hw,h,hne⟩

theorem first_physical_eigenfunction_all_extrema
    {D : ℝ} (hD : 0 < D) (γ : Icc 0 D → Realization ht w) (hγ : Isometry γ)
    (hbound : ∀ P Q : Realization ht w, dist P Q ≤ D)
    (hbranch : ∀ v, 3 ≤ G.degree v → vertex ht w v ∈ range γ)
    {ev : ℝ} (hfirst : IsLeast (physicalPositiveSpectrum ht hw) ev)
    {u : Realization ht w → ℝ} (U : ClassicalGraphEigenfunction ht hw u ev)
    (hne : ∃ x, u x ≠ 0) (p q : Realization ht w)
    (hp : ∀ r, u r ≤ u p) (hq : ∀ r, u q ≤ u r) :
    dist p q = Metric.diam (univ : Set (Realization ht w)) := by
  classical
  have hev : 0 < ev := hfirst.1.1
  rw [physicalPositiveSpectrum_eq ht hw] at hfirst
  exact first_graph_eigenfunction_all_extrema ht hw hD γ hγ hbound hbranch hfirst
    (U.toMode hev) (by rwa [U.toMode_valueOn hev]) p q
    (by rwa [U.toMode_valueOn hev]) (by rwa [U.toMode_valueOn hev])

end Pineda42339
