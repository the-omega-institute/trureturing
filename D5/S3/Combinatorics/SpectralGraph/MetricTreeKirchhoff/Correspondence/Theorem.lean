/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Theorem
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Theorem. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Reverse

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339

variable {V : Type*} {G : SimpleGraph V} {a b : V} {s : G.Walk a b}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable (ht : G.IsTree) {w : Sym2 V → ℝ}
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

theorem GraphLayout.classicalSpectrum_eq
    (hs : s.IsPath) (hn : ¬s.Nil) (ha : G.degree a = 1) (hb : G.degree b = 1)
    (hd : ∀ x y, treeDist ht w x y ≤ walkLength w s)
    (hbranch : ∀ v, 3 ≤ G.degree v → v ∈ s.support)
    (A : GraphLayout w (componentPath ht s hbranch)) :
    SpinalMode.ClassicalEigenvalues A.data.last A.data.xs = GraphMode.positiveSpectrum ht hw := by
  ext ev
  constructor
  · rintro ⟨k,hk,rfl,m,hN,hK,hnz⟩
    obtain ⟨hN,hK⟩ := (m.classical_iff hk.ne').1 ⟨hN,hK⟩
    have hsqrt : Real.sqrt (k^2) = k := Real.sqrt_sq hk.le
    obtain ⟨f,hf⟩ := A.expand_mode ht hw hs hn ha hb hd hbranch m hN hK
    have he : ∃ p, m.valueAt p ≠ 0 := by
      simpa only [not_forall] using mt (m.allZero_iff_valueAt fun e he => (A.data.gaps_pos e he).le).2 hnz
    obtain ⟨p,hp⟩ := he
    refine ⟨sq_pos_of_pos hk,?_⟩
    rw [hsqrt]
    exact ⟨f,A.toPoint p,by rwa [hf]⟩
  · rintro ⟨hev,f,x,hx⟩
    obtain ⟨m,hm,hval⟩ := f.suppress_layout ht hw hs hn ha hb hd hbranch A
    have hk := Real.sqrt_pos.2 hev
    obtain ⟨hN,hK⟩ := (m.classical_iff hk.ne').2 hm
    obtain ⟨p,rfl⟩ := A.toPoint_surjective (ht := ht) (hw := hw) hs x
    refine ⟨Real.sqrt ev,hk,(Real.sq_sqrt hev.le).symm,m,hN,hK,?_⟩
    intro hz
    exact hx ((hval p).trans ((m.allZero_iff_valueAt fun e he => (A.data.gaps_pos e he).le).1 hz p))

theorem GraphLayout.exists_first_graph_eigenvalue
    (hs : s.IsPath) (hn : ¬s.Nil) (ha : G.degree a = 1) (hb : G.degree b = 1)
    (hd : ∀ x y, treeDist ht w x y ≤ walkLength w s)
    (hbranch : ∀ v, 3 ≤ G.degree v → v ∈ s.support)
    (A : GraphLayout w (componentPath ht s hbranch)) :
    ∃ ev, IsLeast (GraphMode.positiveSpectrum ht hw) ev := by
  rw [← A.classicalSpectrum_eq ht hw hs hn ha hb hd hbranch]
  obtain ⟨k,hk⟩ := SpinalMode.exists_first_frequency A.data.last_pos A.data.gaps_pos
    A.fits_total A.data.occupied
  exact ⟨k^2,(SpinalMode.isLeast_classicalEigenvalues_iff hk.1.1).2 hk⟩

/-- For the original finite tree with the glued path metric, every opposite
extremum pair of every nonzero first positive classical Kirchhoff eigenfunction
is diametral. The graph walk and layout are recovered from the given geodesic. -/
theorem first_graph_eigenfunction_all_extrema
    {D : ℝ} (hD : 0 < D)
    (γ : Icc 0 D → Realization ht w) (hγ : Isometry γ)
    (hbound : ∀ P Q : Realization ht w, dist P Q ≤ D)
    (hbranch : ∀ v, 3 ≤ G.degree v → vertex ht w v ∈ range γ)
    {ev : ℝ} (hfirst : IsLeast (GraphMode.positiveSpectrum ht hw) ev)
    (f : GraphMode (G := G) w (Real.sqrt ev))
    (hne : ∃ x, f.valueOn ht hw x ≠ 0)
    (p q : Realization ht w)
    (hp : ∀ r, f.valueOn ht hw r ≤ f.valueOn ht hw p)
    (hq : ∀ r, f.valueOn ht hw q ≤ f.valueOn ht hw r) :
    dist p q = Metric.diam (univ : Set (Realization ht w)) := by
  obtain ⟨a,b,_,_,s,hs,hn,_,hd,hbranch,ha,hb⟩ :=
    diametral_walk_from_interval ht w hw hD γ hγ hbound hbranch
  obtain ⟨A⟩ := graphLayout_exists (ht := ht) (hw := hw) hs hn hd (componentPath ht s hbranch)
  exact first_graph_eigenfunction_of_spectral_inclusion ht hw hs hn ha hb hd hbranch A
    (A.classicalSpectrum_eq ht hw hs hn ha hb hd hbranch).le hfirst f hne p q hp hq

end Pineda42339
