/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Endpoint
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Endpoint. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Forward

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339

variable {V : Type*} {G : SimpleGraph V} {a b : V} {s : G.Walk a b}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable (ht : G.IsTree) {w : Sym2 V → ℝ}
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

omit [Fintype V] [DecidableRel G.Adj] in
theorem GraphLayout.fits_total {ps : ∀ C : OffComponent s, ComponentPath s C}
    (A : GraphLayout w ps) : FitsAlong (totalLength A.data.last A.data.xs) 0 A.data.xs := by
  rw [A.total]
  exact A.data.fits

theorem GraphMode.suppress_layout {k : ℝ} (f : GraphMode (G := G) w k)
    (hs : s.IsPath) (hn : ¬s.Nil) (ha : G.degree a = 1) (hb : G.degree b = 1)
    (hd : ∀ x y, treeDist ht w x y ≤ walkLength w s)
    (hbranch : ∀ v, 3 ≤ G.degree v → v ∈ s.support)
    (A : GraphLayout w (componentPath ht s hbranch)) :
    ∃ m : SpinalMode k A.data.last A.data.xs,
      (m.initial.2 = 0 ∧ m.satisfies) ∧
      ∀ p, f.valueOn ht hw (A.toPoint (hw := hw) p) = m.valueAt p := by
  let ps := componentPath ht s hbranch
  have hfit (C : OffComponent s) := pendant_fits_diameter ht w hw hs hd (ps C)
  obtain ⟨E,hv,he,hval⟩ := f.pendant_profiles ht hw hbranch
  have h0 : 0 < s.length := Nat.pos_of_ne_zero (fun h => hn (Walk.length_eq_zero_iff.mp h))
  obtain ⟨m,hm,hm0,hms,hmp⟩ := f.suppress_layout_suffix ht hw ps hs hb E hv he hval
    (fun C => (hfit C).2.1) A.data.labels A.data.last_pos A.data.gaps_pos A.data.occupied
    A.nodup 0 h0 (by simpa only [prefix_zero] using A.data.located)
    (fun C => by simp only [prefix_zero]; exact iff_of_true (A.complete C) (hfit C).1)
    (by simpa only [prefix_zero,sub_zero] using A.total)
  refine ⟨m,⟨?_,hm⟩,?_⟩
  · rw [hm0]
    exact f.leaf_velocity_start (s.adj_getVert_succ h0) (by rwa [s.getVert_zero])
  · intro p
    cases ht' : A.data.labels.tag p with
    | none =>
      obtain ⟨h,hv⟩ := hms p ht'
      rw [A.toPoint_none p ht']
      exact (congrArg (f.valueOn ht hw ∘ pathPoint ht w hw s)
        (Subtype.ext (by simp only [prefix_zero,zero_add]))).trans hv.symm
    | some C =>
      obtain ⟨h,hv⟩ := hmp p C ht'
      rw [A.toPoint_some p ht']
      exact hv.symm

/-- Positive eigenvalues of the real classical Kirchhoff problem on the actual
closed graph edges. Positive frequency is converted to physical slopes by −k. -/
def GraphMode.positiveSpectrum : Set ℝ :=
  {ev | 0 < ev ∧ ∃ f : GraphMode (G := G) w (Real.sqrt ev), ∃ x, f.valueOn ht hw x ≠ 0}

theorem first_graph_eigenfunction_of_spectral_inclusion
    (hs : s.IsPath) (hn : ¬s.Nil) (ha : G.degree a = 1) (hb : G.degree b = 1)
    (hd : ∀ x y, treeDist ht w x y ≤ walkLength w s)
    (hbranch : ∀ v, 3 ≤ G.degree v → v ∈ s.support)
    (A : GraphLayout w (componentPath ht s hbranch))
    (hSpectrum : SpinalMode.ClassicalEigenvalues A.data.last A.data.xs ⊆
      GraphMode.positiveSpectrum ht hw)
    {ev : ℝ} (hfirst : IsLeast (GraphMode.positiveSpectrum ht hw) ev)
    (f : GraphMode (G := G) w (Real.sqrt ev))
    (hne : ∃ x, f.valueOn ht hw x ≠ 0)
    (p q : Realization ht w)
    (hp : ∀ r, f.valueOn ht hw r ≤ f.valueOn ht hw p)
    (hq : ∀ r, f.valueOn ht hw q ≤ f.valueOn ht hw r) :
    dist p q = Metric.diam (univ : Set (Realization ht w)) := by
  have hev : 0 < ev := hfirst.1.1
  obtain ⟨m,hm,hval⟩ := f.suppress_layout ht hw hs hn ha hb hd hbranch A
  obtain ⟨hN,hK⟩ := (m.classical_iff (Real.sqrt_pos.2 hev).ne').2 hm
  exact first_classical_eigenfunction_on_realization A.data.last_pos A.data.gaps_pos
    A.fits_total A.data.occupied A.toPoint (A.toPoint_surjective hs) (A.toPoint_dist hs)
    (GraphMode.positiveSpectrum ht hw) hSpectrum hev hfirst _ m hval hN hK hne p q hp hq

end Pineda42339
