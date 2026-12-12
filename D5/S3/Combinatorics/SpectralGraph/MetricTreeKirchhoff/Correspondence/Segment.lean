/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Segment
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Segment. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Restrict

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339

variable {V : Type*} {G : SimpleGraph V} {a b : V} (s : G.Walk a b)
variable {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {k : ℝ}

abbrev walkEdgeLength (n : ℕ) : ℝ := w s(s.getVert n,s.getVert (n+1))

def segmentEdge {g : ℝ} (e : CauchyEdge k g) {i j : ℕ}
    (hj : j ≤ s.length) (hg : arcPrefix w s j - arcPrefix w s i = g)
    (n : ℕ) (hin : i ≤ n) (hnj : n < j) : CauchyEdge k (walkEdgeLength (w := w) s n) :=
  e.restrict (arcPrefix w s n - arcPrefix w s i) _
    (sub_nonneg.mpr (prefix_mono w hw s hin)) (by
      rw [← hg]
      have he := prefix_succ w s (show n < s.length by omega)
      have hle := prefix_mono w hw s (show n+1 ≤ j by omega)
      dsimp [walkEdgeLength]
      linarith)

theorem segmentEdge_at_start {g : ℝ} (e : CauchyEdge k g) {i j : ℕ}
    (hj : j ≤ s.length) (hg : arcPrefix w s j - arcPrefix w s i = g)
    (hij : i < j) : (segmentEdge s hw e hj hg i le_rfl hij).state 0 = e.state 0 := by
  simp [segmentEdge,CauchyEdge.state,CauchyEdge.restrict]

theorem segmentEdge_at_end {g : ℝ} (e : CauchyEdge k g) {i j : ℕ}
    (hj : j ≤ s.length) (hg : arcPrefix w s j - arcPrefix w s i = g)
    (hij : i < j) :
    (segmentEdge s hw e hj hg (j-1) (by omega) (by omega)).state
      (walkEdgeLength (w := w) s (j-1)) = e.state g := by
  have he := prefix_succ w s (show j-1 < s.length by omega)
  rw [show j-1+1 = j by omega] at he
  have hx : arcPrefix w s (j-1) - arcPrefix w s i + walkEdgeLength (w := w) s (j-1) = g := by
    dsimp [walkEdgeLength]
    rw [show j-1+1 = j by omega]
    linarith
  exact congrArg e.state hx

theorem segmentEdge_join {g : ℝ} (e : CauchyEdge k g) {i j : ℕ}
    (hj : j ≤ s.length) (hg : arcPrefix w s j - arcPrefix w s i = g)
    (n : ℕ) (hin : i < n) (hnj : n < j) :
    (segmentEdge s hw e hj hg (n-1) (by omega) (by omega)).state
      (walkEdgeLength (w := w) s (n-1)) = (segmentEdge s hw e hj hg n hin.le hnj).state 0 := by
  have he := prefix_succ w s (show n-1 < s.length by omega)
  rw [show n-1+1 = n by omega] at he
  apply congrArg e.state
  dsimp [walkEdgeLength]
  rw [show n-1+1 = n by omega]
  linarith

include hw in
theorem segment_interval_coverage {g : ℝ} {i j : ℕ}
    (hij : i < j) (hj : j ≤ s.length) (hg : arcPrefix w s j - arcPrefix w s i = g)
    {t : ℝ} (ht : t ∈ Icc 0 g) :
    ∃ n, i ≤ n ∧ n < j ∧ ∃ u ∈ Icc 0 (walkEdgeLength (w := w) s n),
      t = arcPrefix w s n - arcPrefix w s i + u := by
  let p := (s.drop i).take (j-i)
  have hl : p.length = j-i := segment_length s hij.le hj
  have hn : ¬p.Nil := fun he => by have := Walk.length_eq_zero_iff.mpr he; omega
  have hL : walkLength w p = g := (segment_arc_length s hij.le hj).trans hg
  obtain ⟨n,hn',u,hu,hul,heq⟩ := walk_interval_coverage w hw p hn t ht.1 (hL.symm ▸ ht.2)
  have hnp : n < p.length := by simpa only [Walk.length_edges] using hn'
  rw [Walk.getElem_edges hn'] at hul
  have h1 : p.getVert n = s.getVert (i+n) := segment_getVert s (by omega : n ≤ j-i)
  have h2 : p.getVert (n+1) = s.getVert (i+n+1) := by
    rw [segment_getVert s (by omega : n+1 ≤ j-i), Nat.add_assoc]
  refine ⟨i+n,by omega,by omega,u,⟨hu,by simpa only [walkEdgeLength,h1,h2] using hul⟩,?_⟩
  change t = arcPrefix w p n + u at heq
  rwa [segment_prefix s hij.le hj (by omega : n ≤ j-i)] at heq

end Pineda42339
