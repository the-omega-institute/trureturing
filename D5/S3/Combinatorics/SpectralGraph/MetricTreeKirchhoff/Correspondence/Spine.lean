/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Spine
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Spine. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Incidence

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339

variable {V : Type*} {G : SimpleGraph V} {a b : V} {s : G.Walk a b}
variable {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)

theorem segment_length (s : G.Walk a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s.length) :
    ((s.drop i).take (j-i)).length = j-i := by
  rw [Walk.take_length, Walk.drop_length, Nat.min_eq_left]
  omega

theorem segment_getVert (s : G.Walk a b) {i j n : ℕ} (hn : n ≤ j-i) :
    ((s.drop i).take (j-i)).getVert n = s.getVert (i+n) := by
  rw [Walk.take_getVert, Nat.min_eq_right hn, Walk.drop_getVert]

theorem segment_prefix (s : G.Walk a b) {i j n : ℕ} (hij : i ≤ j) (hj : j ≤ s.length)
    (hn : n ≤ j-i) :
    arcPrefix w ((s.drop i).take (j-i)) n = arcPrefix w s (i+n)-arcPrefix w s i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hns : n < ((s.drop i).take (j-i)).length := by
      rw [segment_length s hij hj]
      omega
    rw [prefix_succ w _ hns, ih (by omega), segment_getVert s (by omega : n ≤ j-i),
      segment_getVert s hn, show i+(n+1) = i+n+1 by omega,
      prefix_succ w s (show i+n < s.length by omega)]
    ring

theorem segment_arc_length (s : G.Walk a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s.length) :
    walkLength w ((s.drop i).take (j-i)) = arcPrefix w s j - arcPrefix w s i := by
  rw [← prefix_end, segment_length s hij hj, segment_prefix s hij hj le_rfl,
    show i+(j-i) = j by omega]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable (ht : G.IsTree) {k : ℝ}

theorem CauchyEdge.cast_state {k L M : ℝ} (h : L = M) (e : CauchyEdge k L) (t : ℝ) :
    (h ▸ e : CauchyEdge k M).state t = e.state t := by
  subst M
  rfl

namespace GraphMode

variable (f : GraphMode (G := G) w k)

include hw in
/-- Suppress the consecutive subwalk from i to j while retaining all its
original oriented edge states, including the two boundary states. -/
theorem suppress_spine_segment (hs : s.IsPath) {i j : ℕ} (hij : i < j) (hj : j ≤ s.length)
    (hquiet : ∀ n, i < n → n < j → G.degree (s.getVert n) = 2) :
    ∃ e : CauchyEdge k (arcPrefix w s j - arcPrefix w s i),
      e.state 0 = (f.walkEdge s i (by omega)).state 0 ∧
      e.state (arcPrefix w s j - arcPrefix w s i) =
        (f.walkEdge s (j-1) (by omega)).state (w s(s.getVert (j-1),s.getVert j)) ∧
      ∀ n (hin : i ≤ n) (hnj : n < j) t (_hI : t ∈ Icc 0 (w s(s.getVert n,s.getVert (n+1)))),
        e.state (arcPrefix w s n - arcPrefix w s i + t) =
          (f.walkEdge s n (by omega)).state t := by
  let p := (s.drop i).take (j-i)
  have hp : p.IsPath := (hs.drop i).take (j-i)
  have hlen : p.length = j-i := segment_length s hij.le hj
  have hp0 : 0 < p.length := by omega
  have hq (n : ℕ) (hn : 0 < n) (hnp : n < p.length) : G.degree (p.getVert n) = 2 := by
    rw [segment_getVert s (by omega : n ≤ j-i)]
    exact hquiet _ (by omega) (by omega)
  obtain ⟨E, _, hmatch⟩ := f.walk_suppression hw hp hq hp0
  let e : CauchyEdge k (arcPrefix w s j - arcPrefix w s i) :=
    (segment_arc_length (w := w) s hij.le hj) ▸ E
  have hstate (t : ℝ) : e.state t = E.state t := by
    exact CauchyEdge.cast_state _ E t
  have hmatch' (n : ℕ) (hin : i ≤ n) (hnj : n < j) t
      (hI : t ∈ Icc 0 (w s(s.getVert n,s.getVert (n+1)))) :
      e.state (arcPrefix w s n - arcPrefix w s i + t) =
        (f.walkEdge s n (by omega)).state t := by
    let m := n-i
    have hm : m < p.length := by dsimp [m]; omega
    have hmn : i+m = n := by dsimp [m]; omega
    have hmn' : i+(m+1) = n+1 := by omega
    have h1 : p.getVert m = s.getVert n := (segment_getVert s (by omega : m ≤ j-i)).trans
      (congrArg s.getVert hmn)
    have h2 : p.getVert (m+1) = s.getVert (n+1) :=
      (segment_getVert s (by omega : m+1 ≤ j-i)).trans (congrArg s.getVert hmn')
    have hprefix : arcPrefix w p m = arcPrefix w s n - arcPrefix w s i := by
      rw [segment_prefix s hij.le hj (by omega : m ≤ j-i),hmn]
    have hI' : t ∈ Icc 0 (w s(p.getVert m,p.getVert (m+1))) := by simpa only [h1,h2] using hI
    rw [hstate,← hprefix,hmatch m hm t hI']
    have aux (x y x' y' : V) (hxy : G.Adj x y) (hxy' : G.Adj x' y')
        (hx : x = x') (hy : y = y') : (f.profile hxy).state t = (f.profile hxy').state t := by
      subst x'
      subst y'
      rfl
    exact aux _ _ _ _ _ _ h1 h2
  refine ⟨e,?_,?_,hmatch'⟩
  · have hh := hmatch' i le_rfl hij 0
      ⟨le_rfl,(hw _ (show s(s.getVert i,s.getVert (i+1)) ∈ G.edgeSet from s.adj_getVert_succ (by omega))).le⟩
    simpa using hh
  · let n := j-1
    have hn : n+1 = j := by dsimp [n]; omega
    have hnj : n < j := by dsimp [n]; omega
    have hnp : n < s.length := by omega
    let L := w s(s.getVert n,s.getVert (n+1))
    have hpref := prefix_succ w s hnp
    rw [hn] at hpref
    have he := hmatch' n (by dsimp [n]; omega) hnj L
      ⟨(hw _ (show s(s.getVert n,s.getVert (n+1)) ∈ G.edgeSet from s.adj_getVert_succ hnp)).le,le_rfl⟩
    have hl : arcPrefix w s n - arcPrefix w s i + L = arcPrefix w s j - arcPrefix w s i := by
      dsimp [L]
      rw [hn]
      linarith
    rw [hl] at he
    exact he.trans (congrArg (f.walkEdge s n hnp).state (by dsimp [L]; rw [hn]))

end GraphMode
end Pineda42339
