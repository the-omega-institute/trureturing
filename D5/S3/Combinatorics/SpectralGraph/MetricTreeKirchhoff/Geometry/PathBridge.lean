/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Geometry/PathBridge
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: PathBridge. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.GluingBridge

set_option autoImplicit false

open SimpleGraph
open scoped Sym2
namespace PinedaMetric

open PinedaGeometry
variable {V : Type*} {G : SimpleGraph V} {a b : V}
variable (ht : G.IsTree) (w : Sym2 V → ℝ)
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

def arcPrefix (p : G.Walk a b) (i : ℕ) : ℝ := ((p.edges.take i).map w).sum

theorem prefix_eq_length_take (p : G.Walk a b) (i : ℕ) :
    arcPrefix w p i = walkLength w (p.take i) := by
  rw [arcPrefix,walkLength,Walk.edges_take]

@[simp] theorem prefix_zero (p : G.Walk a b) : arcPrefix w p 0 = 0 := rfl

@[simp] theorem prefix_end (p : G.Walk a b) : arcPrefix w p p.length = walkLength w p := by
  unfold arcPrefix walkLength
  rw [show p.length = p.edges.length by simp, List.take_length]

theorem prefix_succ (p : G.Walk a b) {i : ℕ} (hi : i < p.length) :
    arcPrefix w p (i+1) = arcPrefix w p i + w s(p.getVert i,p.getVert (i+1)) := by
  have hi' : i < p.edges.length := by simpa
  unfold arcPrefix
  rw [List.take_succ_eq_append_getElem hi',List.map_append,List.sum_append,List.map_singleton,
    List.sum_singleton,Walk.getElem_edges hi']

include hw in
theorem prefix_mono (p : G.Walk a b) : Monotone (arcPrefix w p) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < p.length
  · rw [prefix_succ w p hi]
    exact le_add_of_nonneg_right (hw _ (p.adj_getVert_succ hi)).le
  · have hl : p.edges.length ≤ i := by simpa using Nat.le_of_not_gt hi
    simp [arcPrefix,List.take_of_length_le hl,List.take_of_length_le (by omega : p.edges.length ≤ i+1)]

theorem treeDist_start_prefix {p : G.Walk a b} (hp : p.IsPath) (i : ℕ) :
    treeDist ht w a (p.getVert i) = arcPrefix w p i := by
  rw [treeDist_eq ht w (hp.take i),prefix_eq_length_take]

theorem prefix_takeUntil [DecidableEq V] {p : G.Walk a b} (hp : p.IsPath)
    {i : ℕ} (hi : i ≤ p.length) :
    walkLength w (p.takeUntil (p.getVert i) (p.getVert_mem_support i)) = arcPrefix w p i := by
  have hi' : i < p.support.length := by simpa [Walk.length_support] using Nat.lt_succ_of_le hi
  rw [Walk.takeUntil_eq_take,walkLength,Walk.edges_copy]
  rw [p.getVert_eq_support_getElem hi]
  have he := hp.support_nodup.idxOf_getElem (i := i) hi'
  rw [he,Walk.edges_take]
  rfl

include hw in
theorem treeDist_prefix_vertices [DecidableEq V] {p : G.Walk a b} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    treeDist ht w (p.getVert i) (p.getVert j) = |arcPrefix w p j - arcPrefix w p i| := by
  rw [path_vertex_coordinates ht w hw hp (p.getVert_mem_support i) (p.getVert_mem_support j),
    prefix_takeUntil w hp hi,prefix_takeUntil w hp hj]

/-- Representation of an actual path by its ordered vertices and closed oriented intervals. -/
inductive At (p : G.Walk a b) : (V → ℝ) → ℝ → Prop where
  | vertex (i : ℕ) (hi : i ≤ p.length) :
      At p (vertexProfile ht w (p.getVert i)) (arcPrefix w p i)
  | edge (i : ℕ) (hi : i < p.length) (t : ℝ)
      (ht' : t ∈ Set.Icc 0 (w s(p.getVert i,p.getVert (i+1)))) :
      At p (edgeProfile ht w (p.getVert i) (p.getVert (i+1)) t) (arcPrefix w p i+t)

include hw in
theorem at_bounds {p : G.Walk a b} {F : V → ℝ} {c : ℝ} (h : At ht w p F c) :
    0 ≤ c ∧ c ≤ walkLength w p := by
  cases h with
  | vertex i hi =>
    exact ⟨by simpa using prefix_mono w hw p (Nat.zero_le i),
      by simpa using prefix_mono w hw p hi⟩
  | edge i hi t ht' =>
    have hpre : 0 ≤ arcPrefix w p i := by simpa using prefix_mono w hw p (Nat.zero_le i)
    have hpost := prefix_mono w hw p (Nat.succ_le_of_lt hi)
    rw [prefix_succ w p hi,prefix_end] at hpost
    exact ⟨add_nonneg hpre ht'.1,by linarith [ht'.2]⟩

theorem at_eval_start {p : G.Walk a b} (hp : p.IsPath) {F : V → ℝ} {c : ℝ}
    (h : At ht w p F c) : F a = c := by
  cases h with
  | vertex i hi =>
    rw [vertexProfile,treeDist_symm ht w a _,treeDist_start_prefix ht w hp]
  | edge i hi t ht' =>
    unfold edgeProfile
    rw [treeDist_symm ht w a (p.getVert i),treeDist_symm ht w a (p.getVert (i+1)),
      treeDist_start_prefix ht w hp,treeDist_start_prefix ht w hp,prefix_succ w p hi,min_eq_left]
    · ring
    · linarith [ht'.2]

section Metric
variable [Fintype V] [DecidableEq V]

include hw in
theorem dist_at_vertex {p : G.Walk a b} (hp : p.IsPath) {F : V → ℝ} {c : ℝ}
    (h : At ht w p F c) {j : ℕ} (hj : j ≤ p.length) :
    dist F (vertexProfile ht w (p.getVert j)) = |c - arcPrefix w p j| := by
  cases h with
  | vertex i hi =>
    rw [dist_vertexProfile ht w hw,treeDist_prefix_vertices ht w hw hp hi hj,abs_sub_comm]
  | edge i hi t ht' =>
    rw [dist_edge_vertex ht w hw (p.adj_getVert_succ hi) ht'.1 ht'.2,edgeProfile,
      treeDist_prefix_vertices ht w hw hp hi.le hj,
      treeDist_prefix_vertices ht w hw hp (by omega : i+1 ≤ p.length) hj]
    have hs := prefix_succ w p hi
    rcases le_or_gt j i with hji | hij
    · have hm := prefix_mono w hw p hji
      have hn := prefix_mono w hw p (show j ≤ i+1 by omega)
      rw [abs_of_nonpos (sub_nonpos.mpr hm),abs_of_nonpos (sub_nonpos.mpr hn),
        abs_of_nonneg (by linarith [ht'.1]),min_eq_left (by linarith [ht'.2])]
      ring
    · have hm := prefix_mono w hw p (show i ≤ j by omega)
      have hn := prefix_mono w hw p (show i+1 ≤ j by omega)
      rw [abs_of_nonneg (sub_nonneg.mpr hm),abs_of_nonneg (sub_nonneg.mpr hn),
        abs_of_nonpos (by linarith [ht'.2]),min_eq_right (by linarith [ht'.1])]
      linarith

include hw in
theorem dist_at_same_path {p : G.Walk a b} (hp : p.IsPath) {F H : V → ℝ} {c d : ℝ}
    (hF : At ht w p F c) (hH : At ht w p H d) :
    dist F H = |c-d| := by
  apply le_antisymm
  · have aux {i j : ℕ} (hi : i < p.length) (hj : j < p.length) (hij : i < j)
        {s t : ℝ}
        (hs : s ∈ Set.Icc 0 (w s(p.getVert i,p.getVert (i+1))))
        (ht' : t ∈ Set.Icc 0 (w s(p.getVert j,p.getVert (j+1)))) :
        dist (edgeProfile ht w (p.getVert i) (p.getVert (i+1)) s)
          (edgeProfile ht w (p.getVert j) (p.getVert (j+1)) t) ≤
          |(arcPrefix w p i+s)-(arcPrefix w p j+t)| := by
      let K := vertexProfile ht w (p.getVert (i+1))
      have h₁ := dist_at_vertex ht w hw hp (At.edge i hi s hs) (show i+1 ≤ p.length by omega)
      have h₂ := dist_at_vertex ht w hw hp (At.edge j hj t ht') (show i+1 ≤ p.length by omega)
      have hmi := prefix_mono w hw p (show i+1 ≤ j by omega)
      have hnext := prefix_succ w p hi
      have h₃ := dist_triangle (edgeProfile ht w (p.getVert i) (p.getVert (i+1)) s) K
        (edgeProfile ht w (p.getVert j) (p.getVert (j+1)) t)
      dsimp only [K] at h₃
      rw [h₁,_root_.dist_comm (vertexProfile ht w (p.getVert (i+1))),h₂] at h₃
      rw [abs_of_nonpos (by linarith [hs.2] : arcPrefix w p i+s-arcPrefix w p (i+1) ≤ 0),
        abs_of_nonneg (by linarith [ht'.1] : 0 ≤ arcPrefix w p j+t-arcPrefix w p (i+1))] at h₃
      rw [abs_of_nonpos (by linarith [hs.2,ht'.1])]
      linarith
    cases hF with
    | vertex i hi =>
      rw [_root_.dist_comm,dist_at_vertex ht w hw hp hH hi,abs_sub_comm]
    | edge i hi s hs =>
      cases hH with
      | vertex j hj => rw [dist_at_vertex ht w hw hp (At.edge i hi s hs) hj]
      | edge j hj t ht' =>
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact aux hi hj hij hs ht'
        · rw [dist_same_edge ht w hw (p.adj_getVert_succ hi) hs.1 hs.2 ht'.1 ht'.2]
          rw [show arcPrefix w p i+s-(arcPrefix w p i+t) = s-t by ring]
        · rw [_root_.dist_comm,abs_sub_comm]
          exact aux hj hi hji ht' hs
  · have hh := dist_le_pi_dist F H a
    rw [Real.dist_eq,at_eval_start ht w hp hF,at_eval_start ht w hp hH] at hh
    exact hh

omit [Fintype V] [DecidableEq V] in
include hw in
theorem at_covers_interval {p : G.Walk a b} (c : ℝ)
    (hc : c ∈ Set.Icc 0 (walkLength w p)) : ∃ F : V → ℝ, At ht w p F c := by
  by_cases hn : p.Nil
  · have hlen : p.length = 0 := Walk.length_eq_zero_iff.mpr hn
    have hz : c = 0 := by
      have he := prefix_end w p
      rw [hlen,prefix_zero] at he
      linarith [hc.1,hc.2]
    exact ⟨_,hz ▸ (show At ht w p (vertexProfile ht w (p.getVert 0)) 0 from by
      simpa using At.vertex (ht := ht) (w := w) (p := p) 0 (Nat.zero_le _))⟩
  · obtain ⟨i,hi,t,ht₀,htL,he⟩ := walk_interval_coverage w hw p hn c hc.1 hc.2
    have hi' : i < p.length := by simpa using hi
    rw [Walk.getElem_edges hi] at htL
    exact ⟨_,he.symm ▸ At.edge i hi' t ⟨ht₀,htL⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- A representative of an actual oriented edge on a path is represented by
the same distance vector at its inherited weighted path coordinate. -/
theorem onWalkAt_to_at {p : G.Walk a b} {x y : V} {t c : ℝ}
    (ht' : t ∈ Set.Icc 0 (w s(x,y))) (h : OnWalkAt w p x y t c) :
    At ht w p (edgeProfile ht w x y t) c := by
  obtain ⟨i,hi,h⟩ := h
  have hi' : i < p.length := by simpa using hi
  rcases h with ⟨hx,hy,hc⟩ | ⟨hx,hy,hc⟩
  · have he : t ∈ Set.Icc 0 (w s(p.getVert i,p.getVert (i+1))) := by rwa [hx,hy]
    have ha := At.edge (ht := ht) (w := w) (p := p) i hi' t he
    change c = arcPrefix w p i + t at hc
    rwa [hx,hy,← hc] at ha
  · have hl : w p.edges[i] = w s(x,y) := by rw [Walk.getElem_edges hi,hx,hy,show s(y,x) = s(x,y) from Sym2.eq_swap]
    have he : w p.edges[i] - t ∈ Set.Icc 0 (w s(p.getVert i,p.getVert (i+1))) := by
      rw [hl,hx,hy,show s(y,x) = s(x,y) from Sym2.eq_swap]
      exact ⟨sub_nonneg.mpr ht'.2,by linarith [ht'.1]⟩
    have ha := At.edge (ht := ht) (w := w) (p := p) i hi' (w p.edges[i]-t) he
    rw [hx,hy,hl,edgeProfile_reverse,← show c = arcPrefix w p i+(w s(x,y)-t) by simpa only [hl,arcPrefix] using hc] at ha
    exact ha

end Metric
end PinedaMetric
