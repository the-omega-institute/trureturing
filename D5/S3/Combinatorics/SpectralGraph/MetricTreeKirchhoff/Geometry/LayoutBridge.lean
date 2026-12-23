/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Geometry/LayoutBridge
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: LayoutBridge. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.PathBridge

set_option autoImplicit false
open SimpleGraph
open scoped Sym2
namespace PinedaMetric

open PinedaGeometry
variable {V : Type*} {G : SimpleGraph V} {a b r z r' z' : V}
variable (ht : G.IsTree) (w : Sym2 V → ℝ)
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)
variable [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem at_mem_realization {p : G.Walk a b} {F : V → ℝ} {c : ℝ}
    (h : At ht w p F c) : F ∈ RealizationSet ht w := by
  cases h with
  | vertex i _ => exact Or.inl ⟨p.getVert i, rfl⟩
  | edge i hi t ht' => exact Or.inr ⟨_, _, p.adj_getVert_succ hi, t, ht', rfl⟩

omit [Fintype V] in
theorem vertex_at_of_mem {p : G.Walk a b} (hp : p.IsPath) {x : V}
    (hx : x ∈ p.support) :
    At ht w p (vertexProfile ht w x) (walkLength w (p.takeUntil x hx)) := by
  obtain ⟨i, hi, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  subst x
  rw [prefix_takeUntil w hp hlen]
  exact At.vertex i hlen

omit [DecidableEq V] in
include hw in
theorem at_eval_dist_vertex {p : G.Walk a b} {F : V → ℝ} {c : ℝ}
    (h : At ht w p F c) (x : V) : dist F (vertexProfile ht w x) = F x := by
  cases h with
  | vertex _ _ => exact dist_vertexProfile ht w hw _ _
  | edge i hi t ht' => exact dist_edge_vertex ht w hw (p.adj_getVert_succ hi) ht'.1 ht'.2

include hw in
theorem at_eval_end {p : G.Walk a b} (hp : p.IsPath) {F : V → ℝ} {c : ℝ}
    (h : At ht w p F c) : F b = walkLength w p - c := by
  have he := dist_at_vertex ht w hw hp h (j := p.length) le_rfl
  rw [Walk.getVert_length, at_eval_dist_vertex ht w hw h, prefix_end,
    abs_of_nonpos (sub_nonpos.mpr (at_bounds ht w hw h).2)] at he
  linarith

omit [Fintype V] [DecidableEq V] in
theorem vertex_dist_offset_on_path {p : G.Walk a b} {F : V → ℝ} {c D : ℝ}
    (h : At ht w p F c) (x y : V)
    (hoff : ∀ i ≤ p.length,
      treeDist ht w (p.getVert i) x = treeDist ht w (p.getVert i) y + D) :
    F x = F y + D := by
  cases h with
  | vertex i hi => exact hoff i hi
  | edge i hi t ht' =>
    unfold edgeProfile
    rw [hoff i hi.le, hoff (i + 1) (by omega)]
    rw [show t + (treeDist ht w (p.getVert i) y + D) =
        (t + treeDist ht w (p.getVert i) y) + D by ring,
      show w s(p.getVert i,p.getVert (i+1)) - t +
        (treeDist ht w (p.getVert (i+1)) y + D) =
        (w s(p.getVert i,p.getVert (i+1)) - t + treeDist ht w (p.getVert (i+1)) y) + D by ring,
      min_add_add_right]

omit [Fintype V] [DecidableEq V] in
theorem tail_take_subset {p : G.Walk a b} (hp : p.IsPath) (i : ℕ) :
    (p.take i).support.tail ⊆ p.support.tail := by
  intro x hx
  apply support_tail_of_ne
  · exact (List.take_sublist (i + 1) p.support).subset
      (by simpa only [Walk.support_take] using List.mem_of_mem_tail hx)
  · have hn := (List.nodup_cons.mp ((p.take i).cons_tail_support ▸ (hp.take i).support_nodup)).1
    exact fun h => hn (h ▸ hx)

omit [Fintype V] [DecidableEq V] in
theorem leaves_take {s : G.Walk a b} {p : G.Walk r z} (hp : p.IsPath)
    (hl : LeavesSpine s p) (i : ℕ) : LeavesSpine s (p.take i) :=
  ⟨hl.1, fun x hx => hl.2 x (tail_take_subset hp i hx)⟩

include hw in
theorem at_dist_spine_pendant {s : G.Walk a b} (hs : s.IsPath) {p : G.Walk r z}
    (hp : p.IsPath) (hl : LeavesSpine s p) {F H : V → ℝ} {c t : ℝ}
    (hF : At ht w s F c) (hH : At ht w p H t) :
    dist F H = |c - walkLength w (s.takeUntil r hl.1)| + t := by
  have hFr := dist_at_same_path ht w hw hs hF (vertex_at_of_mem ht w hs hl.1)
  have hHr := at_eval_dist_vertex ht w hw hH r
  rw [at_eval_start ht w hp hH] at hHr
  have hoff (i : ℕ) (_hi : i ≤ s.length) :
      treeDist ht w (s.getVert i) z = treeDist ht w (s.getVert i) r + walkLength w p := by
    obtain ⟨q, hq, hqsub⟩ := exists_path_inside_spine s (s.getVert_mem_support i) hl.1
    rw [treeDist_eq ht w (path_append_of_leavesSpine hq hp hqsub hl), walkLength_append,
      treeDist_eq ht w hq]
  have hFt := vertex_dist_offset_on_path ht w hF z r hoff
  rw [← at_eval_dist_vertex ht w hw hF r, hFr] at hFt
  have hHt := at_eval_end ht w hw hp hH
  have hlow := dist_le_pi_dist F H z
  rw [Real.dist_eq, hFt, hHt, abs_of_nonneg (by linarith [abs_nonneg (c - walkLength w
    (s.takeUntil r hl.1)), (at_bounds ht w hw hH).1])] at hlow
  have hu := dist_triangle F (vertexProfile ht w r) H
  rw [hFr, _root_.dist_comm (vertexProfile ht w r) H, hHr] at hu
  exact le_antisymm hu (by linarith)

include hw in
theorem at_dist_distinct_pendants {s : G.Walk a b} (hs : s.IsPath)
    {p : G.Walk r z} {q : G.Walk r' z'} (hp : p.IsPath) (hq : q.IsPath)
    (hl : LeavesSpine s p) (hr : LeavesSpine s q) (hdis : p.support.tail.Disjoint q.support.tail)
    {F H : V → ℝ} {t u : ℝ} (hF : At ht w p F t) (hH : At ht w q H u) :
    dist F H = t + |walkLength w (s.takeUntil r' hr.1) - walkLength w (s.takeUntil r hl.1)| + u := by
  let L := |walkLength w (s.takeUntil r' hr.1) - walkLength w (s.takeUntil r hl.1)|
  have hoff (i : ℕ) (_hi : i ≤ p.length) :
      treeDist ht w (p.getVert i) z' = treeDist ht w (p.getVert i) r + (L + walkLength w q) := by
    have hd := distance_across_pendants ht w hw hs (hp.take i) hq (leaves_take hp hl i) hr
      (fun _ hx hy => hdis (tail_take_subset hp i hx) hy)
    rw [← treeDist_symm ht w (p.getVert i) r, treeDist_start_prefix ht w hp,
      prefix_eq_length_take]
    change treeDist ht w (p.getVert i) z' = _
    change treeDist ht w (p.getVert i) z' = walkLength w (p.take i) + L + walkLength w q at hd
    linarith
  have hFt := vertex_dist_offset_on_path ht w hF z' r hoff
  rw [at_eval_start ht w hp hF] at hFt
  have hHt := at_eval_end ht w hw hq hH
  have hlow := dist_le_pi_dist F H z'
  rw [Real.dist_eq, hFt, hHt, abs_of_nonneg (by
    have hL : 0 ≤ L := abs_nonneg _
    linarith [(at_bounds ht w hw hF).1, (at_bounds ht w hw hH).1])] at hlow
  have hFr := at_eval_dist_vertex ht w hw hF r
  have hHr := at_eval_dist_vertex ht w hw hH r'
  rw [at_eval_start ht w hp hF] at hFr
  rw [at_eval_start ht w hq hH] at hHr
  have hrr : dist (vertexProfile ht w r) (vertexProfile ht w r') = L := by
    rw [dist_vertexProfile ht w hw, path_vertex_coordinates ht w hw hs hl.1 hr.1]
  have hu := dist_triangle F (vertexProfile ht w r) H
  have hv := dist_triangle (vertexProfile ht w r) (vertexProfile ht w r') H
  rw [hFr] at hu
  rw [hrr, _root_.dist_comm (vertexProfile ht w r') H, hHr] at hv
  change dist F H = t + L + u
  exact le_antisymm (by linarith) (by linarith)

end PinedaMetric
