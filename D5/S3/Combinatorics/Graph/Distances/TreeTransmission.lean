/- GID: D5/S3/Combinatorics/Graph/Distances/TreeTransmission
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/TreeTransmission
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Tree transmission changes across an edge and bounds for two tails. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-! # Tree transmission changes across an edge and bounds for two tails. -/

open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Distances.Transmission

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

noncomputable def treePath (hG : G.IsTree) (u x : V) : G.Walk u x :=
  (hG.existsUnique_path u x).exists.choose

omit [DecidableEq V] in
theorem treePath_isPath (hG : G.IsTree) (u x : V) :
    (treePath hG u x).IsPath :=
  (hG.existsUnique_path u x).exists.choose_spec

omit [DecidableEq V] in
private theorem path_length_eq_dist (hG : G.IsTree) {u x : V} (p : G.Walk u x) (hp : p.IsPath) :
    p.length = G.dist u x := by
  obtain ⟨w, hw⟩ := hG.connected.exists_walk_length_eq_dist u x
  rw [(hG.existsUnique_path u x).unique hp (w.isPath_of_length_eq_dist hw)]
  exact hw

theorem edge_distance_of_mem (hG : G.IsTree) {u v x : V} (huv : G.Adj u v)
    (hm : v ∈ (treePath hG u x).support) : G.dist u x = G.dist v x + 1 := by
  let p := treePath hG u x
  have hp := treePath_isPath hG u x
  have hs : (p.takeUntil v hm).length = 1 := by
    have he : (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil).IsPath :=
      SimpleGraph.Walk.IsPath.nil.cons (by simpa using huv.ne)
    rw [(hG.existsUnique_path u v).unique (hp.takeUntil hm) he]
    rfl
  have hlen := congrArg SimpleGraph.Walk.length (p.take_spec hm)
  rw [SimpleGraph.Walk.length_append, hs, path_length_eq_dist hG _ (hp.dropUntil hm),
    path_length_eq_dist hG _ hp] at hlen
  omega

omit [DecidableEq V] in
theorem edge_distance_of_notMem (hG : G.IsTree) {u v x : V} (huv : G.Adj u v)
    (hm : v ∉ (treePath hG u x).support) : G.dist v x = G.dist u x + 1 := by
  let p := treePath hG u x
  have hp := treePath_isPath hG u x
  have hl := path_length_eq_dist hG _ (hp.cons (h := huv.symm) hm)
  rw [SimpleGraph.Walk.length_cons, path_length_eq_dist hG _ hp] at hl
  omega

variable [Fintype V]

noncomputable def transmission (G : SimpleGraph V) (v : V) : ℤ :=
  ∑ x : V, (G.dist v x : ℤ)

noncomputable def childSide (hG : G.IsTree) (u v : V) : Finset V :=
  Finset.univ.filter fun x => v ∈ (treePath hG u x).support

theorem transmission_edge (hG : G.IsTree) {u v : V} (huv : G.Adj u v) :
    transmission G v - transmission G u =
      (Fintype.card V : ℤ) - 2 * ((childSide hG u v).card : ℤ) := by
  classical
  have hstep (x : V) : (G.dist v x : ℤ) - G.dist u x =
      1 - 2 * (if v ∈ (treePath hG u x).support then 1 else 0) := by
    by_cases hx : v ∈ (treePath hG u x).support
    · have hp := edge_distance_of_mem hG huv hx
      simp [hx]
      omega
    · have hp := edge_distance_of_notMem hG huv hx
      simp [hx]
      omega
  unfold transmission childSide
  rw [← Finset.sum_sub_distrib]
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_filter]
  simp

omit [DecidableEq V] in
private theorem sum_threshold (h : V → ℚ) (S : Finset V) (alpha : ℚ) :
    (∑ v ∈ S, h v) ≤ S.card * alpha + ∑ v : V, max 0 (h v - alpha) := by
  classical
  calc
    _ ≤ ∑ v ∈ S, (alpha + max 0 (h v - alpha)) := by
      apply Finset.sum_le_sum
      intro v _
      have hh := le_max_right (0 : ℚ) (h v - alpha)
      linarith
    _ = S.card * alpha + ∑ v ∈ S, max 0 (h v - alpha) := by
      simp [Finset.sum_add_distrib, nsmul_eq_mul]
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ =>
        le_max_left (0 : ℚ) _

omit [DecidableEq V] in
theorem spread_threshold (h : V → ℚ) (hi lo : Finset V) (k : ℕ)
    (hc_hi : hi.card = k) (hc_lo : lo.card = k) (alpha beta : ℚ) :
    (∑ v ∈ hi, h v) - (∑ v ∈ lo, h v) ≤
      k * beta + ((Fintype.card V : ℚ) - k) * alpha -
        ∑ v : V, (min (h v) alpha - max 0 (h v - beta)) := by
  classical
  have ht := sum_threshold h hi beta
  have hb := sum_threshold (fun v => -h v) lo (-alpha)
  rw [hc_hi] at ht
  rw [hc_lo] at hb
  simp only [Finset.sum_neg_distrib, neg_sub_neg] at hb
  have hpoint (v : V) : min (h v) alpha = alpha - max 0 (alpha - h v) := by
    rcases le_total (h v) alpha with hh | hh
    · rw [min_eq_left hh, max_eq_right (sub_nonneg.mpr hh)]
      ring
    · rw [min_eq_right hh, max_eq_left (sub_nonpos.mpr hh), sub_zero]
  simp only [hpoint, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

end D5.S3.Combinatorics.Graph.Distances.Transmission
