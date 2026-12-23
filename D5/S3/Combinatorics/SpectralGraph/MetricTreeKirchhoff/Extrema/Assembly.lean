/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Extrema/Assembly
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Assembly. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Branches
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Interval

noncomputable section

open Set

namespace Pineda42339.SpinalMode

/-- Positive first frequency for every occupied diametral spine layout. -/
theorem exists_first_frequency {last : ℝ} {xs : List Attachment} (hlast : 0 < last)
    (hg : ∀ e ∈ xs, 0 < e.1) (hf : FitsAlong (totalLength last xs) 0 xs)
    (hoc : ∀ e ∈ xs, e.2 ≠ []) :
    ∃ k, IsLeast (Frequencies last xs) k := by
  rcases layout_cases hlast hg hf hoc with rfl | ⟨ls, rfl⟩ | ⟨k, hk⟩
  · exact ⟨_, Interval.least_frequency hlast⟩
  · refine ⟨_, Midpoint.least_frequency hlast ?_⟩
    intro l hl
    have h := hf.1 l hl
    exact ⟨h.1, by simpa only [zero_add] using h.2.1⟩
  · exact ⟨k, least_frequency_of_least_root hlast hg (totalLength_pos _ _ hlast hg) hf.fits hk⟩

/-- Every global maximum and minimum of every nonzero first mode of the
classical interval layout is separated by the full diametral spine length. -/
theorem first_mode_all_extrema {k last : ℝ} {xs : List Attachment} (hlast : 0 < last)
    (hg : ∀ e ∈ xs, 0 < e.1) (hf : FitsAlong (totalLength last xs) 0 xs)
    (hoc : ∀ e ∈ xs, e.2 ≠ []) (hmin : IsLeast (Frequencies last xs) k)
    (m : SpinalMode k last xs) (hN : m.initial.2 = 0) (hm : m.satisfies) (hn : ¬m.allZero)
    (p q : ModePoint last xs) (hp : ∀ r, m.valueAt r ≤ m.valueAt p)
    (hq : ∀ r, m.valueAt q ≤ m.valueAt r) : p.pathDistance q = totalLength last xs := by
  rcases layout_cases hlast hg hf hoc with rfl | ⟨ls, rfl⟩ | ⟨j, hj⟩
  · exact Interval.all_extrema hlast hmin m hN hm hn p q hp hq
  · apply Midpoint.all_extrema hlast ?_ hmin m hN hm hn p q hp hq
    intro l hl
    have h := hf.1 l hl
    exact ⟨h.1, by simpa only [zero_add] using h.2.1⟩
  · have hj' := least_frequency_of_least_root hlast hg (totalLength_pos _ _ hlast hg) hf.fits hj
    have hk := (hmin.2 hj'.1).trans_lt hj.1.2.1
    exact m.strict_first_mode_all_extrema hlast hg hf hmin hk hm hN hn p q hp hq

end Pineda42339.SpinalMode
