/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Extrema/Branches
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Branches. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Signed
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.MidpointPoints
import Mathlib.Data.List.Induction

noncomputable section

open Set

namespace Pineda42339

private theorem fitsAlong_last {last g start D : ℝ} {ls : List ℝ} {xs : List Attachment}
    (hfit : FitsAlong D start (xs ++ [(g, ls)])) (hD : D = start + totalLength last (xs ++ [(g, ls)])) :
    ∀ l ∈ ls, l ≤ last := by
  induction xs generalizing start with
  | nil =>
    intro l hl
    have hs := (hfit.1 l hl).2.2
    change D = start + (g + last) at hD
    linarith
  | cons a xs ih =>
    rcases a with ⟨a, lens⟩
    apply ih hfit.2
    change D = start + (a + totalLength last (xs ++ [(g, ls)])) at hD
    rw [← add_assoc] at hD
    exact hD

private theorem reverse_snoc_head (last g : ℝ) (ls : List ℝ) (xs : List Attachment) :
    ∃ rest, (reverseLayout last (xs ++ [(g, ls)])).2 = (last, ls) :: rest := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons a xs ih =>
    obtain ⟨rest, hr⟩ := ih
    exact ⟨rest ++ [((reverseLayout last (xs ++ [(g, ls)])).1, a.2)], by
      rcases a with ⟨a, bs⟩
      change (reverseLayout last (xs ++ [(g, ls)])).2 ++ [_] = _
      rw [hr]
      rfl⟩

private theorem root_of_short_right_gap {last : ℝ} {xs : List Attachment}
    (hlast : 0 < last) (hg : ∀ e ∈ xs, 0 < e.1)
    (hfit : FitsAlong (totalLength last xs) 0 xs) (hoc : ∀ e ∈ xs, e.2 ≠ [])
    (hne : xs ≠ []) (hshort : last < totalLength last xs / 2) :
    ∃ k, IsLeast (neumannRoots last xs) k := by
  have hD := totalLength_pos _ _ hlast hg
  have hD' := totalLength_reverseLayout last xs
  have hf' := reverseLayout_fits (totalLength last xs) last xs hfit.fits
  obtain ⟨before, g, ls, hxs⟩ : ∃ (before : List Attachment) (g : ℝ) (ls : List ℝ),
      xs = before ++ [(g, ls)] := by
    induction xs using List.reverseRecOn with
    | nil => exact (hne rfl).elim
    | append_singleton before a ih => exact ⟨before, a.1, a.2, by cases a; rfl⟩
  have hnls : ls ≠ [] := hoc (g, ls) (by simp [hxs])
  have hlen : ∀ l ∈ ls, l ≤ last := by
    apply fitsAlong_last (hD := by rw [← hxs, zero_add])
    rwa [← hxs]
  have hrev := reverse_snoc_head last g ls before
  rw [← hxs] at hrev
  obtain ⟨rest, hr⟩ := hrev
  have hD'' : totalLength (reverseLayout last xs).1 ((last, ls) :: rest) = totalLength last xs := by
    rw [← hr, hD']
  obtain ⟨k, hk, _⟩ := off_center_first_attachment
    (hD'' ▸ hD) (by rw [hD'', ← hr]; exact hf')
    ⟨hlast, by rw [hD'']; exact hshort⟩ hnls hlen
  rw [← hr, neumannRoots_reverseLayout] at hk
  exact ⟨k, hk⟩

/-- An occupied layout is either an interval, a midpoint star, or has
an attained strictly subthreshold first root. -/
theorem layout_cases {last : ℝ} {xs : List Attachment}
    (hlast : 0 < last) (hg : ∀ e ∈ xs, 0 < e.1)
    (hfit : FitsAlong (totalLength last xs) 0 xs) (hoc : ∀ e ∈ xs, e.2 ≠ []) :
    xs = [] ∨ (∃ ls, xs = [(last, ls)]) ∨ ∃ k, IsLeast (neumannRoots last xs) k := by
  rcases xs with _ | ⟨⟨g, ls⟩, rest⟩
  · exact Or.inl rfl
  right
  by_cases hleft : g < totalLength last ((g, ls) :: rest) / 2
  · right
    obtain ⟨k, hk, _⟩ := off_center_first_attachment (totalLength_pos _ _ hlast hg) hfit.fits
      ⟨hg (g, ls) (by simp), hleft⟩ (hoc (g, ls) (by simp))
      (fun l hl => by simpa only [zero_add] using (hfit.1 l hl).2.1)
    exact ⟨k, hk⟩
  by_cases hright : last < totalLength last ((g, ls) :: rest) / 2
  · exact Or.inr (root_of_short_right_gap hlast hg hfit hoc (by simp) hright)
  left
  cases rest with
  | nil =>
    change ¬ g < (g + last) / 2 at hleft
    change ¬ last < (g + last) / 2 at hright
    have he : g = last := by linarith [le_of_not_gt hleft, le_of_not_gt hright]
    exact ⟨ls, by rw [he]⟩
  | cons a rest =>
    have hdiff : last ≤ totalLength last rest := by
      clear hfit hleft hright hoc
      have ht : ∀ e ∈ rest, 0 ≤ e.1 := fun e he => (hg e (by simp [he])).le
      clear hg
      induction rest with
      | nil => exact le_rfl
      | cons e rest ih =>
        exact (ih (fun b hb => ht b (by simp [hb]))).trans
          (le_add_of_nonneg_left (ht e (by simp)))
    have hpos := hg a (by simp)
    change ¬ g < (g + (a.1 + totalLength last rest)) / 2 at hleft
    change ¬ last < (g + (a.1 + totalLength last rest)) / 2 at hright
    exfalso
    linarith [le_of_not_gt hleft, le_of_not_gt hright]

end Pineda42339
