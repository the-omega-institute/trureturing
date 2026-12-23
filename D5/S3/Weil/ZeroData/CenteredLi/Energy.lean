/- GID: D5/S3/Weil/ZeroData/CenteredLi/Energy
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/Energy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Moving packet approximation identifies the discrete square mean. -/

import D5.S3.Weil.ZeroData.CenteredLi.Core
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

open Filter
open scoped Topology

namespace D5.S3.Weil.ZeroData.CenteredLi

def PacketApproximation (c : ℕ → ℝ) (p : ℝ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ V₀ : ℝ, ∀ V : ℝ, V₀ ≤ V →
    ∀ᶠ N : ℕ in atTop, meanNorm (fun n => c n - p V n) N < ε

theorem packet_energy_squeeze (c : ℕ → ℝ) (p : ℝ → ℕ → ℝ)
    (T : ℝ) (L : ℝ → ℝ) (ell : ℝ)
    (happrox : PacketApproximation c p)
    (hfinite : ∀ V : ℝ, T ≤ V → Tendsto (fun N : ℕ =>
      meanNorm (fun n => p V n - p T n) N) atTop (𝓝 (L V)))
    (hL : Tendsto L atTop (𝓝 ell)) :
    Tendsto (fun N : ℕ => meanNorm (fun n => c n - p T n) N) atTop (𝓝 ell) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨V₀, hV₀⟩ := happrox (ε / 3) hthird
  have hcoef : ∀ᶠ V : ℝ in atTop, dist (L V) ell < ε / 3 :=
    (Metric.tendsto_nhds.mp hL) _ hthird
  obtain ⟨V, hV, hLV⟩ := ((eventually_ge_atTop (max T V₀)).and hcoef).exists
  have hfp : ∀ᶠ N : ℕ in atTop,
      dist (meanNorm (fun n => p V n - p T n) N) (L V) < ε / 3 :=
    (Metric.tendsto_nhds.mp (hfinite V ((le_max_left _ _).trans hV))) _ hthird
  filter_upwards [hV₀ V ((le_max_right _ _).trans hV), hfp] with N htail hpacket
  have hreverse := meanNorm_reverse_triangle
    (fun n => c n - p T n) (fun n => p V n - p T n) N
  have heq : (fun n => (c n - p T n) - (p V n - p T n)) =
      (fun n => c n - p V n) := by
    funext n
    ring
  rw [heq] at hreverse
  rw [Real.dist_eq] at hLV hpacket ⊢
  have htri := abs_sub_le
    (meanNorm (fun n => c n - p T n) N)
    (meanNorm (fun n => p V n - p T n) N) ell
  have htri' := abs_sub_le
    (meanNorm (fun n => p V n - p T n) N) (L V) ell
  linarith

theorem packet_square_energy_squeeze (c : ℕ → ℝ) (p : ℝ → ℕ → ℝ)
    (T : ℝ) (L : ℝ → ℝ) (ell : ℝ)
    (happrox : PacketApproximation c p)
    (hfinite : ∀ V : ℝ, T ≤ V → Tendsto (fun N : ℕ =>
      meanNorm (fun n => p V n - p T n) N) atTop (𝓝 (L V)))
    (hL : Tendsto L atTop (𝓝 ell)) :
    Tendsto (fun N : ℕ => meanSquare (fun n => c n - p T n) N)
      atTop (𝓝 (ell ^ 2)) := by
  simpa only [meanNorm_sq] using
    (packet_energy_squeeze c p T L ell happrox hfinite hL).pow 2

end D5.S3.Weil.ZeroData.CenteredLi
