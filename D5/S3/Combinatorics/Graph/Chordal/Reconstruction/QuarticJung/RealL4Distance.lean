/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Distance
   generality: G
   mirror-B: none(waiver:covered-by-j4-l4-exact-and-quantum-separation-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coordinate quartic distances recover powers of the real ell-four norm. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SignProjection

/-! # Quartic coordinate distance -/

namespace SimpleGraph.QuarticJung

open LpHullGap (CoordinateSpace)

noncomputable section

scoped instance coordinateFourExponent : Fact (1 ≤ ENNReal.ofReal (4 : ℝ)) :=
  ⟨by norm_num⟩

/-- The fourth power of the real coordinate distance. -/
def quarticDistance {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ t, (x t - y t) ^ 4

/-- The quartic coordinate formula computes the fourth power of the ambient norm. -/
theorem quarticDistance_eq_norm_pow {d : ℕ} (x y : CoordinateSpace 4 d) :
    quarticDistance (fun t => x t) (fun t => y t) = ‖x - y‖ ^ 4 := by
  have h := LpHullGap.coordinate_norm_rpow (p := 4) (by norm_num) (x - y)
  have h4 : ‖x - y‖ ^ (4 : ℕ) = ∑ t, |x t - y t| ^ (4 : ℕ) := by
    simpa only [← Real.rpow_natCast, Nat.cast_ofNat, PiLp.sub_apply] using h
  rw [h4]
  apply Finset.sum_congr rfl
  intro t _
  rw [← abs_pow, abs_of_nonneg (by positivity)]

end

end SimpleGraph.QuarticJung
