/- GID: D5/S3/Combinatorics/Poset/OrderPolytope/ConditionalWindow
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/OrderPolytope/ConditionalWindow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Order slice gap identities give the normalized coordinate variance bound. -/
import D5.S3.Combinatorics.Poset.OrderPolytope.NormalizedSlice
import D5.S3.Combinatorics.Poset.OrderPolytope.WindowVariance

open MeasureTheory Set

namespace AiresKahn

/-- The FKG half of the normalized variance bound. The marginal law and the
three moment identities are supplied by disintegrating the full order-polytope
law. Positivity of the slices is needed only for the normalization. -/
theorem variance_le_window_of_slice_gaps {ι : Type*} [Fintype ι] [Preorder ι]
    (pred succ : Finset ι) {μ : Measure ℝ} [IsProbabilityMeasure μ] {W L₂ : ℝ}
    (hmass : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 < sliceMoment (↑pred : Set ι) (↑succ : Set ι) t (fun _ => 1))
    (hunit : ∀ᵐ t ∂μ, t ∈ Ioo 0 1)
    (hAm : Measurable (lowerGapRatio pred (↑succ : Set ι)))
    (hBm : Measurable (upperGapRatio (↑pred : Set ι) succ))
    (hAb : ∀ᵐ t ∂μ, ‖lowerGapRatio pred (↑succ : Set ι) t‖ ≤ 1)
    (hBb : ∀ᵐ t ∂μ, ‖upperGapRatio (↑pred : Set ι) succ t‖ ≤ 1)
    (hW : 0 < W)
    (hleft : (∫ t, t * lowerGapRatio pred (↑succ : Set ι) t ∂μ) = W / 2)
    (hright : (∫ t, (1 - t) * upperGapRatio (↑pred : Set ι) succ t ∂μ) = W / 2)
    (hdiff : (∫ t, t * (t * lowerGapRatio pred (↑succ : Set ι) t) ∂μ) -
      (∫ t, (1 - t) * (t * upperGapRatio (↑pred : Set ι) succ t) ∂μ) = L₂ / 6) :
    let H := ∫ t, t ∂μ
    ((∫ t, t ^ 2 ∂μ) - H ^ 2) / (H * (1 - H)) ≤ L₂ / (3 * W) := by
  exact variance_le_window_of_monotone_gaps hunit hAm hBm hAb hBb
    (lowerGapRatio_monotoneOn pred (↑succ : Set ι) hmass)
    (upperGapRatio_antitoneOn (↑pred : Set ι) succ hmass)
    hW hleft hright hdiff

end AiresKahn
