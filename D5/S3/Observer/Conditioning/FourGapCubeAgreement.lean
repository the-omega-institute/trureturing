/- GID: D5/S3/Observer/Conditioning/FourGapCubeAgreement
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/FourGapCubeAgreement
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four separated contrast multiples suffice for exact ternary recovery of optimal noisy six-bit phase agreement. -/
import D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement

noncomputable section
namespace D5.S3.Observer.Conditioning.FourGapCubeAgreement
open NonwrappingCubePhaseFits NoisyCubeIntegerAgreement

/-- The first four nonzero integer multiples clear eight times the angular error. -/
def fourGap (z : Phase) (ε : ℝ) : Prop :=
  ∀ k : ℤ, k ≠ 0 → |k| ≤ 4 → 8 * ε < ‖k • z‖

/-- Largest achievable agreement is unchanged by installation of integer ternary fits when
each of the first four contrast multiples stays farther than eight noise radii from zero. -/
theorem four_gap_agreement (p : Window 6) (nonneg : 0 ≤ p.radius)
    (gap : fourGap p.trial.contrast p.radius) :
    (∃ (c : ℤ) (e : Fin 6 → ℤ), (∀ i, |e i| ≤ 1) ∧ observed p ≤ integerScore p.trial c e) ∧
    ∀ (c : ℤ) (e : Fin 6 → ℤ), integerScore p.trial c e ≤ noisyScore (install p.trial c e) p.radius := by
  apply stable_agreement_comparison p nonneg
  intro _ k hk bound
  norm_num at bound ⊢
  exact gap k hk bound


end D5.S3.Observer.Conditioning.FourGapCubeAgreement
