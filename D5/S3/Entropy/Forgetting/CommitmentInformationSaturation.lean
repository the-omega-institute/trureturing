/- GID: D5/S3/Entropy/Forgetting/CommitmentInformationSaturation
   generality: G
   mirror-B: D5/B/S3/Entropy/Forgetting/CommitmentInformationSaturation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: Complete future recovery saturates the commitment information bound. -/

import D5.S3.Entropy.Forgetting.ConditionalInformationForgetting

/- Library-search audit trail (2026-08-27):
   * Exact family hits `pushforward`, `readoutTargetLaw`, `targetResidualEntropy`,
     `xyProjection`, `xzProjection`, and `conditionalMutualInformation` are imported.
   * `conditional_information_forgetting` proves monotonicity under future
     postprocessing, but no frozen theorem states the zero-residual saturation
     equality proved below.
   * Pinned Mathlib searches for finite conditional entropy and conditional
     mutual information found no real-valued finite-law interface matching this carrier. -/

noncomputable section

namespace D5.S3.Entropy.Forgetting.CommitmentInformationSaturation

open D5.S3.ConceptDynamics.Communication.TranslationLossMonotonicity
open D5.S3.Entropy.Forgetting.CapacityMonotone
open D5.S3.Entropy.Submodularity.ConditionalMutualInformation

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- If the environment and future record leave zero residual uncertainty about
the current commitment, then the conditional information carried to the future
equals the commitment entropy remaining after conditioning on the environment. -/
theorem commitment_information_saturation
    {Sample Environment Commitment Future : Type*}
    [Fintype Sample] [Fintype Environment] [Fintype Commitment] [Fintype Future]
    (mass : Sample -> Real) (hmass : forall sample, 0 <= mass sample)
    (environment : Sample -> Environment)
    (commitment : Sample -> Commitment) (future : Sample -> Future)
    (hrecovery :
      targetResidualEntropy mass
        (fun sample => (environment sample, future sample)) commitment = 0) :
    conditionalMutualInformation
        (pushforward (fun sample =>
          (environment sample, (commitment sample, future sample))) mass) =
      targetResidualEntropy mass environment commitment := by
  simpa only [hrecovery, sub_zero] using
    ConditionalInformationForgetting.conditional_information_eq_residual_difference
      mass environment commitment future hmass

#print axioms commitment_information_saturation

end D5.S3.Entropy.Forgetting.CommitmentInformationSaturation
