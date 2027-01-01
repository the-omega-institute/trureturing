/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.SimplexMulticontractionSoundTernaryReal; result=D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.real_simplex_refutation; claim=D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.SimplexMulticontractionSoundTernaryReal
   digest: Finite deterministic separations and the real simplex obstruction. -/


import D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps.Box
import D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps.Examples
import D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps.Obstruction
import D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps.Rational


/-! Deterministic separations and the real simplex obstruction for finite multiway cuts. -/

set_option autoImplicit false

attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

public theorem real_obstruction : ¬ Valid (liftSpec badSpec) := by
  intro h
  have hz : ZeroConsistent badSpec := by
    intro j e; norm_num [badSpec] at e
  obtain ⟨m, hm⟩ := (rational_hmec_iff badSpec hz).mp h
  exact simplex_multicontraction_unsound.2.2.2 (distributional_mcm_sound badSpec hm)

public theorem real_simplex_unsound :
    IsSimplexMulticontractionMap (liftSpec badSpec)
      (fun u j i => (witness u j i : ℝ)) ∧ ¬ Valid (liftSpec badSpec) := by
  have h := simplex_certificate
  refine ⟨⟨fun u j => ⟨fun i => Rat.cast_nonneg.mpr ((h.1 u j).1 i), ?_⟩,
    fun a j => ?_, fun u v => ?_⟩, real_obstruction⟩
  · exact cast_normalized (witness u j) (h.1 u j).2
  · funext i
    simp [liftSpec, h.2.1, atom]
    by_cases he : badSpec.y a j = i <;> simp [he]
  · have t := Rat.cast_le (K := ℝ) |>.mpr (h.2.2 u v)
    simp only [dist, tv, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_abs,
      Rat.cast_sub, Rat.cast_ofNat, castD] at t
    exact t

public def SimplexMulticontractionSoundTernaryReal : Prop :=
  ∀ (A I J : Type) [Fintype A] [Fintype I] [Fintype J]
    (s : Spec ℝ A (fun _ : I => T) (fun _ : J => T))
    (f : Cube (fun _ : I => T) → (j : J) → T → ℝ),
    IsSimplexMulticontractionMap s f → Valid s

public theorem real_simplex_refutation : ¬ SimplexMulticontractionSoundTernaryReal := by
  intro h
  exact real_simplex_unsound.2
    (h Six T Unit (liftSpec badSpec) (fun u j i => (witness u j i : ℝ)) real_simplex_unsound.1)

end D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps
-- The utility header binds the complete qualified claim and result selectors.
set_option linter.style.longLine.maxLineLength 440
