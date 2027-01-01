/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Complete
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Complete
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Real completeness and balanced eleven-party Boolean separation. -/


import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Rational
import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Boundary
import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Unit


/-! Real completeness and balanced eleven-party Boolean separation. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {P L R : ℕ} {V : Type} [Fintype V]

public theorem rational_hei_valid_iff_exists_rational_rcm (s : Spec ℚ P L R)
    (hz : ZeroConsistent s) : Valid (realSpec s) ↔ ∃ f, IsBoxRealContractionMap s f := by
  constructor
  · intro hv
    apply (hei_valid_iff_exists_rcm s hz).mp
    intro W inst G hb
    have h := hv (realGraph G) hb
    unfold Holds at h
    simp only [realSpec, ← cast_entropy G _ hb] at h
    unfold Holds
    exact_mod_cast h
  · rintro ⟨f, hf⟩
    apply rcm_valid _ (f := fun x j => (f x j : ℝ))
    constructor
    · intro a
      funext j
      simp only [realSpec, hf.1.1, bits, cast_bit]
    · intro u v
      have h : ((dist s.β (f u) (f v) : ℚ) : ℝ) ≤ ((dist s.α (bits u) (bits v) : ℚ) : ℝ) := by
        exact_mod_cast hf.1.2 u v
      simpa [dist, bits, realSpec, cast_bit] using h

end D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
