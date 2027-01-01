/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Rational certificates characterize real validity with zero-output consistency. -/


import Mathlib.Data.Rat.BigOperators
import D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps.Dual



/-! Rational certificates characterize real validity under zero-output consistency. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A I J V E : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype E]
variable {X : I → Type} {Y : J → Type}
variable [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
variable [∀ i, Nonempty (X i)] [∀ j, Nonempty (Y j)]

variable (s : Spec ℚ A X Y) (g : Graph ℚ A V E)

public def liftSpec : Spec ℝ A X Y :=
  ⟨s.x, s.y, fun i => s.α i, fun j => s.β j,
    fun i => by exact_mod_cast s.ha i, fun j => by exact_mod_cast s.hb j⟩
public def liftGraph : Graph ℝ A V E :=
  ⟨g.b, g.l, g.r, fun e => g.w e, fun e => by exact_mod_cast g.hw e⟩

public theorem castD {C : Type} (x y : C) : ((δ x y : ℚ) : ℝ) = δ x y := by
  unfold δ; split <;> simp

public theorem cast_normalized {C : Type} [Fintype C] (p : C → ℚ) (h : ∑ i, p i = 1) :
    ∑ i, (p i : ℝ) = 1 := by
  rw [← Rat.cast_sum, h, Rat.cast_one]

omit [Fintype A] [Fintype V] in
private theorem castCut {C : Type} (c : V → C) :
    ((cut g c : ℚ) : ℝ) = cut (liftGraph g) c := by
  simp [cut, castD, liftGraph]

public theorem cast_entropy {C : Type} [Fintype C] [Nonempty C] (B : A → C)
    (hb : Function.Injective g.b) : ((S g B : ℚ) : ℝ) = S (liftGraph g) B := by
  have q := minimum g hb B
  have r := minimum (liftGraph g) hb B
  apply le_antisymm
  · have h := q.2 _ r.1
    rw [show S (liftGraph g) B = _ from (castCut g (opt (liftGraph g) B)).symm]
    exact_mod_cast h
  · exact (r.2 _ q.1).trans_eq (castCut g (opt g B)).symm

public theorem rational_hmec_iff (hz : ZeroConsistent s) :
    Valid (liftSpec s) ↔ ∃ m, IsDistributionalMulticontractionMap s m := by
  constructor
  · intro hv
    apply (hmec_valid_iff_exists_distributional_mcm s hz).mp
    intro W F _ _ G hb
    have h := hv (liftGraph G) hb
    unfold Holds at h
    simp only [liftSpec, ← cast_entropy G _ hb] at h
    unfold Holds
    exact_mod_cast h
  · rintro ⟨m, hm⟩
    refine distributional_mcm_sound (liftSpec s) (m := fun j p => (m j p : ℝ))
      ⟨fun j p => by exact Rat.cast_nonneg.mpr (hm.1 j p), fun j => ?_, fun u v => ?_⟩
    · exact cast_normalized (m j) (hm.2.1 j)
    · have h := Rat.cast_le (K := ℝ) |>.mpr (hm.2.2 u v)
      simp only [dist, sep, Rat.cast_sum, Rat.cast_mul, castD] at h
      exact h

end D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps
