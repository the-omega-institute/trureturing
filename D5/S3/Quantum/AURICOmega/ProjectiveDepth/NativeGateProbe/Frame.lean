/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/Frame
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalize any native preparation and its adaptive records. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Observations
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativePreparations

open Equiv Finset
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativePreparations
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Observations

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Frame

private theorem sameProjectiveClass_iff {p q : ℍ[ℚ]} :
    sameProjectiveClass p q ↔ signQuotient p = signQuotient q := by
  constructor
  · intro h
    have hp : p = q ∨ p = -q := of_decide_eq_true h
    exact Quotient.sound (s := signSetoid ℚ) hp
  · intro h
    have hp : p = q ∨ p = -q := Quotient.exact h
    apply decide_eq_true
    exact hp

private theorem representatives_distinct : ∀ p : Side × Side,
    sameProjectiveClass (projectiveHurwitz p.1) (projectiveHurwitz p.2) → p.1 = p.2 := by
  decide +kernel

private theorem label_injective : Function.Injective
    (fun p : Side => signQuotient (projectiveHurwitz p)) :=
  fun {p q} h => representatives_distinct (p,q) (sameProjectiveClass_iff.mpr h)

theorem outputLabel_projects (q : Side) (a : Address) :
    rationalEndpoint (trigramAddress a) (projectiveHurwitz q) =
      signQuotient (projectiveHurwitz (outputLabel q a)) :=
  sameProjectiveClass_iff.mp (outputLabel_matches (q,a))

theorem native_readout_eq_iff (q : Side) (a b : Address) :
    rationalEndpoint (trigramAddress a) (projectiveHurwitz q) =
      rationalEndpoint (trigramAddress b) (projectiveHurwitz q) ↔
    outputLabel q a = outputLabel q b := by
  rw [outputLabel_projects, outputLabel_projects]
  exact label_injective.eq_iff

private theorem axis_residue_zero : ∀ r : Fin 4, rotationResidue (.inl r) = 0 := by
  decide +kernel

private theorem trigram_residue_nonzero : ∀ r : Fin 8, rotationResidue (.inr r) ≠ 0 := by
  decide +kernel

private theorem conjugate_native_right (first : Side) (r : Fin 8) :
    ∃ b : Fin 8, conjugateLabel first (.inr r) = .inr b := by
  have h := conjugateLabel_residue first (.inr r)
  cases he : conjugateLabel first (.inr r) with
  | inl i =>
    rw [he, axis_residue_zero] at h
    exact False.elim (trigram_residue_nonzero r h.symm)
  | inr b => exact ⟨b,rfl⟩

private def reframeRight (first : Side) (r : Fin 8) : Fin 8 :=
  Classical.choose (conjugate_native_right first r)

private theorem reframeRight_spec (first : Side) (r : Fin 8) :
    conjugateLabel first (.inr r) = .inr (reframeRight first r) :=
  Classical.choose_spec (conjugate_native_right first r)

private theorem reframeRight_inj (first : Side) : Function.Injective (reframeRight first) := by
  intro p q h
  have h' : conjugateLabel first (.inr p) = conjugateLabel first (.inr q) := by
    rw [reframeRight_spec, reframeRight_spec, h]
  exact Sum.inr_injective ((conjugateLabel first).injective h')

def reframeAddress (first : Side) : Address ≃ Address :=
  (Equiv.refl (Fin 8)).prodCongr (Equiv.ofBijective (reframeRight first)
    ⟨reframeRight_inj first, Finite.surjective_of_injective (reframeRight_inj first)⟩)

private theorem reframeAddress_spec (first : Side) (a : Address) :
    trigramAddress (reframeAddress first a) =
      ((trigramAddress a).1, conjugateLabel first (trigramAddress a).2) := by
  apply Prod.ext
  · rfl
  · exact (reframeRight_spec first a.2).symm

/-- Reframing any native first preparation by its inverse preserves the entire
projective endpoint and permutes the 64 fixed native addresses. -/
theorem normalize_fixed_address (first : Side) (q : ℍ[ℚ]) (a : Address) :
    rightFrame (star (projectiveHurwitz first)) (rationalEndpoint (trigramAddress a) q) =
      rationalEndpoint (trigramAddress (reframeAddress first a))
        (q * star (projectiveHurwitz first)) := by
  rw [reframeAddress_spec]
  exact sameProjectiveClass_iff.mp
    (normalize_native_endpoint first q (trigramAddress a))

theorem normalize_first_observation (first : Side) (a : Address) :
    rightFrame (star (projectiveHurwitz first))
      (rationalEndpoint (trigramAddress a) (projectiveHurwitz first)) =
        signQuotient (projectiveHurwitz (outputLabel neutral (reframeAddress first a))) := by
  rw [← outputLabel_projects]
  rw [reframeAddress_spec]
  exact sameProjectiveClass_iff.mp (normalize_native_first first (trigramAddress a))

private theorem relative_exists : ∀ p : Side × Side, ∃ q : Side,
    sameProjectiveClass (projectiveHurwitz p.2 * star (projectiveHurwitz p.1))
      (projectiveHurwitz q) := by
  decide +kernel

private def relativeLabel (first q : Side) : Side :=
  Classical.choose (relative_exists (first,q))

private theorem relativeLabel_spec (first q : Side) :
    sameProjectiveClass (projectiveHurwitz q * star (projectiveHurwitz first))
      (projectiveHurwitz (relativeLabel first q)) :=
  Classical.choose_spec (relative_exists (first,q))

private theorem star_rep_mul (first : Side) :
    star (projectiveHurwitz first) * projectiveHurwitz first = 1 := by
  revert first
  decide +kernel

private theorem relativeLabel_inj (first : Side) : Function.Injective (relativeLabel first) := by
  intro p q h
  have hp := sameProjectiveClass_iff.mp (relativeLabel_spec first p)
  have hq := sameProjectiveClass_iff.mp (relativeLabel_spec first q)
  rw [h] at hp
  have hsame := sameProjectiveClass_iff.mpr (hp.trans hq.symm)
  have hm := projective_mul_transport 1 (projectiveHurwitz first) hsame
  apply representatives_distinct (p,q)
  simpa only [one_mul,mul_assoc,star_rep_mul,mul_one] using hm

def normalizePreparation (first : Side) : Side ≃ Side :=
  Equiv.ofBijective (relativeLabel first)
    ⟨relativeLabel_inj first, Finite.surjective_of_injective (relativeLabel_inj first)⟩

/-- Every relative native query remains native. Its measured label is the
corresponding permutation of the original record. -/
theorem normalize_native_label (first q : Side) (a : Address) :
    normalizePreparation first (outputLabel q a) =
      outputLabel (normalizePreparation first q) (reframeAddress first a) := by
  apply label_injective
  let a' := reframeAddress first a
  let q' := relativeLabel first q
  change signQuotient (projectiveHurwitz (relativeLabel first (outputLabel q a))) =
    signQuotient (projectiveHurwitz (outputLabel q' a'))
  have h₀ := (sameProjectiveClass_iff.mp (relativeLabel_spec first (outputLabel q a))).symm
  have h₁ := congrArg (rightFrame (star (projectiveHurwitz first))) (outputLabel_projects q a)
  have h₂ := normalize_fixed_address first (projectiveHurwitz q) a
  have h₃ : rationalEndpoint (trigramAddress a') (projectiveHurwitz q * star (projectiveHurwitz first)) =
      rationalEndpoint (trigramAddress a') (projectiveHurwitz q') :=
    sameProjectiveClass_iff.mp (projective_mul_transport (projectiveHurwitz (.inr a'.1))
      (star (projectiveHurwitz (.inr a'.2))) (relativeLabel_spec first q))
  exact h₀.trans (h₁.symm.trans (h₂.trans (h₃.trans (outputLabel_projects q' a'))))

/-- The first label after the same record permutation is the identity reading. -/
theorem normalize_first_label (first : Side) (a : Address) :
    normalizePreparation first (outputLabel first a) =
      outputLabel neutral (reframeAddress first a) := by
  apply label_injective
  change signQuotient (projectiveHurwitz (relativeLabel first (outputLabel first a))) = _
  have h₀ := (sameProjectiveClass_iff.mp (relativeLabel_spec first (outputLabel first a))).symm
  have h₁ := congrArg (rightFrame (star (projectiveHurwitz first))) (outputLabel_projects first a)
  exact h₀.trans (h₁.symm.trans (normalize_first_observation first a))

/-- A deterministic adaptive second choice conjugates to a native choice at
the normalized first record. -/
def normalizePolicy (first : Side) (second : Side → Side) : Side → Side :=
  fun h => normalizePreparation first (second ((normalizePreparation first).symm h))

theorem normalize_adaptive_records (first : Side) (second : Side → Side) (a : Address) :
    (normalizePreparation first (outputLabel first a),
      normalizePreparation first (outputLabel (second (outputLabel first a)) a)) =
    adaptiveRecord (normalizePolicy first second) (reframeAddress first a) := by
  have h₀ := normalize_first_label first a
  apply Prod.ext
  · exact h₀
  · change normalizePreparation first (outputLabel (second (outputLabel first a)) a) =
      outputLabel (normalizePolicy first second (outputLabel neutral (reframeAddress first a)))
        (reframeAddress first a)
    rw [← h₀]
    simpa only [normalizePolicy,Equiv.symm_apply_apply] using
      normalize_native_label first (second (outputLabel first a)) a

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Frame
