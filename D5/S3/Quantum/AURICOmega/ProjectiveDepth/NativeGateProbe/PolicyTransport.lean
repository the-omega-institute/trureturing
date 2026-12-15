/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/PolicyTransport
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transport the optimal fixed-gate query bounds to any first native preparation. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Frame
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.AdaptiveCost

open Finset
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Observations
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Frame
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.AdaptiveCost

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.PolicyTransport

/-- Native projective records when the first preparation is any native direction. -/
def originalRecord (first : Side) (second : Side → Side) (a : Address) : Side × Side :=
  let h := outputLabel first a
  (h, outputLabel (second h) a)

private def recordChange (first : Side) : Side × Side ≃ Side × Side :=
  (normalizePreparation first).prodCongr (normalizePreparation first)

private theorem normalize_record (first : Side) (second : Side → Side) (a : Address) :
    recordChange first (originalRecord first second a) =
      adaptiveRecord (normalizePolicy first second) (reframeAddress first a) :=
  normalize_adaptive_records first second a

/-- The limit of 48 correct guesses applies to all first preparations and
adaptive second choices with a deterministic guess. -/
theorem any_first_correct_guesses_le (first : Side) (second : Side → Side)
    (guess : Side × Side → Address) :
    (univ.filter (fun a => guess (originalRecord first second a) = a)).card ≤ 48 := by
  let e := reframeAddress first
  let g := e ∘ guess ∘ (recordChange first).symm
  have point (a : Address) :
      g (adaptiveRecord (normalizePolicy first second) (e a)) = e a ↔
        guess (originalRecord first second a) = a := by
    rw [show adaptiveRecord (normalizePolicy first second) (e a) =
        recordChange first (originalRecord first second a) from (normalize_record _ _ _).symm]
    simp only [g,Function.comp_apply,Equiv.symm_apply_apply]
    exact e.injective.eq_iff
  have count := e.sum_comp (fun a =>
    if g (adaptiveRecord (normalizePolicy first second) a) = a then (1 : ℕ) else 0)
  simp only [point] at count
  rw [← Finset.card_filter, ← Finset.card_filter] at count
  rw [count]
  exact adaptive_correct_guesses_le (normalizePolicy first second) g

/-- Stopping at two readings requires a singleton transcript fiber. -/
def originalResolved (first : Side) (second : Side → Side) (a : Address) : Prop :=
  ∀ b : Address, originalRecord first second b = originalRecord first second a → b = a

instance (first : Side) (second : Side → Side) (a : Address) :
    Decidable (originalResolved first second a) := by
  unfold originalResolved
  infer_instance

private theorem original_resolved_eq (first : Side) (second : Side → Side) (a : Address) :
    originalResolved first second a ↔ resolvedByTwo (normalizePolicy first second) (reframeAddress first a) := by
  constructor
  · intro resolved b h
    obtain ⟨c,rfl⟩ := (reframeAddress first).surjective b
    rw [← normalize_record first second c, ← normalize_record first second a] at h
    exact congrArg _ (resolved c ((recordChange first).injective h))
  · intro resolved b h
    have hb := congrArg (recordChange first) h
    rw [normalize_record first second b, normalize_record first second a] at hb
    exact (reframeAddress first).injective (resolved _ hb)

/-- A single native reading always leaves another possible fixed address. -/
theorem any_first_needs_two (first : Side) (a : Address) :
    ∃ b : Address, b ≠ a ∧ outputLabel first b = outputLabel first a := by
  obtain ⟨b, hb, he⟩ := unresolved_first (reframeAddress first a)
  obtain ⟨c,rfl⟩ := (reframeAddress first).surjective b
  refine ⟨c, fun h => hb (congrArg (reframeAddress first) h), ?_⟩
  apply (normalizePreparation first).injective
  rw [normalize_first_label,normalize_first_label]
  exact he

/-- Under the uniform prior the optimal total count is at least 160, and a
third read is needed for some fixed address for every first and second policy. -/
theorem any_first_worst_and_total (first : Side) (second : Side → Side) :
    (160 ≤ ∑ a : Address, (if originalResolved first second a then 2 else 3)) ∧
      ∃ a : Address, ¬ originalResolved first second a := by
  have h := sharp_native_cost
  let rel := normalizePolicy first second
  constructor
  · have total := (reframeAddress first).sum_comp (twoReadingCost rel)
    refine (h.1 rel).trans_eq (total.symm.trans ?_)
    apply Finset.sum_congr rfl
    intro a _
    have eq := original_resolved_eq first second a
    change (if resolvedByTwo (normalizePolicy first second) (reframeAddress first a)
      then 2 else 3) = (if originalResolved first second a then 2 else 3)
    by_cases ha : originalResolved first second a
    · rw [ite_eq_left ha, ite_eq_left (eq.mp ha)]
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha (eq.mpr h))]
  · obtain ⟨b,hb⟩ := h.2.1 rel
    obtain ⟨a,rfl⟩ := (reframeAddress first).surjective b
    refine ⟨a, fun ha => ?_⟩
    have h' := (original_resolved_eq first second a).mp ha
    simp [twoReadingCost, rel, h'] at hb

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.PolicyTransport
