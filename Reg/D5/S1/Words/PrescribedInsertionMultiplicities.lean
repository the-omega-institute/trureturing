import D5.S1.Words.PrescribedInsertionMultiplicities
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Batteries.Tactic.OpenPrivate

/-!
# Registrations for prescribed insertion degrees

The first law reads the spectrum specified by the list. The second reads
the spectrum obtained by varying the finite host language.
-/

namespace Reg.D5.S1.Words.PrescribedInsertionMultiplicities

open _root_.D5.S1.Words.HughesUnaryInsertion
open _root_.D5.S1.Words.IterationDepthNoGap
open _root_.D5.S1.Words.UniversalInsertionSpectrum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open private first_output from D5.S1.Words.PrescribedInsertionMultiplicities

set_option autoImplicit false
set_option relaxedAutoImplicit false

private theorem first_degree {B : Set (List Bool)} (hne : B.Nonempty) (m : ℕ) :
    (degrees {List.replicate m true} B).Nonempty := by
  obtain ⟨w, hw⟩ := first_output hne m
  exact ⟨1, by decide, w, hw, fun _ hj _ => hj⟩

namespace prescribe

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun N => Fin N → ℕ) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ r => insert 1 (Set.range r)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (m N : ℕ) (_hm : 2 ≤ m) (r : Fin N → ℕ)
    (_hr : ∀ t, 2 ≤ r t ∧ r t ≤ m),
    let Y := 2 * m ^ 2 + (2 * m + 1) * N
    let A : Set (List Bool) := {List.replicate m true}
    ∃ (B : Set (List Bool)) (f : Fin N → List Bool),
      B.Finite ∧ B.Nonempty ∧
      (∀ v ∈ B, v.count true + m = Y ∧ v.count false = m - 1 ∧
        spectrum (List.replicate m true) v = {k | 1 ≤ k ∧ k ≤ m}) ∧
      Function.Injective f ∧
      (∀ t, (f t).count true = Y ∧ (f t).count false = m - 1) ∧
      (∀ k : ℕ, 0 < k → ∀ w : List Bool,
        w ∈ fixedDegreeInsertion k A B ↔
          w.count true = Y ∧ w.count false = m - 1 ∧ ∀ t, w = f t → r t ≤ k) ∧
      (fixedDegreeInsertion 1 A B).ncard = (Y + m - 1).choose (m - 1) - N ∧
      (∀ k : ℕ, 0 < k →
        {w : List Bool | w ∈ fixedDegreeInsertion (k + 1) A B ∧
          w ∉ fixedDegreeInsertion k A B}.ncard = {t : Fin N | r t = k + 1}.ncard) ∧
      degrees A B = R.readout () N r

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨B, _, _, hne, _, _, _, _, _, _, hd⟩ :=
    h 2 0 (by decide) Fin.elim0 (by intro t; exact Fin.elim0 t)
  have : degrees {List.replicate 2 true} B = ∅ := hd
  exact (first_degree hne 2).ne_empty this

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro ⟨⟩
  refine ⟨1, (fun _ => 2), (fun _ => 3), ?_⟩
  change insert 1 (Set.range (fun _ : Fin 1 => (2 : ℕ))) ≠
    insert 1 (Set.range (fun _ : Fin 1 => (3 : ℕ)))
  intro h
  have htwo : 2 ∈ insert 1 (Set.range (fun _ : Fin 1 => (2 : ℕ))) :=
    Or.inr ⟨0, rfl⟩
  rw [h] at htwo
  simp at htwo

def sourceRegistration : Registration arena
    (type_of% @_root_.D5.S1.Words.PrescribedInsertionMultiplicities.prescribe) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@_root_.D5.S1.Words.PrescribedInsertionMultiplicities.prescribe,
      rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S1.Words.PrescribedInsertionMultiplicities.prescribe)
      (Realization signature) Unit Unit where
  unitName := `Reg.D5.S1.Words.PrescribedInsertionMultiplicities.prescribe.unit
  realizationName :=
    `Reg.D5.S1.Words.PrescribedInsertionMultiplicities.prescribe.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => insert 1 (Set.range r)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.PrescribedInsertionMultiplicities
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg",
        "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end prescribe

namespace finite_spectra

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => Set (List Bool)) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ m B => degrees {List.replicate m true} B) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ S : Set ℕ, S.Finite → 1 ∈ S → (∀ k ∈ S, 0 < k) →
    ∃ (m : ℕ) (B : Set (List Bool)), 2 ≤ m ∧ B.Finite ∧ B.Nonempty ∧
      R.readout () m B = S

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, hd⟩ := h {1} (Set.finite_singleton _) (by simp) (by simp)
  exact (Set.singleton_nonempty (1 : ℕ)).ne_empty hd.symm

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro ⟨⟩
  refine ⟨2, {[]}, ∅, ?_⟩
  change degrees {List.replicate 2 true} {[]} ≠ degrees {List.replicate 2 true} ∅
  have h0 : degrees {List.replicate 2 true} ∅ = ∅ := by
    ext k
    constructor
    · rintro ⟨_, _, ⟨_, _, _, hv, _⟩, _⟩
      exact hv
    · intro h
      exact False.elim h
  rw [h0]
  exact (first_degree (Set.singleton_nonempty _) 2).ne_empty

def sourceRegistration : Registration arena
    (type_of% @_root_.D5.S1.Words.PrescribedInsertionMultiplicities.finite_spectra) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@_root_.D5.S1.Words.PrescribedInsertionMultiplicities.finite_spectra,
      rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S1.Words.PrescribedInsertionMultiplicities.finite_spectra)
      (Realization signature) Unit Unit where
  unitName := `Reg.D5.S1.Words.PrescribedInsertionMultiplicities.finite_spectra.unit
  realizationName :=
    `Reg.D5.S1.Words.PrescribedInsertionMultiplicities.finite_spectra.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m B => degrees {List.replicate m true} B)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.PrescribedInsertionMultiplicities
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg",
        "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end finite_spectra

end Reg.D5.S1.Words.PrescribedInsertionMultiplicities
