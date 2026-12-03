import D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent
import Reg.D5.S3.Combinatorics.FlattenedFubini.FixedContent
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound observations of fixed-content run-count attainability. -/

namespace Reg.D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent

open _root_.D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section Observations

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ m : ℕ, Fin m → ℕ) (fun p => Fin p.1) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p i => p.2 i) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, fun i => i.val + 1⟩, 0, 1, ?_⟩
  change (1 : ℕ) ≠ 2
  decide

private theorem one_pos : 0 < (1 : ℕ) := by decide

private theorem zeroAdmissible (i : Fin 1) : (fun _ : Fin 1 => 0) i ≤ i.val + 1 :=
  Nat.zero_le _

private theorem zeroSpectrum : Spectrum (fun _ : Fin 1 => 0) 0 := by
  refine ⟨by simp [maxMultiplicity], Nat.zero_le _, ?_⟩
  omega

private theorem noneAttains {r : ℕ} : ¬ Realizes (fun _ : Fin 1 => 0) r := by
  rintro ⟨w, hn, _, hc, _⟩
  exact _root_.Reg.D5.S3.Combinatorics.FlattenedFubini.FixedContent.noReducedZero hn hc

namespace Criterion

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m r : ℕ}, 0 < m → ∀ (a : Fin m → ℕ),
    (∀ i, 0 < R.readout () ⟨m, a⟩ i) →
    (Realizes a r ↔ (∀ i, a i ≤ i.val + 1) ∧ Spectrum a r)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hr := h (m := 1) (r := 0) one_pos (fun _ => 0) (fun _ => one_pos)
  exact noneAttains (hr.mpr ⟨zeroAdmissible, zeroSpectrum⟩)

def family : Registration arena (type_of% (@realizable_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@realizable_iff, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@realizable_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent.Criterion.unit
  realizationName := `Reg.D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent.Criterion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => p.2 i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "body", "arg"]
      stateBinder := 4, functionOperand := false
      stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Criterion

namespace Extrema

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ}, 0 < m → ∀ (a : Fin m → ℕ),
    (∀ i, 0 < R.readout () ⟨m, a⟩ i) → (∀ i, a i ≤ i.val + 1) →
    ∃ Rmax : ℕ, Spectrum a Rmax ∧ (∀ s, Spectrum a s → s ≤ Rmax) ∧ Realizes a Rmax ∧
      ∀ s, Realizes a s ↔ maxMultiplicity a ≤ s ∧ s ≤ Rmax

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨R, _, _, hR, _⟩ := h (m := 1) one_pos (fun _ => 0)
    (fun _ => one_pos) zeroAdmissible
  exact noneAttains hR

def family : Registration arena (type_of% (@fixed_content_run_extrema)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_content_run_extrema, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_content_run_extrema) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent.Extrema.unit
  realizationName := `Reg.D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent.Extrema.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => p.2 i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "domain", "body", "arg"]
      stateBinder := 3, functionOperand := false
      stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Extrema

end Observations

end Reg.D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent
