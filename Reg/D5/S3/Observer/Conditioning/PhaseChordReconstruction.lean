import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.PhaseChordReconstruction
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.PhaseChordReconstruction
open _root_.D5.S3.Observer.Conditioning.PhaseChordReconstruction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev reportedOffset := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization reportedOffset := realize reportedOffset (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization reportedOffset := realize reportedOffset (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence reportedOffset measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

abbrev chordArena : Arena where
  signature := reportedOffset
  Law observer := ∀ (x y c s : ℝ) (_inside : x ^ 2 + y ^ 2 < 1) (_unit : c ^ 2 + s ^ 2 = 1)
    (a b p : ℝ),
    ((a < 0 ∧ 0 < b ∧ 0 < p ∧ p < 1 ∧ onCircle x y c s (observer.readout () () a) ∧
      onCircle x y c s b ∧ p * a + (1 - p) * b = 0) ↔ prescribed x y c s a b p) ∧
    (prescribed x y c s a b p → p * a ^ 2 + (1 - p) * b ^ 2 = 1 - (x ^ 2 + y ^ 2))

private theorem erased_fails : ¬ chordArena.Law erased := by
  intro law
  have choice : prescribed 0 0 1 0 (-1) 1 (1/2) := by
    norm_num [prescribed, halfSpan]
  have test := (law 0 0 1 0 (by norm_num) (by norm_num) (-1) 1 (1/2)).1.mpr choice
  have bad := test.2.2.2.2.1
  change onCircle 0 0 1 0 0 at bad
  norm_num [onCircle] at bad

def registrationEvidence : Registration chordArena (type_of% (@chord_law_iff)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@chord_law_iff,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity chordArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chord_law_iff) (Realization reportedOffset) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.PhaseChordReconstruction.chord_law_iff.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.PhaseChordReconstruction.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨chordArena⟩
  objectArena := .source ⟨chordArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chordArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reportedOffset (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the negative endpoint displacement.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.PhaseChordReconstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.PhaseChordReconstruction
