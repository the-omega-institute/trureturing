import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.VolumeMoment

/-! Source-bound observations for the normalized Bell-diagonal CHSH second moments. -/

namespace Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.VolumeMoment

open _root_.D5.S3.Quantum.Entanglement.BellDiagonalCHSH
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Set MeasureTheory

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev momentSignature := signature Unit (fun _ => Set Triple) (fun _ => ℝ)

private def normalizedMoment (s : Set Triple) : ℝ :=
  (∫ p in s, scoreSq p.1 p.2.1 p.2.2 ∂volume) / volume.real s

private def actualMoment : Realization momentSignature :=
  realize momentSignature (fun _ _ s => normalizedMoment s) (fun e => nomatch e)

private def zeroMoment : Realization momentSignature :=
  realize momentSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem moment_dependence : ObservationalDependence momentSignature actualMoment := by
  intro i
  refine ⟨(), octahedron, tetrahedron, ?_⟩
  change normalizedMoment octahedron ≠ normalizedMoment tetrahedron
  unfold normalizedMoment
  rw [octahedron_score_second_moment, tetrahedron_score_second_moment]
  norm_num

abbrev octahedronArena : Arena where
  signature := momentSignature
  Law R := R.readout () () octahedron = 13 / 45

abbrev tetrahedronArena : Arena where
  signature := momentSignature
  Law R := R.readout () () tetrahedron = 47 / 90

private theorem zero_fails_octahedron : ¬ octahedronArena.Law zeroMoment := by
  change ¬ ((0 : ℝ) = 13 / 45)
  norm_num

private theorem zero_fails_tetrahedron : ¬ tetrahedronArena.Law zeroMoment := by
  change ¬ ((0 : ℝ) = 47 / 90)
  norm_num

def octahedronSource : Registration octahedronArena
    (type_of% @octahedron_score_second_moment) where
  actual := actualMoment
  bridge := Iff.rfl
  variation := ⟨octahedron_score_second_moment, zeroMoment, zero_fails_octahedron⟩
  sensitivity := sensitivity octahedronArena.Law actualMoment zeroMoment zero_fails_octahedron
  dependence := moment_dependence

def tetrahedronSource : Registration tetrahedronArena
    (type_of% @tetrahedron_score_second_moment) where
  actual := actualMoment
  bridge := Iff.rfl
  variation := ⟨tetrahedron_score_second_moment, zeroMoment, zero_fails_tetrahedron⟩
  sensitivity := sensitivity tetrahedronArena.Law actualMoment zeroMoment zero_fails_tetrahedron
  dependence := moment_dependence

def octahedronAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@octahedron_score_second_moment) (Realization momentSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.VolumeMoment.octahedronUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.VolumeMoment.octahedronSource
  realizationSource := none
  generated := false
  arena := .source ⟨octahedronArena⟩
  objectArena := .source ⟨octahedronArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source octahedronArena ⟨octahedronSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize momentSignature (fun _ _ s => normalizedMoment s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.VolumeMoment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def tetrahedronAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tetrahedron_score_second_moment) (Realization momentSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.VolumeMoment.tetrahedronUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.VolumeMoment.tetrahedronSource
  realizationSource := none
  generated := false
  arena := .source ⟨tetrahedronArena⟩
  objectArena := .source ⟨tetrahedronArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tetrahedronArena ⟨tetrahedronSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize momentSignature (fun _ _ s => normalizedMoment s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.VolumeMoment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.VolumeMoment
