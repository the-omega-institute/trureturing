import D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace Reg.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
  (sharp_normalized_flat_five_by_five_purity)
open _root_.Reg.Support

noncomputable section

private abbrev Joint := Fin 5 × Fin 5
private abbrev State := Matrix Joint Joint ℝ
private abbrev signature : Signature :=
  UniverseSingleReadout.signature Unit (fun _ => State) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ B => (B ^ 2).trace) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model :=
    IsGreatest {q : ℝ | ∃ B : State, B.PosSemidef ∧ B.trace = 1 ∧
      (∀ x y, productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
        (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y))) ∧
      model.readout () () B = q} ((89 : ℝ) / 625)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨B, _, _, _, hq⟩ := h.1
  change (0 : ℝ) = 89 / 625 at hq
  norm_num at hq

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨B, _, _, _, hq⟩ := sharp_normalized_flat_five_by_five_purity.1
  refine ⟨(), 0, B, ?_⟩
  change (((0 : State) ^ 2).trace) ≠ (B ^ 2).trace
  rw [hq]
  norm_num

def source : Registration arena (type_of% @sharp_normalized_flat_five_by_five_purity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_normalized_flat_five_by_five_purity, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_normalized_flat_five_by_five_purity) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity.sharp_normalized_flat_five_by_five_purity.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => (B ^ 2).trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

open _root_.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
  (raw_spectrum_of_maximal_flat_purity maximal_flat_purity_of_raw_spectrum)

private def prescribedSpectrum (i : Fin 25) : ℝ :=
  (([5, 4, 4, 4, 2, 2, 2, 2] : List ℝ)[(i : ℕ)]?).getD 0

namespace RawSpectrumOfMaximalFlatPurity

private abbrev indexSignature : Signature :=
  UniverseSingleReadout.signature Unit (fun _ => Fin 25) (fun _ => ℝ)

private def indexActual : Realization indexSignature :=
  realize indexSignature (fun _ _ i => prescribedSpectrum i) (fun e => nomatch e)

private def indexRejected : Realization indexSignature :=
  realize indexSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev indexArena : Arena where
  signature := indexSignature
  Law model := ∀ (B : State) (hB : B.PosSemidef)
    (_hflat : ∀ x y, productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
      (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y)))
    (_he : (B ^ 2).trace = (89 : ℝ) / 625) (i : Fin 25),
    (hB.smul (show (0 : ℝ) ≤ 25 by norm_num)).isHermitian.eigenvalues₀
      (Fin.cast (by decide : 25 = Fintype.card (Fin 5 × Fin 5)) i) =
      model.readout () () i

private theorem rejects_zero : ¬ indexArena.Law indexRejected := by
  intro law
  obtain ⟨B, hB, _, hflat, he⟩ := sharp_normalized_flat_five_by_five_purity.1
  have h := (raw_spectrum_of_maximal_flat_purity B hB hflat he 0).symm.trans
    (law B hB hflat he 0)
  change (5 : ℝ) = 0 at h
  norm_num at h

private theorem indexDependence : ObservationalDependence indexSignature indexActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (5 : ℝ) ≠ 4
  norm_num

def source : Registration indexArena (type_of% @raw_spectrum_of_maximal_flat_purity) where
  actual := indexActual
  bridge := Iff.rfl
  variation := ⟨@raw_spectrum_of_maximal_flat_purity, indexRejected, rejects_zero⟩
  sensitivity := UniverseSingleReadout.sensitivity indexArena.Law indexActual indexRejected rejects_zero
  dependence := indexDependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_spectrum_of_maximal_flat_purity) (Realization indexSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity.raw_spectrum_of_maximal_flat_purity.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity.RawSpectrumOfMaximalFlatPurity.source
  realizationSource := none
  generated := false
  arena := .source ⟨indexArena⟩
  objectArena := .source ⟨indexArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source indexArena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize indexSignature
    (fun _ _ i => (([5, 4, 4, 4, 2, 2, 2, 2] : List ℝ)[(i : ℕ)]?).getD 0)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RawSpectrumOfMaximalFlatPurity

namespace MaximalFlatPurityOfRawSpectrum

abbrev converseArena : Arena where
  signature := signature
  Law model := ∀ (B : State) (hB : B.PosSemidef)
    (_hspec : ∀ i : Fin 25,
      (hB.smul (show (0 : ℝ) ≤ 25 by norm_num)).isHermitian.eigenvalues₀
        (Fin.cast (by decide : 25 = Fintype.card (Fin 5 × Fin 5)) i) =
      prescribedSpectrum i),
    model.readout () () B = (89 : ℝ) / 625

private theorem rejects_zero : ¬ converseArena.Law rejected := by
  intro law
  obtain ⟨B, hB, _, hflat, he⟩ := sharp_normalized_flat_five_by_five_purity.1
  have h := law B hB (raw_spectrum_of_maximal_flat_purity B hB hflat he)
  change (0 : ℝ) = 89 / 625 at h
  norm_num at h

def source : Registration converseArena (type_of% @maximal_flat_purity_of_raw_spectrum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@maximal_flat_purity_of_raw_spectrum, rejected, rejects_zero⟩
  sensitivity := UniverseSingleReadout.sensitivity converseArena.Law actual rejected rejects_zero
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@maximal_flat_purity_of_raw_spectrum) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity.maximal_flat_purity_of_raw_spectrum.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity.MaximalFlatPurityOfRawSpectrum.source
  realizationSource := none
  generated := false
  arena := .source ⟨converseArena⟩
  objectArena := .source ⟨converseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source converseArena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => (B ^ 2).trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MaximalFlatPurityOfRawSpectrum

end Reg.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
