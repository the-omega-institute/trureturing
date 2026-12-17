import D5.S3.Quantum.Analysis.NullConeGravity.ChargedShearTrace
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Source-equivalent charged positive-trace registration. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.ChargedShearTrace

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.ChargedShearTrace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Branch) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => chargedRadius d) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let observe := R.readout () ()
    ∀ d : Branch,
      0 < d.massSq → 0 < d.shear → 0 < d.coupling → d.charge ≠ 0 →
      0 ≤ d.radiation → 0 < d.reciprocalCoeff →
      let L := limitingSpeed d
      let y := volumeSpeed d
      let B := 3 * d.coupling * d.charge ^ 2 / 2 + d.radiation
      let R := observe d
      let δ := (1 - d.shear / L) / 3
      let j := Real.sqrt d.reciprocalCoeff * |d.charge|
      (0 < d.massSq * (L - d.shear) ∧ d.massSq * (L - d.shear) ≤ R) ∧
      R ^ 2 + 2 * d.massSq * d.shear * R = d.massSq ^ 2 * B ∧
      (∀ r : ℝ, 0 < r → r ^ 2 + 2 * d.massSq * d.shear * r = d.massSq ^ 2 * B → r = R) ∧
      R = d.massSq * B / (y + d.shear) ∧
      (0 < δ ∧ δ < 1 / 3 ∧ δ = d.coupling * d.charge ^ 2 / (2 * L * (L + d.shear))) ∧
      (0 < j ∧ ∀ r : ℝ, 0 < r →
        r + d.reciprocalCoeff * d.charge ^ 2 / r = 2 * j + (r - j) ^ 2 / r ∧
        2 * j ≤ r + d.reciprocalCoeff * d.charge ^ 2 / r ∧
        (r + d.reciprocalCoeff * d.charge ^ 2 / r = 2 * j ↔ r = j))

private abbrev sample : Branch := ⟨1 / 2, 1, 2, 1, 5, 3 / 4⟩

private abbrev varied : Branch := ⟨1 / 2, 1, 2, 1, 12, 3 / 4⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hh := (h sample (by norm_num [sample]) (by norm_num [sample])
    (by norm_num [sample]) (by norm_num [sample]) (by norm_num [sample])
    (by norm_num [sample])).1.2
  change sample.massSq * (limitingSpeed sample - sample.shear) ≤ (0 : ℝ) at hh
  have hp := (charged_shear_trace sample (by norm_num [sample]) (by norm_num [sample])
    (by norm_num [sample]) (by norm_num [sample]) (by norm_num [sample])
    (by norm_num [sample])).1.1
  exact (not_lt_of_ge hh) hp

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), sample, varied, ?_⟩
  change chargedRadius sample ≠ chargedRadius varied
  norm_num [sample, varied, chargedRadius, volumeSpeed]

def source : Registration arena (type_of% @charged_shear_trace) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨charged_shear_trace, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@charged_shear_trace) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.ChargedShearTrace.charged_shear_trace.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.ChargedShearTrace.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => chargedRadius d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.ChargedShearTrace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.NullConeGravity.ChargedShearTrace
