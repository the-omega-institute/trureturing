import D5.S3.Quantum.Analysis.NullConeGravity.OscillatorFloorTail
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Source-equivalent oscillator floor-deficit registration. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.OscillatorFloorTail

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.OscillatorFloorTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory
open scoped BigOperators

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Band) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ d => floorDeficit d) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let observe := R.readout () ()
    ∀ d : Band, ∀ lower : ℝ, 0 < lower →
      (∀ i, lower ≤ d.diagonal i) → (∀ i, |d.pairing i| ≤ d.diagonal i) →
      let S := observe d
      S = ∑ i, d.pairing i ^ 2 /
        (d.diagonal i + Real.sqrt (d.diagonal i ^ 2 - d.pairing i ^ 2)) ∧
      0 ≤ S ∧ S ≤ (∑ i, d.pairing i ^ 2) / lower ∧
      ∀ μ : Measure ℝ, ∀ [IsProbabilityMeasure μ],
        Integrable (fun x : ℝ => x) μ → (∫ x, x ∂μ) = 0 →
        (∀ᵐ x ∂μ, -S ≤ x) →
        (∫ x, |x| ∂μ) ≤ 2 * S ∧
          ∀ ε : ℝ, 0 < ε → (ε + S) * μ.real {x | ε ≤ x} ≤ S

private abbrev uncoupled : Band := ⟨1, fun _ => 5, fun _ => 0⟩

private abbrev coupled : Band := ⟨1, fun _ => 5, fun _ => 3⟩

private theorem sqrt25 : Real.sqrt 25 = 5 := by
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrt16 : Real.sqrt 16 = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have heq := (h coupled 5 (by norm_num) (by intro i; rfl)
    (by intro i; norm_num [coupled])).1
  change (0 : ℝ) = ∑ _ : Fin 1, (3 : ℝ) ^ 2 /
    (5 + Real.sqrt ((5 : ℝ) ^ 2 - 3 ^ 2)) at heq
  norm_num [Fin.sum_univ_one, sqrt16] at heq

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), uncoupled, coupled, ?_⟩
  change floorDeficit uncoupled ≠ floorDeficit coupled
  norm_num [floorDeficit, uncoupled, coupled, Fin.sum_univ_one, sqrt25, sqrt16]

noncomputable def source : Registration arena (type_of% @oscillator_floor_tail) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨oscillator_floor_tail, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oscillator_floor_tail) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.OscillatorFloorTail.oscillator_floor_tail.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.OscillatorFloorTail.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => floorDeficit d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.OscillatorFloorTail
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

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.OscillatorFloorTail
