import D5.S3.Quantum.Measurement.Interferometry.StressLabelledRamsey
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! The labelled Ramsey variation depends on the shared parity mass. -/

open scoped BigOperators
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.StressLabelledRamsey
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Measurement.Interferometry.StressLabelledRamsey

noncomputable section

private abbrev Parameter := Σ J : Type, Fintype J

private abbrev Masses (p : Parameter) := (p.1 → ℝ) × (p.1 → ℝ)

private def shared (p : Parameter) (masses : Masses p) : ℝ :=
  letI := p.2
  ∑ j, min (masses.1 j) (masses.2 j)

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameter Masses (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p masses => shared p masses) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def law (M : Realization signature) : Prop :=
  ∀ {J : Type} [inst : Fintype J] (masses : (J → ℝ) × (J → ℝ)),
    let shared := M.readout () ⟨J, inst⟩ masses
    (∀ j, 0 ≤ masses.1 j) → (∀ j, 0 ≤ masses.2 j) →
    (∑ j, (masses.1 j + masses.2 j)) = 1 →
    ∀ z z' : ℝ,
      let w := fun j => masses.1 j + masses.2 j
      let q := fun j => masses.1 j - masses.2 j
      let unlabelled := binVariation 1 (∑ j, q j) z z'
      let labelled := ∑ j, binVariation (w j) (q j) z z'
      let corrected := ∑ j, binVariation (w j) (w j) z z'
      (∀ j, plus (w j) (q j) z + minus (w j) (q j) z = w j) ∧
      unlabelled = |z - z'| / 2 * |∑ j, q j| ∧
      unlabelled ≤ labelled ∧
      labelled = |z - z'| / 2 * (1 - 2 * shared) ∧
      corrected = |z - z'| / 2 ∧
      labelled ≤ corrected ∧
      (labelled = corrected ↔ z = z' ∨ ∀ j, masses.1 j = 0 ∨ masses.2 j = 0)

private abbrev arena : Arena := ⟨signature, law⟩

private def mixed : (Unit → ℝ) × (Unit → ℝ) := (fun _ => 1 / 2, fun _ => 1 / 2)

private theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  have witness := (bad mixed (by intro j; norm_num [mixed])
    (by intro j; norm_num [mixed]) (by norm_num [mixed]) 1 0).2.2.2.1
  change (∑ j : Unit, binVariation (mixed.1 j + mixed.2 j)
    (mixed.1 j - mixed.2 j) 1 0) = |(1 : ℝ) - 0| / 2 * (1 - 2 * 0) at witness
  norm_num [mixed, binVariation, plus, minus] at witness

def source : Registration arena (type_of% @stress_labelled_ramsey) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stress_labelled_ramsey, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨⟨Unit, inferInstance⟩, mixed, (fun _ => 1, fun _ => 0), ?_⟩
    change shared ⟨Unit, inferInstance⟩ mixed ≠ shared ⟨Unit, inferInstance⟩ (fun _ => 1, fun _ => 0)
    norm_num [shared, mixed, min_def]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stress_labelled_ramsey) (Realization signature) Unit Unit where
  unitName := `StressLabelledRamsey.stress_labelled_ramsey.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Interferometry.StressLabelledRamsey.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p masses => shared p masses) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Interferometry.StressLabelledRamsey
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Measurement.Interferometry.StressLabelledRamsey
