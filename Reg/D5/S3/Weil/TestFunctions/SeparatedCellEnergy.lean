import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Weil.TestFunctions.SeparatedCellEnergy

/-! The selected source readout is the extended squared mass of the actual complex function. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.TestFunctions.SeparatedCellEnergy

open LeanInformationAudit MeasureTheory Set
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.TestFunctions
open _root_.D5.S3.Weil.TestFunctions.SeparatedCellEnergy
open scoped NNReal ENNReal

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ → ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ≥0∞
  Anchor := Empty
  finiteAnchor := inferInstance

private def mass : Realization signature :=
  realize signature (fun _ _ f => ExteriorDirichletEnergy.mass f) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem mass_dependence : ObservationalDependence signature mass := by
  intro role
  refine ⟨(), (fun _ : ℝ => (0 : ℂ)), (fun _ : ℝ => (1 : ℂ)), ?_⟩
  change ExteriorDirichletEnergy.mass (fun _ : ℝ => (0 : ℂ)) ≠
    ExteriorDirichletEnergy.mass (fun _ : ℝ => (1 : ℂ))
  simp [ExteriorDirichletEnergy.mass]

private theorem sensitive (law : Realization signature → Prop)
    (hBad : ¬ law rejected) : Sensitivity ⟨signature, law⟩ mass := by
  constructor
  · intro i
    exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, hBad⟩
  · intro e
    exact nomatch e

abbrev energyArena : Arena where
  signature := signature
  Law R := ∀ (κ : ℝ≥0 → ℝ≥0∞) (_hκ : Antitone κ)
    (C : Finset ℝ) (h e : ℝ) (_hh : 0 < h) (_he : 0 ≤ e) (_heh : 2*e ≤ h)
    (_hsep : (C : Set ℝ).Pairwise (fun c d => h ≤ |c-d|))
    (f : ℝ → ℂ) (_hf : Measurable f)
    (_hsupp : ∀ x ∉ (⋃ c ∈ C, Icc (c-e) (c+e)), f x = 0),
    4 * ENNReal.ofReal (1-2*e/h) * (∫⁻ t in Ioi e, κ ‖t‖₊) *
      R.readout () () f ≤ ExteriorDirichletEnergy.energy κ f

private theorem energy_rejected : ¬ energyArena.Law rejected := by
  intro h
  have hZero := h (fun _ => 1) (fun _ _ _ => le_rfl) ∅ 1 0
    (by norm_num) (by norm_num) (by norm_num) (by simp)
    (fun _ : ℝ => (0 : ℂ)) measurable_const (fun _ _ => rfl)
  have hFalse : (∞ : ℝ≥0∞) ≤ 0 := by
    simpa [rejected, realize, ExteriorDirichletEnergy.energy,
      ExteriorDirichletEnergy.radial] using hZero
  simpa using hFalse

def energyFamily : Registration energyArena (type_of% @separated_cell_energy_lower) where
  actual := mass
  bridge := Iff.rfl
  variation := ⟨separated_cell_energy_lower, rejected, energy_rejected⟩
  sensitivity := sensitive energyArena.Law energy_rejected
  dependence := mass_dependence

def energyAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@separated_cell_energy_lower) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.TestFunctions.SeparatedCellEnergy.separated_cell_energy_lower.__information_unit
  realizationName := `Reg.D5.S3.Weil.TestFunctions.SeparatedCellEnergy.energyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨energyArena⟩
  objectArena := .source ⟨energyArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source energyArena ⟨energyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => ExteriorDirichletEnergy.mass f)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.TestFunctions.SeparatedCellEnergy
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "fn", "arg", "arg"]
        stateBinder := 9
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.TestFunctions.SeparatedCellEnergy
