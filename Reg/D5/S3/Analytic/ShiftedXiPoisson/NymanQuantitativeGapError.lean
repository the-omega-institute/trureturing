import D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The readout measures the defect mass as the gap coordinates vary. -/

set_option autoImplicit false

open LeanInformationAudit MeasureTheory Set

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev massSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun r => Fin (r + 1) → ℝ)
    (fun _ => ℝ)

private def mass : Realization massSignature :=
  realize massSignature (fun _ _ p => gapDefectMass p) (fun e => nomatch e)

private def negativeMass : Realization massSignature :=
  realize massSignature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem mass_zero (r : ℕ) :
    gapDefectMass (fun _ : Fin (r + 1) => (0 : ℝ)) = 0 := by
  have h := gap_defect_mass_properties r (fun _ => 0)
  exact le_antisymm (by simpa using h.2.2.1) (by simpa using h.2.1 0)

private theorem mass_one_le (r : ℕ) :
    1 ≤ gapDefectMass (fun _ : Fin (r + 1) => (1 : ℝ)) := by
  simpa using (gap_defect_mass_properties r (fun _ => 1)).2.1 0

private theorem mass_dependence : ObservationalDependence massSignature mass := by
  intro _
  refine ⟨0, (fun _ => 0), (fun _ => 1), fun h => ?_⟩
  change gapDefectMass (fun _ : Fin 1 => (0 : ℝ)) = gapDefectMass (fun _ => 1) at h
  have hp := mass_one_le 0
  rw [← h, mass_zero] at hp
  norm_num at hp

private def boundArena : Arena where
  signature := massSignature
  Law R := ∀ (r : ℕ),
    let M := R.readout () r
    ∀ (k : ℕ) (p : Fin (r + 1) → ℝ),
      2 * ((k + 3 + r).choose (r + 1) : ℝ) * M p - finiteGapError k r p ∈
        Icc 0 (2 * ((k + 3 + r + 1).choose (r + 2) : ℝ) * ∑ i, (p i)^2)

private theorem bound_negative_rejected : ¬ boundArena.Law negativeMass := by
  intro h
  have ha := finite_gap_error_quadratic_bound 0 0 (fun _ => 0)
  have hb := (h 0 0 (fun _ => 0)).1
  change 0 ≤ 2 * ((3 : ℕ).choose 1 : ℝ) * (-1) - finiteGapError 0 0 (fun _ => 0) at hb
  have hc := ha.2
  change 2 * ((3 : ℕ).choose 1 : ℝ) * gapDefectMass (fun _ : Fin 1 => (0 : ℝ)) -
    finiteGapError 0 0 (fun _ => 0) ≤ 2 * ((4 : ℕ).choose 2 : ℝ) *
      ∑ _ : Fin 1, (0 : ℝ)^2 at hc
  rw [mass_zero 0] at hc
  norm_num [Nat.choose] at hb hc
  linarith

private def propertiesArena : Arena where
  signature := massSignature
  Law R := ∀ r : ℕ,
    let M := R.readout () r
    ∀ p : Fin (r + 1) → ℝ,
      IntegrableOn (gapDefect p) (Ioi 0) ∧
      (∀ i, |p i| ≤ M p) ∧ M p ≤ ∑ i, |p i| ∧
      ∀ t : ℝ, M (fun i => t * p i) = |t| * M p

private theorem properties_negative_rejected : ¬ propertiesArena.Law negativeMass := by
  intro h
  have hb := (h 0 (fun _ => 0)).2.1 0
  change |(0 : ℝ)| ≤ -1 at hb
  norm_num at hb

def boundFamily : Registration boundArena (type_of% @finite_gap_error_quadratic_bound) where
  actual := mass
  bridge := Iff.rfl
  variation := ⟨@finite_gap_error_quadratic_bound, negativeMass, bound_negative_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity boundArena.Law
    mass negativeMass bound_negative_rejected
  dependence := mass_dependence

def propertiesFamily : Registration propertiesArena (type_of% @gap_defect_mass_properties) where
  actual := mass
  bridge := Iff.rfl
  variation := ⟨@gap_defect_mass_properties, negativeMass, properties_negative_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity propertiesArena.Law
    mass negativeMass properties_negative_rejected
  dependence := mass_dependence

private abbrev pairSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 2 → ℝ) (fun _ => ℝ)

private def pairMass : Realization pairSignature :=
  realize pairSignature (fun _ _ p => gapDefectMass p) (fun e => nomatch e)

private def negativePairMass : Realization pairSignature :=
  realize pairSignature (fun _ _ _ => -1) (fun e => nomatch e)

private def pairArena : Arena where
  signature := pairSignature
  Law R :=
    let M := R.readout () ()
    ∀ (p : Fin 2 → ℝ), 0 ≤ p 0 → 0 ≤ p 1 → 0 < p 0 + p 1 →
      M p = ((p 0)^2 + p 0*p 1 + (p 1)^2) / (p 0 + p 1)

private theorem pair_negative_rejected : ¬ pairArena.Law negativePairMass := by
  intro h
  have hb := h (fun _ => 1) zero_le_one zero_le_one (by norm_num)
  change (-1 : ℝ) = (1^2 + 1*1 + 1^2) / (1+1) at hb
  norm_num at hb

private theorem pair_dependence : ObservationalDependence pairSignature pairMass := by
  intro _
  refine ⟨(), (fun _ => 0), (fun _ => 1), fun h => ?_⟩
  change gapDefectMass (fun _ : Fin 2 => (0 : ℝ)) = gapDefectMass (fun _ => 1) at h
  have hp := mass_one_le 1
  rw [← h, mass_zero] at hp
  norm_num at hp

def pairFamily : Registration pairArena (type_of% @gap_defect_mass_two) where
  actual := pairMass
  bridge := Iff.rfl
  variation := ⟨@gap_defect_mass_two, negativePairMass, pair_negative_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity pairArena.Law
    pairMass negativePairMass pair_negative_rejected
  dependence := pair_dependence

def boundAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_gap_error_quadratic_bound) (Realization massSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError.boundAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena⟩
  objectArena := .source ⟨boundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature mass.readout mass.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def propertiesAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gap_defect_mass_properties) (Realization massSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError.propertiesAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError.propertiesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨propertiesArena⟩
  objectArena := .source ⟨propertiesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source propertiesArena ⟨propertiesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature mass.readout mass.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def pairAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gap_defect_mass_two) (Realization pairSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError.pairAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError.pairFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pairArena⟩
  objectArena := .source ⟨pairArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairArena ⟨pairFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSignature pairMass.readout pairMass.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
