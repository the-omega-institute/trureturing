import D5.S3.Analytic.ShiftedXiPoisson.NymanExactGapMass
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Three mass readouts with an arity-indexed family and full state dependence. -/

set_option autoImplicit false

open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanExactGapMass

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanExactGapMass
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
  (gapDefectMass gap_defect_mass_properties)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev massSignature (offset : ℕ) : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun r => Fin (r + offset + 1) → ℝ)
    (fun _ => ℝ)

private def mass (offset : ℕ) : Realization (massSignature offset) :=
  realize (massSignature offset) (fun _ _ p => gapDefectMass p) (fun e => nomatch e)

private def negativeMass (offset : ℕ) : Realization (massSignature offset) :=
  realize (massSignature offset) (fun _ _ _ => -1) (fun e => nomatch e)

private theorem mass_dependence (offset : ℕ) : ObservationalDependence (massSignature offset) (mass offset) := by
  intro _
  refine ⟨0, (fun _ => 0), (fun _ => 1), fun h => ?_⟩
  change gapDefectMass (fun _ : Fin (0 + offset + 1) => (0 : ℝ)) =
    gapDefectMass (fun _ => 1) at h
  have hzero : gapDefectMass (fun _ : Fin (0 + offset + 1) => (0 : ℝ)) ≤ 0 := by
    simpa using (gap_defect_mass_properties (0 + offset) (fun _ => 0)).2.2.1
  have hone : 1 ≤ gapDefectMass (fun _ : Fin (0 + offset + 1) => (1 : ℝ)) := by
    simpa using (gap_defect_mass_properties (0 + offset) (fun _ => 1)).2.1 0
  linarith

private def barycentricArena : Arena where
  signature := massSignature 0
  Law R := ∀ r : ℕ,
    let M := R.readout () r
    ∀ (p : Fin (r + 1) → ℝ), Function.Injective (fun i => (p i) ^ 2) →
      M p =
        ∑ i, Lagrange.nodalWeight Finset.univ (fun j => (p j) ^ 2) i * ((p i) ^ 2) ^ r * |p i|

private theorem barycentric_negative_rejected : ¬ barycentricArena.Law (negativeMass 0) := by
  intro h
  let p : Fin 1 → ℝ := fun _ => 0
  have hinj : Function.Injective (fun i => (p i) ^ 2) := fun _ _ _ => Subsingleton.elim _ _
  have hb := h 0 p hinj
  change (-1 : ℝ) =
    ∑ i, Lagrange.nodalWeight Finset.univ (fun j => (p j) ^ 2) i * ((p i) ^ 2) ^ 0 * |p i| at hb
  simp [p] at hb

private def equalArena : Arena where
  signature := massSignature 0
  Law R := ∀ r : ℕ,
    let M := R.readout () r
    ∀ a : ℝ, M (fun _ : Fin (r + 1) => a) =
      |a| * ∑ i ∈ Finset.range (r + 1), (Nat.centralBinom i : ℝ) / 4 ^ i

private theorem equal_negative_rejected : ¬ equalArena.Law (negativeMass 0) := by
  intro h
  have hb := h 0 0
  change (-1 : ℝ) = |(0 : ℝ)| *
    ∑ i ∈ Finset.range (0 + 1), (Nat.centralBinom i : ℝ) / 4 ^ i at hb
  norm_num at hb

private def reductionArena : Arena where
  signature := massSignature 1
  Law R := ∀ r : ℕ,
    let M := R.readout () r
    ∀ (p : Fin r → ℝ) (a b : ℝ), a ^ 2 ≠ b ^ 2 →
      M (Fin.cons a (Fin.cons b p)) =
        (a ^ 2 * gapDefectMass (Fin.cons a p) - b ^ 2 * gapDefectMass (Fin.cons b p)) /
          (a ^ 2 - b ^ 2)

private theorem reduction_negative_rejected : ¬ reductionArena.Law (negativeMass 1) := by
  intro h
  let p : Fin 0 → ℝ := Fin.elim0
  have hb := h 0 p 1 0 (by norm_num)
  have hreal := mass_eq_reduce_pair 0 p 1 0 (by norm_num)
  have hone : 1 ≤ gapDefectMass (Fin.cons (1 : ℝ) (Fin.cons 0 p)) := by
    simpa using
      (gap_defect_mass_properties 1 (Fin.cons (1 : ℝ) (Fin.cons 0 p))).2.1 0
  change (-1 : ℝ) =
    ((1 : ℝ) ^ 2 * gapDefectMass (Fin.cons 1 p) - (0 : ℝ) ^ 2 * gapDefectMass (Fin.cons 0 p)) /
      ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2) at hb
  rw [← hreal] at hb
  linarith

def barycentricFamily : Registration barycentricArena (type_of% @mass_eq_barycentric_sum) where
  actual := mass 0
  bridge := Iff.rfl
  variation := ⟨@mass_eq_barycentric_sum, negativeMass 0, barycentric_negative_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity barycentricArena.Law
    (mass 0) (negativeMass 0) barycentric_negative_rejected
  dependence := mass_dependence 0

def barycentricAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mass_eq_barycentric_sum) (Realization (massSignature 0)) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanExactGapMass.barycentricAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanExactGapMass.barycentricFamily
  realizationSource := none
  generated := false
  arena := .source ⟨barycentricArena⟩
  objectArena := .source ⟨barycentricArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source barycentricArena ⟨barycentricFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (massSignature 0) (mass 0).readout (mass 0).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanExactGapMass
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

def equalFamily : Registration equalArena (type_of% @mass_eq_equal_gap_sum) where
  actual := mass 0
  bridge := Iff.rfl
  variation := ⟨@mass_eq_equal_gap_sum, negativeMass 0, equal_negative_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity equalArena.Law
    (mass 0) (negativeMass 0) equal_negative_rejected
  dependence := mass_dependence 0

def equalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mass_eq_equal_gap_sum) (Realization (massSignature 0)) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanExactGapMass.equalAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanExactGapMass.equalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨equalArena⟩
  objectArena := .source ⟨equalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source equalArena ⟨equalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (massSignature 0) (mass 0).readout (mass 0).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanExactGapMass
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

def reductionFamily : Registration reductionArena (type_of% @mass_eq_reduce_pair) where
  actual := mass 1
  bridge := Iff.rfl
  variation := ⟨@mass_eq_reduce_pair, negativeMass 1, reduction_negative_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity reductionArena.Law
    (mass 1) (negativeMass 1) reduction_negative_rejected
  dependence := mass_dependence 1

def reductionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mass_eq_reduce_pair) (Realization (massSignature 1)) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanExactGapMass.reductionAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanExactGapMass.reductionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨reductionArena⟩
  objectArena := .source ⟨reductionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source reductionArena ⟨reductionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (massSignature 1) (mass 1).readout (mass 1).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanExactGapMass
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanExactGapMass
