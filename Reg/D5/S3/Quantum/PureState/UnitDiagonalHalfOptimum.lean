import D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The observed quantity is the matrix whose off-diagonal entries are averaged. -/

namespace Reg.D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum

open _root_.D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.Matrix Finset
open scoped BigOperators ComplexOrder

noncomputable section

universe u

private abbrev matrixSignature := signature (Type u) (fun ι => Matrix ι ι ℂ)
  (fun ι => Matrix ι ι ℂ)

private def actual : Realization matrixSignature.{u} :=
  realize matrixSignature (fun _ _ C => C) (fun e => nomatch e)

/-- Every matrix is read as the matrix with all entries equal to two. -/
private def rejected : Realization matrixSignature.{u} :=
  realize matrixSignature (fun _ _ _ => Matrix.of fun _ _ => 2) (fun e => nomatch e)

private abbrev Two := ULift.{u} (Fin 2)

private theorem dependence : ObservationalDependence matrixSignature.{u} actual := by
  intro _
  exact ⟨Two, (0 : Matrix Two Two ℂ), (1 : Matrix Two Two ℂ), zero_ne_one⟩

private theorem edge_nonempty : ((univ : Finset Two.{u}).offDiag).Nonempty :=
  ⟨(⟨0⟩, ⟨1⟩), by simp⟩

private theorem rejected_mean :
    offDiagonalMean (Matrix.of fun _ _ => 2 : Matrix Two.{u} Two.{u} ℂ) = 2 := by
  simp [offDiagonalMean, expect_const edge_nonempty]

private theorem identity_diag (i : Two.{u}) : (1 : Matrix Two.{u} Two.{u} ℂ) i i = 1 := by simp

private theorem identity_admissible :
    ((1 : Matrix Two.{u} Two.{u} ℂ) - diagonal fun _ => ((1 : ℝ) : ℂ)).PosSemidef := by
  have h : (1 : Matrix Two.{u} Two.{u} ℂ) - diagonal (fun _ => ((1 : ℝ) : ℂ)) = 0 := by simp
  rw [h]
  exact PosSemidef.zero

private theorem one_mean : 𝔼 _i : Two.{u}, (1 : ℝ) = 1 := by simp

private abbrev rangeArena : Arena where
  signature := matrixSignature.{u}
  Law R := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {C : Matrix ι ι ℂ} {p : ι → ℝ}
    (_ : ∀ i, C i i = 1) (_ : (C - diagonal fun i => (p i : ℂ)).PosSemidef),
    𝔼 x ∈ (univ : Finset ι).offDiag, C x.1 x.2 = (offDiagonalMean C : ℂ) ∧
    -(1 - 𝔼 i, p i) / (Fintype.card ι - 1) ≤ offDiagonalMean C ∧
    offDiagonalMean (R.readout () ι C) ≤ 1 - 𝔼 i, p i

private theorem range_rejected : ¬ rangeArena.{u}.Law rejected := by
  intro h
  have h2 := (h identity_diag.{u} (p := fun _ => 1) identity_admissible).2.2
  change offDiagonalMean (Matrix.of fun _ _ => 2 : Matrix Two.{u} Two.{u} ℂ) ≤ _ at h2
  rw [rejected_mean, one_mean] at h2
  norm_num at h2

def rangeFamily : Registration rangeArena.{u} (type_of% @offDiagonalMean_range.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@offDiagonalMean_range.{u}, rejected, range_rejected⟩
  sensitivity := sensitivity rangeArena.Law actual rejected range_rejected
  dependence := dependence

def rangeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@offDiagonalMean_range.{u}) (Realization matrixSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum.offDiagonalMean_range.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum.rangeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rangeArena⟩
  objectArena := .source ⟨rangeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rangeArena ⟨rangeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matrixSignature (fun _ _ C => C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev rigidityArena : Arena where
  signature := matrixSignature.{u}
  Law R := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {C : Matrix ι ι ℂ} {p : ι → ℝ}
    (_ : ∀ i, C i i = 1) (_ : (C - diagonal fun i => (p i : ℂ)).PosSemidef),
    offDiagonalMean (R.readout () ι C) = 1 - 𝔼 i, p i ↔
      C = ((𝔼 i, p i : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
          + ((1 - 𝔼 i, p i : ℝ) : ℂ) • Matrix.of (fun _ _ => 1) ∧
        ∀ i, p i = 𝔼 j, p j

private theorem rigidity_rejected : ¬ rigidityArena.{u}.Law rejected := by
  intro h
  have h2 := (h identity_diag.{u} (p := fun _ => 1) identity_admissible).mpr
    ⟨by rw [one_mean]; simp, fun _ => one_mean.symm⟩
  change offDiagonalMean (Matrix.of fun _ _ => 2 : Matrix Two.{u} Two.{u} ℂ) = _ at h2
  rw [rejected_mean, one_mean] at h2
  norm_num at h2

def rigidityFamily : Registration rigidityArena.{u} (type_of% @offDiagonalMean_eq_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@offDiagonalMean_eq_iff.{u}, rejected, rigidity_rejected⟩
  sensitivity := sensitivity rigidityArena.Law actual rejected rigidity_rejected
  dependence := dependence

def rigidityRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@offDiagonalMean_eq_iff.{u}) (Realization matrixSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum.offDiagonalMean_eq_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum.rigidityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rigidityArena⟩
  objectArena := .source ⟨rigidityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rigidityArena ⟨rigidityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matrixSignature (fun _ _ C => C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev optimumArena : Arena where
  signature := matrixSignature.{u}
  Law R := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nontrivial ι],
    (∀ (C : Matrix ι ι ℂ) (p : ι → ℝ), (∀ i, C i i = 1) →
      (C - diagonal fun i => (p i : ℂ)).PosSemidef →
        min (𝔼 i, p i) (offDiagonalMean (R.readout () ι C)) ≤ 1 / 2 ∧
        (min (𝔼 i, p i) (offDiagonalMean C) = 1 / 2 ↔
          C = (1 / 2 : ℂ) • (1 + Matrix.of (fun _ _ => 1)) ∧ ∀ i, p i = 1 / 2)) ∧
    ((1 / 2 : ℂ) • (1 + Matrix.of (fun _ _ => 1)) : Matrix ι ι ℂ).PosSemidef ∧
    (∀ i, ((1 / 2 : ℂ) • (1 + Matrix.of (fun _ _ => 1)) : Matrix ι ι ℂ) i i = 1) ∧
    (((1 / 2 : ℂ) • (1 + Matrix.of (fun _ _ => 1)) : Matrix ι ι ℂ)
      - diagonal fun _ => ((1 / 2 : ℝ) : ℂ)).PosSemidef

private theorem optimum_rejected : ¬ optimumArena.{u}.Law rejected := by
  intro h
  have h2 := ((h (ι := Two.{u})).1 1 (fun _ => 1) identity_diag identity_admissible).1
  change min _ (offDiagonalMean (Matrix.of fun _ _ => 2 : Matrix Two.{u} Two.{u} ℂ)) ≤ _ at h2
  rw [rejected_mean, one_mean] at h2
  norm_num at h2

def optimumFamily : Registration optimumArena.{u} (type_of% @half_optimum.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@half_optimum.{u}, rejected, optimum_rejected⟩
  sensitivity := sensitivity optimumArena.Law actual rejected optimum_rejected
  dependence := dependence

def optimumRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@half_optimum.{u}) (Realization matrixSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum.half_optimum.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum.optimumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨optimumArena⟩
  objectArena := .source ⟨optimumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source optimumArena ⟨optimumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matrixSignature (fun _ _ C => C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev stabilityArena : Arena where
  signature := matrixSignature.{u}
  Law R := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {C : Matrix ι ι ℂ} {p : ι → ℝ}
    (_ : ∀ i, C i i = 1) (_ : (C - diagonal fun i => (p i : ℂ)).PosSemidef) {s ε : ℝ}
    (_ : s ≤ 1) (_ : s - ε ≤ 𝔼 i, p i)
    (_ : 1 - s - ε ≤ offDiagonalMean (R.readout () ι C)),
    𝔼 x ∈ univ.offDiag, ‖C x.1 x.2 - ((1 - s : ℝ) : ℂ)‖ ^ 2
        + (∑ i, (p i - 𝔼 j, p j) ^ 2) / (Fintype.card ι * (Fintype.card ι - 1))
      ≤ 4 * (1 - s) * ε + ε ^ 2

private theorem stability_rejected : ¬ stabilityArena.{u}.Law rejected := by
  intro h
  have h2 := h identity_diag.{u} (p := fun _ => 1) identity_admissible (s := 0) (ε := 0)
    zero_le_one (by rw [one_mean]; norm_num) (by
      change _ ≤ offDiagonalMean (Matrix.of fun _ _ => 2 : Matrix Two.{u} Two.{u} ℂ)
      rw [rejected_mean]
      norm_num)
  have h3 : 𝔼 x ∈ (univ : Finset Two.{u}).offDiag,
      ‖(1 : Matrix Two.{u} Two.{u} ℂ) x.1 x.2 - ((1 - 0 : ℝ) : ℂ)‖ ^ 2 = 1 := by
    refine (expect_congr rfl fun x hx => ?_).trans (expect_const edge_nonempty.{u} (1 : ℝ))
    simp [one_apply_ne (mem_offDiag.mp hx).2.2]
  rw [h3, one_mean] at h2
  norm_num at h2

def stabilityFamily :
    Registration stabilityArena.{u} (type_of% @deviation_le_of_near_edge.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@deviation_le_of_near_edge.{u}, rejected, stability_rejected⟩
  sensitivity := sensitivity stabilityArena.Law actual rejected stability_rejected
  dependence := dependence

def stabilityRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@deviation_le_of_near_edge.{u}) (Realization matrixSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum.deviation_le_of_near_edge.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum.stabilityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨stabilityArena⟩
  objectArena := .source ⟨stabilityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source stabilityArena ⟨stabilityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matrixSignature (fun _ _ C => C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "domain", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.PureState.UnitDiagonalHalfOptimum
