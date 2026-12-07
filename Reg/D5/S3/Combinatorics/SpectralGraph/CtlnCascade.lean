import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.SpectralGraph.CtlnCascade
import Reg.Support.SingleDependentReadout

/-! Source registrations for the CTLN cascade's characteristic polynomial and forced coordinate. -/

namespace Reg.D5.S3.Combinatorics.SpectralGraph.CtlnCascade

open _root_.D5.S3.Combinatorics.SpectralGraph.CtlnCascade
open _root_.D5.S3.ConceptDynamics.InformationEscape
open Finset LeanInformationAudit Polynomial
open scoped BigOperators Matrix Polynomial

set_option autoImplicit false

noncomputable section

abbrev charpolySignature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun k => Matrix (CoreIndex k) (CoreIndex k) ℂ) (fun _ => ℂ[X])

abbrev charpolyArena : DependentFamily.Arena where
  signature := charpolySignature
  Law F := ∀ (k : ℕ) (_hk : 3 ≤ k), F.readout () k (cascadeT k) = X ^ k * cascadeP k

private def charpolyActual : DependentFamily.Realization charpolySignature :=
  DependentFamily.realize charpolySignature (fun _ _ B => B.charpoly) (fun a => nomatch a)

private def charpolyShifted : DependentFamily.Realization charpolySignature :=
  DependentFamily.realize charpolySignature (fun _ _ B => B.charpoly + 1) (fun a => nomatch a)

set_option maxRecDepth 4096 in
private theorem charpolyShifted_fails_at (k : ℕ) (hk : 3 ≤ k)
    (law : charpolyArena.Law charpolyShifted) : False := by
  have h := law k hk
  dsimp only [charpolyShifted, DependentFamily.realize] at h
  have hshift := h.trans (cascade_charpoly k hk).symm
  exact one_ne_zero (add_left_cancel (hshift.trans (add_zero _).symm))

private theorem charpolyShifted_fails : ¬ charpolyArena.Law charpolyShifted := by
  intro law
  exact charpolyShifted_fails_at 3 (by decide) law

private theorem zero_charpoly_ne_one_charpoly :
    (0 : Matrix (CoreIndex 3) (CoreIndex 3) ℂ).charpoly ≠
      (1 : Matrix (CoreIndex 3) (CoreIndex 3) ℂ).charpoly := by
  have hcard : Fintype.card (CoreIndex 3) = 9 := by
    norm_num [CoreIndex, Nonhub]
  intro h
  have heval := congrArg (Polynomial.eval (1 : ℂ)) h
  rw [Matrix.charpoly_zero, Matrix.charpoly_one, hcard] at heval
  norm_num [eval_pow, eval_sub, eval_X, eval_one] at heval

def charpolyFamily : DependentFamily.Registration charpolyArena (type_of% (@cascade_charpoly)) where
  actual := charpolyActual
  bridge := Iff.rfl
  variation := ⟨cascade_charpoly, charpolyShifted, charpolyShifted_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ charpolyShifted_fails
  dependence := by
    intro role
    cases role
    refine ⟨3, 0, 1, ?_⟩
    set_option maxRecDepth 4096 in
      simpa only [charpolyActual, DependentFamily.realize] using zero_charpoly_ne_one_charpoly

def charpolyRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@cascade_charpoly) (DependentFamily.Realization charpolySignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CtlnCascade.cascade_charpoly.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CtlnCascade.charpolyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨charpolyArena⟩
  objectArena := .source ⟨charpolyArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source charpolyArena ⟨charpolyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize charpolySignature
    (fun _ _ B => B.charpoly) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CtlnCascade
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev coordinateSignature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun k => CoreIndex k → ℂ) (fun _ => ℂ)

abbrev coordinateArena : DependentFamily.Arena where
  signature := coordinateSignature
  Law F := ∀ (k : ℕ) (_hk : 3 ≤ k) (t : ℂ) (_ht : t ≠ 0) (x : CoreIndex k → ℂ)
    (_hx : (cascadeShift k t).mulVec x = fun _ => 1),
    ((cascadeP k).eval t / t ^ (2 * k - 2)) * F.readout () k x =
      t + (1 + t⁻¹) *
        (∑ ℓ ∈ Icc 1 (k - 1), ∏ j ∈ Ioc ℓ (k - 1), (U k j : ℂ) / t ^ 2)

private def coordinateActual : DependentFamily.Realization coordinateSignature :=
  DependentFamily.realize coordinateSignature (fun _ k x => x (nodeOne k)) (fun a => nomatch a)

private def coordinateShifted : DependentFamily.Realization coordinateSignature :=
  DependentFamily.realize coordinateSignature (fun _ k x => x (nodeOne k) + 1)
    (fun a => nomatch a)

private theorem cascadeP_three_eval_one_ne_zero : (cascadeP 3).eval 1 ≠ 0 := by
  have hInterval : Icc (1 : ℕ) 2 = {1, 2} := by
    ext j
    simp only [mem_Icc, mem_insert, mem_singleton]
    omega
  have hE : cascadeE 3 =
      X ^ 6 + (C (3 / 2 * (U 3 2 : ℂ)) * X ^ 4 +
        C (3 * ((U 3 1 : ℂ) * (U 3 2 : ℂ))) * X ^ 2) +
      C (3 * (M 3 : ℂ) * ((U 3 1 : ℂ) * (U 3 2 : ℂ))) := by
    norm_num [cascadeE, A, hInterval, sum_insert, prod_insert]
  have hM : M 3 = 1024 := by decide
  have hU₁ : U 3 1 = 2097152 := by decide
  have hU₂ : U 3 2 = 2147483648 := by decide
  unfold cascadeP
  rw [hE]
  simp only [derivative_add, derivative_X_pow, derivative_C_mul_X_pow, derivative_C,
    add_zero, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  norm_num [hM, hU₁, hU₂]

private theorem coordinateShifted_fails : ¬ coordinateArena.Law coordinateShifted := by
  intro law
  have hdet : (cascadeShift 3 1).det ≠ 0 := by
    rw [cascadeShift, ← Matrix.eval_charpoly, cascade_charpoly 3 (by decide)]
    simpa only [eval_mul, eval_pow, eval_X, one_pow, one_mul] using
      cascadeP_three_eval_one_ne_zero
  have hunit : IsUnit (cascadeShift 3 1) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨x, hx⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hunit) (fun _ => 1)
  have hactual := cascade_resolvent_coordinate 3 (by decide) 1 one_ne_zero x hx
  have hshifted := law 3 (by decide) 1 one_ne_zero x hx
  change ((cascadeP 3).eval 1 / (1 : ℂ) ^ (2 * 3 - 2 : ℕ)) * (x (nodeOne 3) + 1) = _
    at hshifted
  simp only [one_pow, div_one] at hactual hshifted
  apply cascadeP_three_eval_one_ne_zero
  linear_combination hshifted - hactual

def coordinateFamily :
    DependentFamily.Registration coordinateArena (type_of% (@cascade_resolvent_coordinate)) where
  actual := coordinateActual
  bridge := Iff.rfl
  variation := ⟨cascade_resolvent_coordinate, coordinateShifted, coordinateShifted_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ coordinateShifted_fails
  dependence := by
    intro role
    cases role
    refine ⟨3, (fun _ => 0), (fun _ => 1), ?_⟩
    change (0 : ℂ) ≠ 1
    exact zero_ne_one

def coordinateRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@cascade_resolvent_coordinate) (DependentFamily.Realization coordinateSignature)
      Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.SpectralGraph.CtlnCascade.cascade_resolvent_coordinate
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CtlnCascade.coordinateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coordinateArena⟩
  objectArena := .source ⟨coordinateArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source coordinateArena ⟨coordinateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize coordinateSignature
    (fun _ k x => x (nodeOne k)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CtlnCascade
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.SpectralGraph.CtlnCascade
