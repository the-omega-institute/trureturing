import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Instruments.JointEffectCalibration
import Reg.Support.DependentFamily
import Mathlib.Tactic.FinCases

/-! The miss and false-click weights of a single detector effect. -/

open scoped MatrixOrder ComplexOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Measurement.Instruments.JointEffectCalibration

open _root_.D5.S3.Quantum.Measurement.Instruments.JointEffectCalibration
  (sq_sub_le_of_joint_calibration)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

universe u

private abbrev Params :=
  Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι, Matrix ι ι ℂ

private abbrev signature : Signature where
  Params := Params.{u}
  State p := Matrix p.1 p.1 ℂ
  Role := Bool
  finiteRole := ⟨⟨([false, true] : Multiset Bool), by decide⟩, by decide⟩
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

-- False selects the plus-sector miss and true selects the minus-sector false click.
private def actual : Realization signature.{u} :=
  realize signature (fun role p X =>
    letI : Fintype p.1 := p.2.1
    letI : DecidableEq p.1 := p.2.2.1
    bif role then (p.2.2.2 * X).trace.re else ((1 - p.2.2.2) * X).trace.re)
    (fun e => nomatch e)

private def erased (selected : Bool) : Realization signature.{u} :=
  realize signature (fun role p X =>
    if role = selected then 0 else actual.readout role p X) actual.anchor

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {ι : Type u} [n : Fintype ι] [eq : DecidableEq ι]
    {E P Xplus Xminus : Matrix ι ι ℂ} {lamPlus lamMinus : ℝ}
    (_hE : 0 ≤ E) (_hE₁ : E ≤ 1) (_hP : IsStarProjection P)
    (_hLamPlus : 0 < lamPlus) (_hLamMinus : 0 < lamMinus)
    (_hFloorPlus : lamPlus • P ≤ Xplus) (_hFloorMinus : lamMinus • (1 - P) ≤ Xminus),
    let ePlus := r.readout false ⟨ι, n, eq, E⟩ Xplus
    let eMinus := r.readout true ⟨ι, n, eq, E⟩ Xminus
    ((E - P) * (E - P) ≤ min 1 (max (ePlus / lamPlus) (eMinus / lamMinus)) •
        (1 : Matrix ι ι ℂ)) ∧
      (ePlus = 0 → eMinus = 0 → E = P)

private abbrev Index := ULift.{u} Unit
private abbrev M := Matrix Index.{u} Index.{u} ℂ

private theorem erasedFails (role : Bool) : ¬ arena.{u}.Law (erased role) := by
  intro law
  cases role
  · have h := law (E := (0 : M.{u})) (P := 1) (Xplus := 1) (Xminus := 0)
      (lamPlus := 1) (lamMinus := 1)
      le_rfl zero_le_one (IsStarProjection.one M) zero_lt_one zero_lt_one
      (by simp) (by simp)
    have impossible : (0 : M.{u}) = 1 := h.2 (by rfl) (by simp [erased, actual, realize])
    exact zero_ne_one impossible
  · have h := law (E := (1 : M.{u})) (P := 0) (Xplus := 0) (Xminus := 1)
      (lamPlus := 1) (lamMinus := 1)
      zero_le_one le_rfl (IsStarProjection.zero M) zero_lt_one zero_lt_one
      (by simp) (by simp)
    have impossible : (1 : M.{u}) = 0 := h.2 (by simp [erased, actual, realize]) (by rfl)
    exact one_ne_zero impossible

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  · refine ⟨⟨Index.{u}, inferInstance, inferInstance, 0⟩, 0, 1, ?_⟩
    simp [actual, realize]
  · refine ⟨⟨Index.{u}, inferInstance, inferInstance, 1⟩, 0, 1, ?_⟩
    simp [actual, realize]

private def family : Registration arena.{u} (type_of% @sq_sub_le_of_joint_calibration.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sq_sub_le_of_joint_calibration.{u}, erased false, erasedFails false⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨erased role, ?_, rfl, erasedFails role⟩
      intro other h
      funext p X
      simp [erased, realize, h]
    · intro e
      exact nomatch e
  dependence := dependence

private def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sq_sub_le_of_joint_calibration.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Measurement.Instruments.JointEffectCalibration.sq_sub_le_of_joint_calibration.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun role p X =>
    letI : Fintype p.1 := p.2.1
    letI : DecidableEq p.1 := p.2.2.1
    bif role then (p.2.2.2 * X).trace.re else ((1 - p.2.2.2) * X).trace.re)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  -- The two let values share the index type and effect. The dictionaries are captured.
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.JointEffectCalibration
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

section Rotation

open Matrix

private abbrev RotationMatrix := Matrix (Fin 2) (Fin 2) ℂ

private def target : RotationMatrix := !![1, 0; 0, 0]
private def rotation : RotationMatrix := !![3/5, -(4/5); 4/5, 3/5]
private def rotated : RotationMatrix := !![9/25, 12/25; 12/25, 16/25]
private def plusInput : RotationMatrix := (1/4 : ℝ) • target
private def minusInput : RotationMatrix := (1/12 : ℝ) • (1 - target)

private def rotationParams (effect : RotationMatrix) : Params.{0} :=
  ⟨Fin 2, inferInstance, inferInstance, effect⟩

private theorem exactRotation :
    rotation.conjTranspose * rotation = 1 ∧
      rotation * target * rotation.conjTranspose = rotated := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rotation, target, rotated, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, map_ofNat]

private theorem targetProjection : IsStarProjection target := by
  constructor
  · change target * target = target
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [target, Matrix.mul_apply, Fin.sum_univ_two]
  · change target.conjTranspose = target
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [target, Matrix.conjTranspose_apply]

private theorem rotatedProjection : IsStarProjection rotated := by
  constructor
  · change rotated * rotated = rotated
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotated, Matrix.mul_apply, Fin.sum_univ_two]
  · change rotated.conjTranspose = rotated
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotated, Matrix.conjTranspose_apply]

private theorem rotatedReadouts :
    actual.readout false (rotationParams rotated) plusInput = 4/25 ∧
      actual.readout true (rotationParams rotated) minusInput = 4/75 := by
  constructor
  · change ((1 - rotated) * plusInput).trace.re = _
    norm_num [rotated, plusInput, target, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, RCLike.real_smul_eq_coe_mul, Complex.div_re]
  · change (rotated * minusInput).trace.re = _
    norm_num [rotated, minusInput, target, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul, dotProduct, Matrix.one_apply, RCLike.real_smul_eq_coe_mul, Complex.div_re]

private theorem rotatedCap :
    min 1 (max (actual.readout false (rotationParams rotated) plusInput / (1/4))
      (actual.readout true (rotationParams rotated) minusInput / (1/12))) = 16/25 := by
  rw [rotatedReadouts.1, rotatedReadouts.2]
  norm_num

private theorem rotatedSharp :
    (rotated - target) * (rotated - target) = (16/25 : ℝ) • (1 : RotationMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotated, target, Matrix.mul_apply, Fin.sum_univ_two, RCLike.real_smul_eq_coe_mul]

private theorem rotatedLaw :
    (rotated - target) * (rotated - target) ≤ (16/25 : ℝ) • (1 : RotationMatrix) := by
  have law : arena.{0}.Law actual := family.bridge.mp (@sq_sub_le_of_joint_calibration.{0})
  have bound := (law (E := rotated) (P := target) (Xplus := plusInput) (Xminus := minusInput)
    (lamPlus := 1/4) (lamMinus := 1/12) rotatedProjection.nonneg
    (sub_nonneg.mp rotatedProjection.one_sub.nonneg) targetProjection
    (by norm_num) (by norm_num) le_rfl le_rfl).1
  change _ ≤ min 1 (max (actual.readout false (rotationParams rotated) plusInput / (1/4))
    (actual.readout true (rotationParams rotated) minusInput / (1/12))) • (1 : RotationMatrix)
    at bound
  rwa [rotatedCap] at bound

#print axioms exactRotation
#print axioms rotatedReadouts
#print axioms rotatedCap
#print axioms rotatedSharp
#print axioms rotatedLaw

end Rotation

end
end Reg.D5.S3.Quantum.Measurement.Instruments.JointEffectCalibration
