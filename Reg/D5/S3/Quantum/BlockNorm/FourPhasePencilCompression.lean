import D5.S3.Quantum.BlockNorm.FourPhasePencilCompression
import D5.S3.ConceptDynamics.InformationEscape.DependentFamily
import Mathlib.Tactic.NormNum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Source readouts for four-phase pencil compression -/

open Complex D5.S3.ConceptDynamics.InformationEscape.DependentFamily

open D5.S3.Quantum.BlockNorm.FourPhasePencilCompression

namespace Reg.D5.S3.Quantum.BlockNorm.FourPhasePencilCompression

noncomputable section
universe u v
set_option linter.checkUnivs false

private abbrev Maps (E : Type u) (F : Type v)
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] := E →ₗ[ℂ] F

private abbrev Params :=
  (E : Type u) × (F : Type v) ×
  (nE : NormedAddCommGroup E) × (nF : NormedAddCommGroup F) ×
  (iE : @InnerProductSpace ℂ E _ nE.toSeminormedAddCommGroup) ×
  (iF : @InnerProductSpace ℂ F _ nF.toSeminormedAddCommGroup) ×
  (_A : @Maps E F nE nF iE iF) × (_B : @Maps E F nE nF iE iF) × E

private abbrev Sig :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params.{u, v} (fun p => p.1) (fun _ => ℝ)

private def energy (p : Params.{u, v}) (y : p.1) : ℝ :=
  letI : NormedAddCommGroup p.1 := p.2.2.1
  letI : NormedAddCommGroup p.2.1 := p.2.2.2.1
  letI : InnerProductSpace ℂ p.1 := p.2.2.2.2.1
  letI : InnerProductSpace ℂ p.2.1 := p.2.2.2.2.2.1
  let A := p.2.2.2.2.2.2.1
  let B := p.2.2.2.2.2.2.2.1
  let x := p.2.2.2.2.2.2.2.2
  ‖A x‖ ^ 2 + ‖A y + B x‖ ^ 2 + ‖B y‖ ^ 2

private def actual : Realization Sig.{u, v} :=
  realize Sig (fun _ => energy) (fun e => nomatch e)

private def bad : Realization Sig.{u, v} :=
  realize Sig (fun _ _ _ => 1) (fun e => nomatch e)

private def law (R : Realization Sig.{u, v}) : Prop :=
  ∀ {E : Type u} {F : Type v} [nE : NormedAddCommGroup E] [nF : NormedAddCommGroup F]
    [iE : InnerProductSpace ℂ E] [iF : InnerProductSpace ℂ F]
    (A B : E →ₗ[ℂ] F)
    (_h : ∀ z : ℂ, z = 1 ∨ z = -1 ∨ z = I ∨ z = -I →
      ∀ t, ‖A t + z • B t‖ ≤ ‖t‖)
    (x y : E),
    R.readout () ⟨E, F, nE, nF, iE, iF, A, B, x⟩ y ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2

private abbrev arena : Arena where
  signature := Sig.{u, v}
  Law := law

private abbrev Line := EuclideanSpace ℂ (ULift.{u} Unit)

private def oneVector : Line.{u} := WithLp.toLp 2 (fun _ => 1)

private theorem norm_oneVector : ‖oneVector.{u}‖ = 1 := by
  have h : ‖oneVector.{u}‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [oneVector]
  nlinarith [norm_nonneg oneVector.{u}]

private theorem badFails : ¬ arena.{u, v}.Law bad := by
  intro h
  have fail := h (E := Line.{u}) (F := Line.{v}) 0 0
    (by intro z hz t; simp) 0 0
  change (1 : ℝ) ≤ ‖(0 : Line.{u})‖ ^ 2 + ‖(0 : Line.{u})‖ ^ 2 at fail
  norm_num at fail

private def liftMap : Line.{u} →ₗ[ℂ] Line.{v} where
  toFun t := WithLp.toLp 2 (fun _ => t.ofLp ⟨()⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dependence : ObservationalDependence Sig.{u, v} actual := by
  intro role
  refine ⟨⟨Line.{u}, Line.{v}, inferInstance, inferInstance, inferInstance, inferInstance,
    0, liftMap, 0⟩, 0, oneVector, ?_⟩
  change (‖(0 : Line.{v})‖^2 + ‖0 + liftMap (0 : Line.{u})‖^2 + ‖liftMap (0 : Line.{u})‖^2) ≠
    (‖(0 : Line.{v})‖^2 + ‖0 + liftMap (0 : Line.{u})‖^2 + ‖oneVector.{v}‖^2)
  simp [norm_oneVector]

def typedEvidence : Registration arena.{u, v}
    (type_of% (@sum_sq_coefficients_le.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_sq_coefficients_le.{u, v}, bad, badFails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual bad badFails
  dependence := dependence

def contract : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sum_sq_coefficients_le.{u, v}) (Realization Sig.{u, v}) Unit Unit where
  unitName := .str ``typedEvidence "unit"
  realizationName := ``typedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨typedEvidence.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Sig (fun _ => energy) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.BlockNorm.FourPhasePencilCompression
    definition := none
    coordinates := #[0, 1, 6, 7, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

namespace MatrixContract

noncomputable section

open scoped Matrix.Norms.L2Operator
universe u

private abbrev Params :=
  (ι : Type u) × (_ : Fintype ι) × (_ : DecidableEq ι) × Matrix ι ι ℂ

private abbrev Sig :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params.{u}
    (fun p => Matrix p.1 p.1 ℂ) (fun _ => ℝ)

private def toeplitzNorm (p : Params.{u}) (W : Matrix p.1 p.1 ℂ) : ℝ :=
  letI : Fintype p.1 := p.2.1
  letI : DecidableEq p.1 := p.2.2.1
  let C := p.2.2.2
  ‖Matrix.fromBlocks C 0 W C‖

private def actual : Realization Sig.{u} :=
  realize Sig (fun _ => toeplitzNorm) (fun e => nomatch e)

private def rejected : Realization Sig.{u} :=
  realize Sig (fun _ _ _ => 2) (fun e => nomatch e)

private def law (R : Realization Sig.{u}) : Prop :=
  ∀ {ι : Type u} [f : Fintype ι] [d : DecidableEq ι] (C W : Matrix ι ι ℂ)
    (_ : ‖C + W‖ ≤ 1) (_ : ‖C - W‖ ≤ 1)
    (_ : ‖C + Complex.I • W‖ ≤ 1) (_ : ‖C - Complex.I • W‖ ≤ 1),
    R.readout () ⟨ι, f, d, C⟩ W ≤ 1

private abbrev arena : Arena where
  signature := Sig.{u}
  Law := law

private theorem rejectedFails : ¬ arena.{u}.Law rejected := by
  intro h
  have bad := h (ι := ULift.{u} Unit) 0 0
    (by simp) (by simp) (by simp) (by simp)
  change (2 : ℝ) ≤ 1 at bad
  norm_num at bad

private theorem dependence : ObservationalDependence Sig.{u} actual := by
  intro role
  let ι := ULift.{u} Unit
  refine ⟨⟨ι, inferInstance, inferInstance, 0⟩, 0, 1, ?_⟩
  change ‖Matrix.fromBlocks (0 : Matrix ι ι ℂ) 0 0 0‖ ≠
    ‖Matrix.fromBlocks (0 : Matrix ι ι ℂ) 0 1 0‖
  rw [show Matrix.fromBlocks (0 : Matrix ι ι ℂ) 0 0 0 = 0 by
    ext i j
    cases i <;> cases j <;> rfl, norm_zero]
  refine ne_of_lt (norm_pos_iff.mpr ?_)
  intro h
  have entry := congrArg
    (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ => M (Sum.inr ⟨()⟩) (Sum.inl ⟨()⟩)) h
  simp at entry

/-- Source equivalence for the operator norm of the lower Toeplitz block. -/
def typedEvidence : Registration arena.{u}
    (type_of% (@norm_fromBlocks_lowerToeplitz_le_one_of_four_phases.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@norm_fromBlocks_lowerToeplitz_le_one_of_four_phases.{u},
    rejected, rejectedFails⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejectedFails
  dependence := dependence

def contract : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_fromBlocks_lowerToeplitz_le_one_of_four_phases.{u}) (Realization Sig.{u}) Unit Unit where
  unitName := .str ``typedEvidence "unit"
  realizationName := ``typedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨typedEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Sig (fun _ => toeplitzNorm) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.BlockNorm.FourPhasePencilCompression
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end MatrixContract

end Reg.D5.S3.Quantum.BlockNorm.FourPhasePencilCompression
