import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent

/-! Source-bound audits for the filled conditional pencil. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u v

open Matrix MeasureTheory RHLinalg Set
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation
open _root_.PetzFilledConditionalResolvent
open _root_.D5.S3.Quantum.Divergence.SpectralCeilingRelativeEntropy (overlap)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent

namespace ScalarLog

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x - y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {x y : ℝ} (_ : 0 ≤ x) (_ : 0 < y),
    IntegrableOn (scalarIntegrand x y) (Ioi 0) ∧
      (∫ v in Ioi (0 : ℝ), scalarIntegrand x y v) = x * L.readout () () (Real.log x) (Real.log y)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hp : (0 : ℝ) < 1 := zero_lt_one
  have he := (h hp.le hp).2.symm.trans (integral_scalarIntegrand hp.le hp).2
  norm_num [rejected, realize] at he

def sourceRegistration : Registration arena (type_of% @integral_scalarIntegrand) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integral_scalarIntegrand,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    have he := congrFun h 0
    change (0 : ℝ) - 0 = 1 - 0 at he
    norm_num at he

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@integral_scalarIntegrand) (Realization signature) Unit Unit where
  unitName := `PetzFilledConditionalResolvent.integral_scalarIntegrand.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent.ScalarLog.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x - y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ScalarLog

namespace TraceLog

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ => Complex.re) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℂ}
    (hX : X.PosSemidef) (_ : Y.PosDef),
    IntegrableOn (shiftedIntegrand hX.isHermitian Y) (Ioi 0) ∧
      (∫ v in Ioi (0 : ℝ), shiftedIntegrand hX.isHermitian Y v) =
        L.readout () () (X * (CFC.log X - CFC.log Y)).trace

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  have hX : (0 : Matrix n n ℂ).PosSemidef := Matrix.PosSemidef.zero
  have hY : (1 : Matrix n n ℂ).PosDef := Matrix.PosDef.one
  have he := (h hX hY).2.symm.trans (integral_shiftedIntegrand hX hY).2
  norm_num [rejected, realize] at he

def sourceRegistration : Registration arena.{u} (type_of% @integral_shiftedIntegrand.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integral_shiftedIntegrand.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℂ), 1, ?_⟩
    change (0 : ℂ).re ≠ (1 : ℂ).re
    norm_num

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@integral_shiftedIntegrand.{u}) (Realization signature) Unit Unit where
  unitName := `PetzFilledConditionalResolvent.integral_shiftedIntegrand.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent.TraceLog.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => Complex.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TraceLog

namespace SpectralSum

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosDef)
    {v : ℝ} (hv : 0 ≤ v),
    L.readout () () (quadraticForm hX.isHermitian Y v) (∑ j, ∑ i, (hX.isHermitian.eigenvalues j ^ 2 /
        (hY.isHermitian.eigenvalues i + v * filledEigenvalue (hX.isHermitian.eigenvalues j))) *
        overlap hX.isHermitian hY.isHermitian j i)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  have hz : (0 : Matrix n n ℂ).PosSemidef := Matrix.PosSemidef.zero
  have hp : (1 : Matrix n n ℂ).PosDef := Matrix.PosDef.one
  exact h hz hp (v := 0) le_rfl

def sourceRegistration : Registration arena.{u} (type_of% @quadraticForm_eq_sum.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadraticForm_eq_sum.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    have he : (1 : ℝ) = 0 := Eq.mp (congrFun h 0) rfl
    norm_num at he

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@quadraticForm_eq_sum.{u}) (Realization signature) Unit Unit where
  unitName := `PetzFilledConditionalResolvent.quadraticForm_eq_sum.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent.SpectralSum.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SpectralSum

namespace ShiftedSpectralSum

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) {v : ℝ} (hv : 0 ≤ v),
    L.readout () () (shiftedIntegrand hX.isHermitian Y v) (∑ j, ∑ i,
      scalarIntegrand (hX.isHermitian.eigenvalues j) (hY.isHermitian.eigenvalues i) v *
        overlap hX.isHermitian hY.isHermitian j i)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  have hz : (0 : Matrix n n ℂ).PosSemidef := Matrix.PosSemidef.zero
  have hp : (1 : Matrix n n ℂ).PosDef := Matrix.PosDef.one
  exact h hz hp (v := 0) le_rfl

def sourceRegistration : Registration arena.{u} (type_of% @shiftedIntegrand_eq_sum.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shiftedIntegrand_eq_sum.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    have he : (1 : ℝ) = 0 := Eq.mp (congrFun h 0) rfl
    norm_num at he

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@shiftedIntegrand_eq_sum.{u}) (Realization signature) Unit Unit where
  unitName := `PetzFilledConditionalResolvent.shiftedIntegrand_eq_sum.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent.ShiftedSpectralSum.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ShiftedSpectralSum

namespace ProjectionProduct

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) (fun p => Matrix p p ℂ)
    (fun p => (Matrix p p ℂ) → Prop)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (hX : X.IsHermitian),
    L.readout () n (kernelProjection hX * kernelProjection hX) (kernelProjection hX)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  exact h (X := (0 : Matrix n n ℂ)) Matrix.isHermitian_zero

def sourceRegistration : Registration arena.{u} (type_of% @kernelProjection_idempotent.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kernelProjection_idempotent.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨ULift.{u} Unit, 0, (fun _ _ => 1), ?_⟩
    intro h
    have he := Eq.mp (congrFun h 0) (Eq.refl 0)
    have hc := congrFun (congrFun he ⟨()⟩) ⟨()⟩
    exact one_ne_zero (show (1 : ℂ) = 0 from hc)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@kernelProjection_idempotent.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzFilledConditionalResolvent.kernelProjection_idempotent.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent.ProjectionProduct.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProjectionProduct

namespace FixedVectors

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) (fun p => p → ℂ)
    (fun p => (p → ℂ) → Prop)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (z : n → ℂ),
    L.readout () n (kernelProjection hX *ᵥ z) z ↔ X *ᵥ z = 0

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  exact (h (X := (0 : Matrix n n ℂ)) Matrix.isHermitian_zero 0).mpr (by simp)

def sourceRegistration : Registration arena.{u} (type_of% @kernelProjection_mulVec_eq_self_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kernelProjection_mulVec_eq_self_iff.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨ULift.{u} Unit, 0, (fun _ => 1), ?_⟩
    intro h
    have he := Eq.mp (congrFun h 0) (Eq.refl 0)
    have hc := congrFun he ⟨()⟩
    exact one_ne_zero (show (1 : ℂ) = 0 from hc)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@kernelProjection_mulVec_eq_self_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzFilledConditionalResolvent.kernelProjection_mulVec_eq_self_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent.FixedVectors.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FixedVectors

namespace PencilAction

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) (fun p => (p × p) → ℂ)
    (fun p => ((p × p) → ℂ) → Prop)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] (Y Z M : Matrix n n ℂ) (v : ℝ),
    L.readout () n (pencil Y Z v *ᵥ M.vec) (Y * M + (v : ℂ) • (M * Z)).vec

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  exact h (0 : Matrix n n ℂ) 0 0 0

def sourceRegistration : Registration arena.{u} (type_of% @pencil_mulVec.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pencil_mulVec.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨ULift.{u} Unit, 0, (fun _ => 1), ?_⟩
    intro h
    have he := Eq.mp (congrFun h 0) (Eq.refl 0)
    have hc := congrFun he (⟨()⟩, ⟨()⟩)
    exact one_ne_zero (show (1 : ℂ) = 0 from hc)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@pencil_mulVec.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzFilledConditionalResolvent.pencil_mulVec.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent.PencilAction.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PencilAction

namespace HermitianProjection

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) (fun _ => Star ℂ)
    (fun n => Matrix n n ℂ → Prop)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ n st => @Matrix.IsHermitian ℂ n st) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (hX : X.IsHermitian),
    L.readout () n (inferInstance : Star ℂ) (kernelProjection hX)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  exact h (X := (0 : Matrix n n ℂ)) Matrix.isHermitian_zero

def sourceRegistration : Registration arena.{u} (type_of% @kernelProjection_isHermitian.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kernelProjection_isHermitian.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    let n := ULift.{u} Unit
    let A : Matrix n n ℂ := fun _ _ => 1
    let idStar : Star ℂ := ⟨id⟩
    let zeroStar : Star ℂ := ⟨fun _ => 0⟩
    refine ⟨n, idStar, zeroStar, ?_⟩
    intro h
    have hleft : @Matrix.IsHermitian ℂ n idStar A := rfl
    have hright : @Matrix.IsHermitian ℂ n zeroStar A := Eq.mp (congrFun h A) hleft
    have hdiag := congrFun (congrFun hright ⟨()⟩) ⟨()⟩
    exact zero_ne_one (show (0 : ℂ) = 1 from hdiag)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@kernelProjection_isHermitian.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzFilledConditionalResolvent.kernelProjection_isHermitian.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent.HermitianProjection.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ n st => @Matrix.IsHermitian ℂ n st) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HermitianProjection

namespace PencilPositivity

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ n : Type u, DecidableEq n)
    (fun p => Matrix p.1 p.1 ℂ)
    (fun p => Matrix p.1 p.1 ℂ → ℝ → Matrix (p.1 × p.1) (p.1 × p.1) ℂ)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ p Y => @pencil p.1 p.2 Y) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosDef)
    {v : ℝ} (hv : 0 ≤ v),
    (L.readout () ⟨n, inferInstance⟩ Y (filledRight hX.isHermitian) v).PosDef

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  have hz : (0 : Matrix n n ℂ).PosSemidef := Matrix.PosSemidef.zero
  have hp : (1 : Matrix n n ℂ).PosDef := Matrix.PosDef.one
  have h0 : (0 : Matrix (n × n) (n × n) ℂ).PosDef := h hz hp (v := 0) le_rfl
  have he := h0.diag_pos (i := (⟨()⟩, ⟨()⟩))
  simp at he

def sourceRegistration : Registration arena.{u} (type_of% @pencil_posDef.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pencil_posDef.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    let n := ULift.{u} Unit
    let k : n × n := (⟨()⟩, ⟨()⟩)
    refine ⟨⟨n, inferInstance⟩, 0, 1, ?_⟩
    intro h
    have he := congrArg (fun f => f 0 0 k k) h
    change pencil 0 0 0 k k = pencil 1 0 0 k k at he
    simp [pencil, Matrix.kronecker_apply, Matrix.one_apply_eq] at he

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@pencil_posDef.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzFilledConditionalResolvent.pencil_posDef.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent.PencilPositivity.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p Y => @pencil p.1 p.2 Y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PencilPositivity


namespace FilledSpectrum

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) (fun n => Matrix n n ℂ)
    (fun n => Matrix n n ℂ → Prop)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ n x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (hX : X.IsHermitian),
    L.readout () n (filledRight hX) (RHLinalg.specMap hX filledEigenvalue)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  exact h (X := (0 : Matrix n n ℂ)) Matrix.isHermitian_zero

def sourceRegistration : Registration arena.{u} (type_of% @filledRight_eq_specMap.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@filledRight_eq_specMap.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨ULift.{u} Unit, 0, (fun _ _ => 1), ?_⟩
    intro h
    have he := Eq.mp (congrFun h 0) (Eq.refl 0)
    have hc := congrFun (congrFun he ⟨()⟩) ⟨()⟩
    exact one_ne_zero (show (1 : ℂ) = 0 from hc)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@filledRight_eq_specMap.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzFilledConditionalResolvent.filledRight_eq_specMap.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent.FilledSpectrum.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ n x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FilledSpectrum

end Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent
