import D5.S3.Quantum.FourierCircuit.PauliCofactor
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.RankTwoProbe
open _root_.MUB.PauliCofactor
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => R3)
    (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ _ C => sqNorm C) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 5) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (C : R3), C.det = 0 →
    (gate C ↔ R.readout () () C ≤ 4 ∧ 4*sqNorm (cof C) ≤ (4-sqNorm C)^2)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h 0 (by norm_num)
  have hgate : gate (0 : R3) := by
    norm_num [gate, sqNorm, cof, Fin.sum_univ_three, Matrix.det_zero]
  have hh := (he.mp hgate).1
  norm_num [rejected, realize] at hh
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, fun _ _ => 1, ?_⟩
  intro h
  change sqNorm (0 : R3) = sqNorm (fun _ _ => 1) at h
  have h0 : sqNorm (0 : R3) = 0 := by simp [sqNorm]
  rw [h0] at h
  norm_num [sqNorm, Fin.sum_univ_three] at h

def family : Registration arena (type_of% @rank_two_gate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rank_two_gate, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
end Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.RankTwoProbe

namespace Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.RankTwoProbe
open _root_.MUB.PauliCofactor
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_two_gate) (Realization sig) Unit Unit where
  unitName := `MUB.PauliCofactor.rank_two_gate.__information_unit
  realizationName := `Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.RankTwoProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ C => sqNorm C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.FourierCircuit.PauliCofactor
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.RankTwoProbe

namespace Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.ShiftedDetProbe
open _root_.MUB.PauliCofactor
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => R3 → ℝ)
private def actual : Realization sig :=
  realize sig (fun _ _ x => scalar x) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (x : ℝ) (C : R3),
    (shifted x C).det = (R.readout () () x C : ℂ)

private theorem scalar_zero_matrix (x : ℝ) :
    scalar x (0 : R3) = x^4 + 8*x^3 + 24*x^2 + 32*x + 16 := by
  have h : sqNorm (0 : R3) = 0 := by simp [sqNorm]
  have hc : cof (0 : R3) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cof, Matrix.zero_apply]
  unfold scalar
  rw [h, hc, h, Matrix.det_zero]
  ring

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h 0 0
  rw [shifted_det, scalar_zero_matrix] at he
  norm_num [rejected, realize] at he

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he := congrFun h (0 : R3)
  change scalar 0 (0 : R3) = scalar 1 (0 : R3) at he
  rw [scalar_zero_matrix, scalar_zero_matrix] at he
  norm_num at he

def family : Registration arena (type_of% @shifted_det) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shifted_det, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@shifted_det) (Realization sig) Unit Unit where
  unitName := `MUB.PauliCofactor.shifted_det.__information_unit
  realizationName := `Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.ShiftedDetProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => scalar x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.FourierCircuit.PauliCofactor
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.ShiftedDetProbe
namespace Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.ShiftedDetNonzeroProbe
open _root_.MUB.PauliCofactor
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Matrix
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => R3 → C4)
private def actual : Realization sig :=
  realize sig (fun _ _ x C => shifted x C) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (x : ℝ) (C : R3) (_hx : 0 < x)
    (_h2 : 0 ≤ 24-2*sqNorm C) (_h1 : 0 ≤ 32-8*sqNorm C-8*C.det)
    (_h0 : 0 ≤ (4-sqNorm C)^2-4*sqNorm (cof C)-16*C.det),
    (R.readout () () x C).det ≠ 0
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hn := h 1 0 (by norm_num)
    (by norm_num [sqNorm]) (by norm_num [sqNorm])
    (by norm_num [sqNorm,cof,Fin.sum_univ_three])
  simp [rejected,realize] at hn
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he := congrArg (fun M : C4 => M 0 0) (congrFun h (0 : R3))
  norm_num [actual,realize,shifted,P,Matrix.smul_apply] at he
def family : Registration arena (type_of% @shifted_det_ne_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shifted_det_ne_zero, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@shifted_det_ne_zero) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.ShiftedDetNonzeroProbe.unit
  realizationName := `Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.ShiftedDetNonzeroProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x C => shifted x C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.FourierCircuit.PauliCofactor
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","fn","arg","arg","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms registration
end Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.ShiftedDetNonzeroProbe

namespace Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.SquareCofactorControl
open _root_.MUB.PauliCofactor
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => R3) (fun _ => C4)
private def actual : Realization sig :=
  realize sig (fun _ _ C => P C) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => (1 : C4)) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ C : R3,
    R.readout () () C * R.readout () () C =
      (sqNorm C : ℂ) • (1 : C4) - 2 • R.readout () () (cof C)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := congrFun (congrFun (h 0) 0) 0
  norm_num [rejected,realize,sqNorm,Matrix.one_apply,Matrix.neg_apply,Matrix.smul_apply,Matrix.ofNat_apply] at he
  change (1 : ℂ) = -2 at he
  norm_num at he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), (0 : R3), !![1,0,0;0,0,0;0,0,0], ?_⟩
  intro h
  have he := congrFun (congrFun h 0) 3
  norm_num [actual,realize,P,axis,pairIndex,pauli,Fin.sum_univ_three] at he

def family : Registration arena (type_of% @pauli_square_cofactor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pauli_square_cofactor, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@pauli_square_cofactor) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.SquareCofactorControl.unit
  realizationName := `Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.SquareCofactorControl.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ C => P C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.FourierCircuit.PauliCofactor
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg","fn","arg","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.SquareCofactorControl

namespace Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.SplitScalarControl
open _root_.MUB.PauliCofactor
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => R3 → ℝ)
private def actual : Realization sig :=
  realize sig (fun _ _ x C => scalar x C) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ x _ => (x-1)^4) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (C : R3) (e : Fin 4 → ℝ) (_hs : ∀ x : ℝ, R.readout () () x C = ∏ j, (x + e j)),
    gate C ↔ ∀ j, 0 ≤ e j
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hs : ∀ x : ℝ, rejected.readout () () x (0 : R3) = ∏ j : Fin 4, (x + (-1 : ℝ)) := by
    intro x
    simp [rejected,realize]
    ring
  have hg : gate (0 : R3) := by
    norm_num [gate,sqNorm,cof,Matrix.det_fin_three,Fin.sum_univ_three]
  have he := (h 0 (fun _ => -1) hs).mp hg 0
  norm_num at he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), (0:ℝ), 1, ?_⟩
  intro h
  have he := congrFun h (0 : R3)
  norm_num [actual,realize,scalar,sqNorm,cof,Matrix.det_fin_three,Fin.sum_univ_three] at he

def family : Registration arena (type_of% @split_gate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨split_gate, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@split_gate) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.SplitScalarControl.unit
  realizationName := `Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.SplitScalarControl.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x C => scalar x C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.FourierCircuit.PauliCofactor
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","domain","body","fn","arg","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Quantum.FourierCircuit.PauliCofactor.SplitScalarControl


