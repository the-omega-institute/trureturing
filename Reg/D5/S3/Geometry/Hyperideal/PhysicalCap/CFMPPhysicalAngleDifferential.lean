import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPPhysicalAngleDifferential
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPPhysicalAngleDifferential.SinhGram
open _root_.CFMPPhysicalAngleDifferential
open _root_.CFMPPhysicalCorner
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev Params := Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ w o => w.2.2.2.2.2 * Real.sqrt
    (gramMinus w.1 o w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1)) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ x o a b d e s : ℝ, 0≤s → s^2=x^2-1 →
    0≤gramMinus x o a b d e →
    Real.sqrt (linkQ x a b * linkQ x d e - (linP x o a b d e)^2) =
      V.readout () ⟨x,a,b,d,e,s⟩ o
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h (5/4) 1 1 1 1 1 (3/4) (by norm_num) (by norm_num) (by norm_num [gramMinus])
  change Real.sqrt (linkQ (5/4) 1 1 * linkQ (5/4) 1 1 - (linP (5/4) 1 1 1 1 1)^2)=0 at hc
  have he := sinh_gram_cancellation (5/4) 1 1 1 1 1 (3/4)
    (by norm_num) (by norm_num) (by norm_num [gramMinus])
  rw [hc] at he
  have hh : 0 < (3/4:ℝ) * Real.sqrt (gramMinus (5/4) 1 1 1 1 1) :=
    mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num [gramMinus]))
  linarith
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨⟨5/4,1,1,1,1,3/4⟩,1,2,?_⟩
  change (3/4:ℝ)*Real.sqrt (gramMinus (5/4) 1 1 1 1 1) ≠
    (3/4:ℝ)*Real.sqrt (gramMinus (5/4) 2 1 1 1 1)
  intro h
  have hEq : Real.sqrt (gramMinus (5/4) 1 1 1 1 1) =
      Real.sqrt (gramMinus (5/4) 2 1 1 1 1) := by linarith
  have h1 := Real.sq_sqrt (show 0≤gramMinus (5/4) 1 1 1 1 1 by norm_num [gramMinus])
  have h2 := Real.sq_sqrt (show 0≤gramMinus (5/4) 2 1 1 1 1 by norm_num [gramMinus])
  rw [hEq,h2] at h1
  norm_num [gramMinus] at h1
def family : Registration arena (type_of% @_root_.CFMPPhysicalAngleDifferential.sinh_gram_cancellation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.CFMPPhysicalAngleDifferential.sinh_gram_cancellation,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.CFMPPhysicalAngleDifferential.sinh_gram_cancellation) (Realization sig) Unit Unit where
  unitName := `CFMPPhysicalAngleDifferential.sinh_gram_cancellation.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPPhysicalAngleDifferential.SinhGram.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ w o => w.2.2.2.2.2 * Real.sqrt
    (gramMinus w.1 o w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPPhysicalAngleDifferential
    definition := none
    coordinates := #[0,2,3,4,5,6]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPPhysicalAngleDifferential.SinhGram
