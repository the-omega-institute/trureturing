import D5.S3.Geometry.UnitQuaternions.RationalRelativeSpinShell
import Mathlib.NumberTheory.Real.Irrational
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.RationalRelativeSpinShell
noncomputable section
open _root_.D5.S3.Geometry.UnitQuaternions.RationalRelativeSpinShell
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Quaternion
open Quaternion

abbrev signature := Reg.Support.SingleDependentReadout.signature Setup
  (fun P => Fin P.count → Spin) (fun P => Fin P.count → Fin 4 → ℝ)

def actual : Realization signature :=
  realize signature (fun _ P w => familyRead P w) (fun e => nomatch e)

/-- This alternative reads absolute family spins using the unit reference for every setup. -/
def absolute : Realization signature :=
  realize signature (fun _ _ w i => relativeCoordinates ⟨1,one_ne_zero⟩ (w i))
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ P w, ShellCriteria (R.readout () P w) (
    ∃ scales : Fin P.count → ℚ, ∀ i, 0 < scales i ∧
      normSq (scales i • (w i).val) = normSq P.reference.val)

private def diagonal : Spin := ⟨⟨1,1,0,0⟩, by
  intro h
  have bad := congrArg (fun x : ℍ[ℚ] => x.re) h
  norm_num at bad⟩

private def base : Setup := ⟨1,diagonal⟩

private theorem absolute_fails : ¬arena.Law absolute := by
  intro law
  have tab := (law base (fun _ => diagonal)).1.mpr
    ⟨fun _ => 1,fun i => ⟨by norm_num,by simp [base]⟩⟩
  obtain ⟨r,hr⟩ := tab ⟨0, by decide⟩ 0
  change (r:ℝ) = relativeCoordinates ⟨1,one_ne_zero⟩ diagonal 0 at hr
  norm_num [relativeCoordinates,coordinates,diagonal,Quaternion.normSq_def'] at hr
  apply irrational_sqrt_two
  refine ⟨r⁻¹, ?_⟩
  push_cast
  rw [hr]
  simp

private theorem varies : ObservationalDependence signature actual := by
  intro _
  let P : Setup := ⟨1,⟨1,one_ne_zero⟩⟩
  refine ⟨P,fun _ => ⟨1,one_ne_zero⟩,fun _ => ⟨-1,neg_ne_zero.mpr one_ne_zero⟩,?_⟩
  intro eq
  have bad := congrArg (fun t : Fin P.count → Fin 4 → ℝ => t 0 0) eq
  norm_num [actual,realize,familyRead,relativeCoordinates,coordinates,
    P,Quaternion.normSq_def'] at bad

def evidence : Registration arena (type_of% @family_shell_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨family_shell_iff,absolute,absolute_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual absolute absolute_fails
  dependence := varies

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@family_shell_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.RationalRelativeSpinShell.unit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.RationalRelativeSpinShell.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P w => familyRead P w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.RationalRelativeSpinShell
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.RationalRelativeSpinShell
