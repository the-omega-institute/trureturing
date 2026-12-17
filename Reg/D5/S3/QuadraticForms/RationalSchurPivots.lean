import D5.S3.QuadraticForms.RationalSchurPivots
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuadraticForms.RationalSchurPivots

open _root_.D5.S3.QuadraticForms.RationalSchurPivots
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℕ
    (fun n => Matrix (Fin n) (Fin n) ℚ) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ n A => check n A) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ n : ℕ,
      let observe := R.readout () n
      ∀ A : Matrix (Fin n) (Fin n) ℚ, A.IsSymm →
        (observe A = true ↔ (realMatrix A).PosDef)

private def good : Matrix (Fin 2) (Fin 2) ℚ := fun i j => if i = j then 2 else 1

private def bad : Matrix (Fin 2) (Fin 2) ℚ := fun i j => if i = j then 2 else 3

private theorem bad_symm : bad.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem good_accepts : check 2 good = true := by norm_num [check, good, bad, schurTail, Fin.succ]

private theorem bad_rejects : check 2 bad = false := by norm_num [check, good, bad, schurTail, Fin.succ]

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hpd : (realMatrix bad).PosDef := (h 2 bad bad_symm).mp rfl
  have hh := (check_iff_posDef 2 bad bad_symm).mpr hpd
  rw [bad_rejects] at hh
  contradiction

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, good, bad, ?_⟩
  change check 2 good ≠ check 2 bad
  rw [good_accepts, bad_rejects]
  decide

def source : Registration arena (type_of% @check_iff_posDef) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@check_iff_posDef, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@check_iff_posDef) (Realization signature) Unit Unit where
  unitName := `D5.S3.QuadraticForms.RationalSchurPivots.check_iff_posDef.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.RationalSchurPivots.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n A => check n A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.RationalSchurPivots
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

end Reg.D5.S3.QuadraticForms.RationalSchurPivots
