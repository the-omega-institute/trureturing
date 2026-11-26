import D5.S3.Combinatorics.TraceAvoidingArrays.FiveRow.HardinA233178Chromatic
import D5.S3.ConceptDynamics.InformationEscape.DependentFamily
import Init.Prelude
import Init.SimpLemmas
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Reg.Support.SingleDependentReadout

/-! The leading transfer exponent controls the source recurrence's comparison term. -/

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233178Chromatic
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233178Chromatic
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

noncomputable section
abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)
def actual : Realization signature :=
  realize signature (fun _ _ n => n + 11) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ n => n + 10) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature
  Law R := ∀ (w : Column → ℤ) (n : ℕ), dotProduct w (v (R.readout () () n)) =
      6 * dotProduct w (v (n+10)) + 31 * dotProduct w (v (n+9)) -
      97 * dotProduct w (v (n+8)) - 163 * dotProduct w (v (n+7)) +
      417 * dotProduct w (v (n+6)) + 93 * dotProduct w (v (n+5)) -
      514 * dotProduct w (v (n+4)) + 192 * dotProduct w (v (n+3)) +
      72 * dotProduct w (v (n+2)) - 36 * dotProduct w (v (n+1))

private def firstCoordinate : Column → ℤ := fun p => if p = 0 then 1 else 0

private theorem firstCoordinate_apply (x : Column → ℤ) :
    dotProduct firstCoordinate x = x 0 := by
  simp only [firstCoordinate, dotProduct, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

set_option maxRecDepth 30000 in
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have good := result firstCoordinate 0
  have bad := h firstCoordinate 0
  simp only [firstCoordinate_apply] at good
  simp only [firstCoordinate_apply, rejected, realize] at bad
  have different : v 11 0 ≠ v 10 0 := by
    change (T ^ (11 : Fin 12).val).mulVec (1 : Column → ℤ) 0 ≠
      (T ^ (10 : Fin 12).val).mulVec (1 : Column → ℤ) 0
    rw [powers_table (11 : Fin 12), powers_table (10 : Fin 12)]
    decide +kernel
  apply different
  linarith only [good, bad]

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), 0, 1, by change (11 : ℕ) ≠ 12; decide⟩
def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@result) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233178Chromatic.auditUnit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233178Chromatic.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n + 11) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.FiveRow.HardinA233178Chromatic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end
end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233178Chromatic
