import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout
import D5.S3.Weil.Separator.SparsePrimeLocalization

/-! A function-valued source law for localization of the native prime functional. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Separator.SparsePrimeLocalization

open LeanInformationAudit Set
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.TestFunctions
open _root_.D5.S3.Weil.PrimePoleTerms
open _root_.D5.S3.Weil.Separator.SparsePrimeLocalization

abbrev signature : Signature where
  Params := Unit
  State _ := WeilTestFunction
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := WeilTestFunction
  Anchor := Empty
  finiteAnchor := inferInstance

def sourceSquare : Realization signature :=
  realize signature (fun _ _ f => convolutionSquare f) (fun e => nomatch e)

abbrev sourceArena : Arena where
  signature := signature
  Law R := ∀ (f : WeilTestFunction) (ε : ℝ), ε < 1 / 34 →
    tsupport (f : ℝ → ℂ) ⊆ fiveClusterSupport ε →
      primeTerm (R.readout () () f) =
        ∑ n ∈ ({2, 4, 8, 16} : Finset ℕ), primeSummand (R.readout () () f) n

theorem source_bridge :
    (type_of% @primeTerm_eq_four_dyadic) ↔ sourceArena.Law sourceSquare := Iff.rfl

theorem actual_law : sourceArena.Law sourceSquare := primeTerm_eq_four_dyadic

namespace LogStep

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => Real.log (n : ℝ)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b : ℕ}, 0 < a → a < b →
    1 / ((a : ℝ) + 1) ≤ R.readout () () b - Real.log a

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (a := 1) (b := 2) (by norm_num) (by norm_num)
  norm_num [rejected, realize] at hbad

def family : Registration arena (type_of% @log_nat_step_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@log_nat_step_lower, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 1, 2, ?_⟩
    change Real.log ((1 : ℕ) : ℝ) ≠ Real.log ((2 : ℕ) : ℝ)
    exact ne_of_lt (Real.log_lt_log (by norm_num) (by norm_num))

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@log_nat_step_lower) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Separator.SparsePrimeLocalization.log_nat_step_lower.__information_unit
  realizationName := `Reg.D5.S3.Weil.Separator.SparsePrimeLocalization.LogStep.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => Real.log (n : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℕ
  sourceSelection := some {
    owner := `D5.S3.Weil.Separator.SparsePrimeLocalization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end LogStep

end Reg.D5.S3.Weil.Separator.SparsePrimeLocalization
