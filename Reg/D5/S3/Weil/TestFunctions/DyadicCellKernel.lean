import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Weil.TestFunctions.DyadicCellKernel
import Mathlib.Analysis.Real.Sqrt

/-! The readout is the complete geometric cell transform of the same source sequence. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.TestFunctions.DyadicCellKernel

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.TestFunctions.DyadicCellKernel

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℕ) (fun _ => ℕ → ℝ) (fun _ => ℕ → ℝ)

def actual : Realization signature :=
  realize signature (fun _ p x => dyadicToeplitz p.1 p.2 x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (q : ℝ) (_hq : q ^ 2 = 1 / 2) (N : ℕ) (x : ℕ → ℝ),
    (∀ i, i < N → R.readout () ⟨q, N⟩ x i = x i) ↔
      ∃ a : ℝ, (a = 0 ∨ N % 4 = 1) ∧ ∀ i, i < N → x i = a * mode q i

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hq : (Real.sqrt (1 / 2 : ℝ)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hv : ∃ a : ℝ, (a = 0 ∨ (1 : ℕ) % 4 = 1) ∧
      ∀ i, i < (1 : ℕ) → (1 : ℝ) = a * mode (Real.sqrt (1 / 2 : ℝ)) i := by
    refine ⟨1, Or.inr (by norm_num), ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    simp [hi0, mode]
  have hh := (h (Real.sqrt (1 / 2 : ℝ)) hq 1 (fun _ => 1)).mpr hv
  have hzero := hh 0 (by norm_num)
  norm_num [rejected, realize] at hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Real.sqrt (1 / 2 : ℝ), 1⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  intro he
  have hzero := congrFun he 0
  norm_num [actual, realize, dyadicToeplitz] at hzero

def family : Registration arena (type_of% @dyadic_cell_kernel_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨dyadic_cell_kernel_iff, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dyadic_cell_kernel_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.TestFunctions.DyadicCellKernel.dyadic_cell_kernel_iff.__information_unit
  realizationName := `Reg.D5.S3.Weil.TestFunctions.DyadicCellKernel.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => dyadicToeplitz p.1 p.2 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.TestFunctions.DyadicCellKernel
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "fn", "arg", "fn"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end Reg.D5.S3.Weil.TestFunctions.DyadicCellKernel
end
