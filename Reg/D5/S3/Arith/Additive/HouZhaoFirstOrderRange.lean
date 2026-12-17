import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Additive.HouZhaoFirstOrderRange
import Reg.Support.SingleDependentReadout

/-! Both readouts vary at input dimension two. Minimum weight distinguishes maps
of weights four and five. Kernel dimension distinguishes the weight-five map from the zero map. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Arith.Additive.HouZhaoFirstOrderRange

open _root_.D5.S3.Arith.Additive.HouZhaoFirstOrderRange
  (houZhaoFirstOrderRange houZhaoFirstOrderDimensionAtLeastFive)
open _root_.D5.S3.Arith.SumFreeCodeDimensionRefutation
  (V Monomials parityMatrix parityCheck codeDim)
open _root_.D5.S3.Arith.SumFreeCodeMinimumWeightRefutation (SumFree minimumWeight)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

namespace Range

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => V n → V n) (fun _ => ℕ∞)

def actual : Realization signature :=
  realize signature (fun _ n h => minimumWeight (ZMod 3) n 1 h) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law family := ∀ (n : ℕ) (_ : 2 ≤ n) (d : ℕ∞),
    (∃ h : V n → V n, SumFree (ZMod 3) 1 h ∧ family.readout () n h = d) ↔
      d = 4 ∨ d = 5

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, hweight⟩ := (law 2 le_rfl 4).mpr (Or.inl rfl)
  change (0 : ℕ∞) = 4 at hweight
  exact (by decide : (0 : ℕ∞) ≠ 4) hweight

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨h₄, _, hweight₄⟩ := (houZhaoFirstOrderRange 2 le_rfl 4).mpr (Or.inl rfl)
  obtain ⟨h₅, _, hweight₅⟩ := (houZhaoFirstOrderRange 2 le_rfl 5).mpr (Or.inr rfl)
  refine ⟨2, h₄, h₅, ?_⟩
  change minimumWeight (ZMod 3) 2 1 h₄ ≠ minimumWeight (ZMod 3) 2 1 h₅
  rw [hweight₄, hweight₅]
  decide

def evidence : Registration arena (type_of% @houZhaoFirstOrderRange) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨houZhaoFirstOrderRange, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@houZhaoFirstOrderRange) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Additive.HouZhaoFirstOrderRange.houZhaoFirstOrderRange.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.HouZhaoFirstOrderRange.Range.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n h => minimumWeight (ZMod 3) n 1 h)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.HouZhaoFirstOrderRange
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Range

namespace DimensionAtLeastFive

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => V n → V n) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ n h => codeDim n 1 h) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law family := ∀ {n : ℕ} (h : V n → V n)
    (_ : 5 ≤ minimumWeight (ZMod 3) n 1 h), family.readout () n h = 3 ^ n - 2 * n - 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨h, _, hweight⟩ := (houZhaoFirstOrderRange 2 le_rfl 5).mpr (Or.inr rfl)
  have hdim := law h hweight.ge
  change (0 : ℕ) = 3 ^ 2 - 2 * 2 - 1 at hdim
  exact (by decide : (0 : ℕ) ≠ 3 ^ 2 - 2 * 2 - 1) hdim

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨h, _, hweight⟩ := (houZhaoFirstOrderRange 2 le_rfl 5).mpr (Or.inr rfl)
  refine ⟨2, h, 0, ?_⟩
  change codeDim 2 1 h ≠ codeDim 2 1 0
  have hdim := houZhaoFirstOrderDimensionAtLeastFive h hweight.ge
  let H := parityCheck 2 1 (0 : V 2 → V 2)
  have hproper : H.range ≠ ⊤ := by
    intro hr
    have hm : Pi.single (Sum.inr (0 : Fin 2)) (1 : ZMod 3) ∈ H.range := by rw [hr]; trivial
    obtain ⟨w, hw⟩ := hm
    have he := congrFun hw (Sum.inr 0)
    change (∑ x, parityMatrix 2 1 0 (.inr 0) x * w x) = 1 at he
    simp [parityMatrix] at he
  have hrank := Submodule.finrank_lt hproper
  rw [Module.finrank_pi, Fintype.card_sum] at hrank
  have hrows : Fintype.card (Monomials 2 1) + Fintype.card (Fin 2) = 5 := by decide
  rw [hrows] at hrank
  have hnull := H.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hnull
  have hlength : Fintype.card (V 2) = 9 := by decide
  rw [hlength] at hnull
  change codeDim 2 1 h ≠ Module.finrank (ZMod 3) H.ker
  omega

def evidence : Registration arena (type_of% @houZhaoFirstOrderDimensionAtLeastFive) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@houZhaoFirstOrderDimensionAtLeastFive, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@houZhaoFirstOrderDimensionAtLeastFive) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Arith.Additive.HouZhaoFirstOrderRange.houZhaoFirstOrderDimensionAtLeastFive
    "__information_unit"
  realizationName := `Reg.D5.S3.Arith.Additive.HouZhaoFirstOrderRange.DimensionAtLeastFive.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n h => codeDim n 1 h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.HouZhaoFirstOrderRange
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DimensionAtLeastFive

end Reg.D5.S3.Arith.Additive.HouZhaoFirstOrderRange
