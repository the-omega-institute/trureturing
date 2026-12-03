import D5.S3.Arith.Abundancy.ReducedProgressionMean
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Arith.Abundancy.ReducedProgressionMean

open _root_.D5.S3.Arith.Abundancy.ReducedProgressionMean
open _root_.D5.S3.Arith.Robin.PrimeFiberPropagation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Finset
noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ n => divisorRatio n) (fun e => nomatch e)

def inflated : Realization signature :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change divisorRatio 0 ≠ divisorRatio 1
  norm_num [divisorRatio]

abbrev sumArena : Arena where
  signature := signature
  Law R := ∀ {a b N Y : ℕ}, 0 < a → a.Coprime b → (∀ i < N, a + b * i ≤ Y) →
    ∑ i ∈ range N, R.readout () () (a + b * i) ≤
      (N : ℝ) * ∑ d ∈ Icc 1 Y, ((d : ℝ)⁻¹) ^ 2 + ∑ d ∈ Icc 1 Y, (d : ℝ)⁻¹

private theorem inflated_sum_fails : ¬ sumArena.Law inflated := by
  intro law
  have h := law (a := 1) (b := 0) (N := 1) (Y := 1) (by decide) (by decide) (by simp)
  norm_num [inflated, realize] at h

abbrev smallArena : Arena where
  signature := signature
  Law R := ∀ {a b N Y : ℕ}, 0 < a → a.Coprime b → (∀ i < N, a + b * i ≤ Y) →
    (N : ℝ) * ∑ d ∈ Icc 1 Y, ((d : ℝ)⁻¹) ^ 2 + ∑ d ∈ Icc 1 Y, (d : ℝ)⁻¹ < 2 * N →
    ∃ i < N, R.readout () () (a + b * i) < 2

private theorem inflated_small_fails : ¬ smallArena.Law inflated := by
  intro law
  obtain ⟨i, hi, h⟩ := law (a := 1) (b := 0) (N := 2) (Y := 1) (by decide) (by decide)
    (by simp) (by norm_num)
  norm_num [inflated, realize] at h

def sumFamily : Registration sumArena (type_of% @divisor_ratio_sum_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨divisor_ratio_sum_le, inflated, inflated_sum_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨inflated, ?_, rfl, inflated_sum_fails⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := depends

def sumAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@divisor_ratio_sum_le) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Abundancy.ReducedProgressionMean.divisor_ratio_sum_le.audit
  realizationName := `Reg.D5.S3.Arith.Abundancy.ReducedProgressionMean.sumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sumArena⟩
  objectArena := .source ⟨sumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sumArena ⟨sumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Abundancy.ReducedProgressionMean
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def smallFamily : Registration smallArena (type_of% @exists_divisor_ratio_lt_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_divisor_ratio_lt_two, inflated, inflated_small_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨inflated, ?_, rfl, inflated_small_fails⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := depends

def smallAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_divisor_ratio_lt_two) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Abundancy.ReducedProgressionMean.exists_divisor_ratio_lt_two.audit
  realizationName := `Reg.D5.S3.Arith.Abundancy.ReducedProgressionMean.smallFamily
  realizationSource := none
  generated := false
  arena := .source ⟨smallArena⟩
  objectArena := .source ⟨smallArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source smallArena ⟨smallFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Abundancy.ReducedProgressionMean
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.Abundancy.ReducedProgressionMean
