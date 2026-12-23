import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Arith.Additive.MoreiraVersteegen.TwoColor

/-! Source-bound coloring and quotient-sequence observations for Question 9.5. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Additive.MoreiraVersteegen.TwoColor

open LeanInformationAudit Filter
open scoped Topology Pointwise
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.MoreiraVersteegen

noncomputable section

attribute [local instance] Classical.propDecidable

namespace Coloring

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℕ → Fin 2) (fun _ => ℕ → Fin 2)

def actual : Realization signature :=
  realize signature (fun _ _ χ => χ) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (H : ℕ+ → ℕ+) (_hH : Tendsto H atTop atTop),
    ∃ χ : ℕ → Fin 2,
      (∀ i : Fin 2, ∃ x : ℕ, 0 < x ∧ R.readout () () χ x = i) ∧
      ∀ (i : Fin 2) (B C : Set ℕ),
        (∃ a b : ℕ, a ∈ B ∧ b ∈ B ∧ a < b) →
        B + C ⊆ {x | R.readout () () χ x = i} → sourceGrowthZero C H

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, hsurj, _⟩ := law id tendsto_id
  obtain ⟨_, _, hcolor⟩ := hsurj 1
  change (0 : Fin 2) = 1 at hcolor
  exact Nat.zero_ne_one (congrArg Fin.val hcolor)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), (fun _ => 0), (fun _ => 1), ?_⟩
  intro h
  have hcolor : (0 : Fin 2) = 1 := congrFun h 0
  exact Nat.zero_ne_one (congrArg Fin.val hcolor)

def family : Registration arena (type_of% @question_9_5) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@question_9_5, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@question_9_5) (Realization signature) Unit Unit where
  unitName := `MoreiraVersteegen.question_9_5.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.MoreiraVersteegen.TwoColor.Coloring.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ χ => χ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.MoreiraVersteegen.TwoColor
    definition := none
    coordinates := #[]
    readouts := #[{
      -- H, hH, ∃ χ, the left conjunction operand, i, ∃ x,
      -- the right conjunction operand and Eq LHS. Select χ in χ x.
      path := #["body", "body", "arg", "body", "fn", "arg", "body",
        "arg", "body", "arg", "fn", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Coloring

namespace QuotientLimit

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (ℕ+ → ℕ+)
    (fun _ => Set ℕ) (fun _ => ℕ+ → ℝ)

def actual : Realization signature :=
  realize signature (fun _ H C N =>
    (((Finset.Icc 1 (N : ℕ)).filter (fun c => c ∈ C)).card : ℝ) /
      ((H N).val : ℝ)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ χ : ℕ → Fin 2,
    ∃ (H : ℕ+ → ℕ+) (i : Fin 2) (B C : Set ℕ),
      Tendsto H atTop atTop ∧ B ⊆ Set.Ici 1 ∧ C ⊆ Set.Ici 1 ∧
      B.ncard = 2 ∧ (B = {1, 2} ∨ B = {1, 3}) ∧ C.Infinite ∧
      B + C ⊆ {x | χ x = i} ∧ ¬ sourceGrowthZero C H ∧
      Tendsto (R.readout () H C) atTop (𝓝 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlimit⟩ := law (fun _ => 0)
  change Tendsto (fun _ : ℕ+ => (0 : ℝ)) atTop (𝓝 1) at hlimit
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlimit)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨id, (∅ : Set ℕ), ({1} : Set ℕ), ?_⟩
  intro h
  have hAtOne := congrFun h (1 : ℕ+)
  norm_num [actual, realize, Finset.Icc_self, Finset.filter_singleton, PNat.one_coe] at hAtOne
  simp at hAtOne

def family : Registration arena (type_of% @question_9_5_fixed_coloring_fails) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@question_9_5_fixed_coloring_fails, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@question_9_5_fixed_coloring_fails) (Realization signature) Unit Unit where
  unitName := `MoreiraVersteegen.question_9_5_fixed_coloring_fails.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.MoreiraVersteegen.TwoColor.QuotientLimit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ H C N =>
    (((Finset.Icc 1 (N : ℕ)).filter (fun c => c ∈ C)).card : ℝ) /
      ((H N).val : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.MoreiraVersteegen.TwoColor
    definition := none
    coordinates := #[1]
    readouts := #[{
      -- χ, ∃ H i B C, eight right conjunction operands, then the map of Tendsto.
      -- Select the entire quotient lambda with H as parameter and C as state.
      path := #["body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "fn", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QuotientLimit

end

end Reg.D5.S3.Arith.Additive.MoreiraVersteegen.TwoColor
