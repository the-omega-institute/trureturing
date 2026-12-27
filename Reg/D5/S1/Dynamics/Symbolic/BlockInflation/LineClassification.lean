import D5.S1.Dynamics.Symbolic.BlockInflation.LineClassification
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S1.Dynamics.Symbolic.BlockInflation.CloseScaleRules
import Reg.D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales

/-! Observation of the scales of a rule on the line and of the rules induced on the axes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Dynamics.Symbolic.BlockInflation.LineClassification

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.CloseScaleRules
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.LineClassification
open Reg.D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales (multIndep_two_three)
open Reg.D5.S1.Dynamics.Symbolic.BlockInflation.CloseScaleRules
  (edge edge_not_window edge_not_complement)

universe u

private theorem isCellularAutomaton_id {V : Type u} [AddCommGroup V] :
    IsCellularAutomaton (id : (V → Bool) → V → Bool) :=
  ⟨{0}, fun u => u ⟨0, Finset.mem_singleton_self 0⟩, funext fun x => funext fun v =>
    congrArg x (add_zero v).symm⟩

namespace TwoScales

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => (ℤ → Bool) → ℤ → Bool) (fun _ => Submonoid ℕ)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ _ F => scaleSet F)
    (fun e => nomatch e)

/-- Every rule is given all integers as scales. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {F : (ℤ → Bool) → ℤ → Bool} (_ : IsCellularAutomaton F) {α β : ℕ}
    (_ : α ∈ T.readout () () F) (_ : β ∈ T.readout () () F) (_ : MultIndep α β),
    IsWindowRule F ∨ IsComplementShift F ∧ Odd α ∧ Odd β

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have hF : IsCellularAutomaton edge :=
    ⟨{0, 1}, fun u => u ⟨0, by simp⟩ && !(u ⟨1, by simp⟩), funext fun x => funext fun v =>
      congrArg (fun w => x w && !(x (v + 1))) (add_zero v).symm⟩
  exact (law hF trivial trivial multIndep_two_three).elim edge_not_window fun h =>
    edge_not_complement h.1

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (id : (ℤ → Bool) → ℤ → Bool), fun x i => !(x i), fun h => ?_⟩
  have h1 : scaleSet (id : (ℤ → Bool) → ℤ → Bool) = scaleSet fun x i => !(x i) := h
  have h2 : 2 ∈ scaleSet (id : (ℤ → Bool) → ℤ → Bool) :=
    ⟨one_le_two, fun x => by rw [Function.iterate_id]; rfl⟩
  rw [h1] at h2
  exact Bool.false_ne_true (congrFun (h2.2 fun _ => false) 0)

noncomputable def source : Registration arena (type_of% @window_or_complement_of_multIndep) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@window_or_complement_of_multIndep, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@window_or_complement_of_multIndep)
    (Realization signature) Unit Unit where
  unitName := .str ``window_or_complement_of_multIndep "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ _ F => scaleSet F)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.LineClassification
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TwoScales

namespace Classification

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => (ℤ → Bool) → ℤ → Bool) (fun _ => Submonoid ℕ)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ _ F => scaleSet F)
    (fun e => nomatch e)

/-- Every rule is given the single scale 1. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊥) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {F : (ℤ → Bool) → ℤ → Bool} (_ : IsCellularAutomaton F),
    ((T.readout () () F : Set ℕ) = {b | 1 ≤ b} ↔ IsWindowRule F) ∧
      ((T.readout () () F : Set ℕ) = {b | Odd b} ↔ IsComplementShift F) ∧
      ∃! k : Fin 4, ![(T.readout () () F : Set ℕ) = {b | 1 ≤ b},
        (T.readout () () F : Set ℕ) = {b | Odd b},
        ∃ g, 2 ≤ g ∧ T.readout () () F = Submonoid.powers g, T.readout () () F = ⊥] k

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have hw : IsWindowRule id := Or.inr ⟨0, 0, le_rfl, Or.inl (funext fun x => funext fun i => by
    rw [Finset.Icc_self, Finset.sup_singleton, add_zero]; rfl)⟩
  have h : ((⊥ : Submonoid ℕ) : Set ℕ) = {b | 1 ≤ b} := (law isCellularAutomaton_id).1.2 hw
  have h2 : 2 ∈ ((⊥ : Submonoid ℕ) : Set ℕ) := by
    rw [h]
    exact (one_le_two : 1 ≤ 2)
  exact absurd (Submonoid.mem_bot.1 h2) (by norm_num)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (id : (ℤ → Bool) → ℤ → Bool), fun x i => !(x i), fun h => ?_⟩
  have h1 : scaleSet (id : (ℤ → Bool) → ℤ → Bool) = scaleSet fun x i => !(x i) := h
  have h2 : 2 ∈ scaleSet (id : (ℤ → Bool) → ℤ → Bool) :=
    ⟨one_le_two, fun x => by rw [Function.iterate_id]; rfl⟩
  rw [h1] at h2
  exact Bool.false_ne_true (congrFun (h2.2 fun _ => false) 0)

noncomputable def source : Registration arena (type_of% @scaleSet_classification) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaleSet_classification, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaleSet_classification)
    (Realization signature) Unit Unit where
  unitName := .str ``scaleSet_classification "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ _ F => scaleSet F)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.LineClassification
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Classification

namespace Axes

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, (((ι → ℤ) → Bool) → (ι → ℤ) → Bool))
    (fun p => p.1) (fun _ => (ℤ → Bool) → ℤ → Bool)

private noncomputable def actual : Realization signature.{u} :=
  realize signature
    (fun _ p i => axisRule p.2 i)
    (fun e => nomatch e)

/-- Every induced rule is replaced by a constant. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law T := ∀ {ι : Type u} {F : ((ι → ℤ) → Bool) → (ι → ℤ) → Bool} (_ : IsCellularAutomaton F) (i :
      ι),
    IsCellularAutomaton (T.readout () ⟨ι, F⟩ i) ∧
      (∀ x : ℤ → Bool, F (fun v => x (v i)) = fun v => T.readout () ⟨ι, F⟩ i x (v i)) ∧
      scaleSet F ≤ scaleSet (T.readout () ⟨ι, F⟩ i) ∧
      ∀ α ∈ scaleSet F, ∀ β ∈ scaleSet F, MultIndep α β →
        IsWindowRule (T.readout () ⟨ι, F⟩ i) ∨
          IsComplementShift (T.readout () ⟨ι, F⟩ i) ∧ Odd α ∧ Odd β

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law (ι := PUnit.{u + 1}) isCellularAutomaton_id PUnit.unit).2.1 fun _ => true
  exact Bool.false_ne_true (congrFun h 0).symm

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift Bool, fun x _ => x fun i => if i.down then 1 else 0⟩, (⟨false⟩ : ULift Bool),
    (⟨true⟩ : ULift Bool), fun h => ?_⟩
  exact Bool.false_ne_true (congrFun (congrFun h fun n => decide (n = 1)) 0)

noncomputable def source : Registration arena.{u} (type_of% @axisRule_spec.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@axisRule_spec, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@axisRule_spec.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``axisRule_spec "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ p i => axisRule p.2 i)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.LineClassification
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Axes

end Reg.D5.S1.Dynamics.Symbolic.BlockInflation.LineClassification
