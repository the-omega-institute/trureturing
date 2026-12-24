import D5.S3.Quantum.Divergence.TraceEntropy.PurityModularResponseCriterion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Divergence.TraceEntropy.PurityModularResponseCriterion

open _root_.D5.S3.Quantum.Divergence.TraceEntropy.PurityModularResponseCriterion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ ι : Type u, Fintype ι)
    (fun p => p.1 → ℝ) (fun _ => Set ℝ)

/-- The observation is the set of populations of the occupied levels of a seed. -/
private def actual : Realization signature.{u} :=
  realize signature (fun _ p m => @occupiedValues p.1 p.2 m) (fun e => nomatch e)

/-- The erased observation forgets the seed and always returns all real numbers. -/
private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => Set.univ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} [inst : Fintype ι] (m K : ι → ℝ), m ≠ 0 →
    (∀ i, m i ≠ 0 → K i = -Real.log (population m i)) →
    ((∃ c : ℝ, ∀ v : ι → ℝ, modularResponse m K v = c * purityResponse m v) ↔
        (R.readout () ⟨ι, inst⟩ m).encard ≤ 2) ∧
      ((∀ v : ι → ℝ, purityResponse m v = 0 → modularResponse m K v = 0) ↔
        (occupiedValues m).encard ≤ 2) ∧
      (∀ x y : ℝ, x ≠ y → occupiedValues m = {x, y} →
        0 < (Real.log x - Real.log y) / (2 * (x - y)) ∧
        ∀ c : ℝ, (∀ v : ι → ℝ, modularResponse m K v = c * purityResponse m v) ↔
          c = (Real.log x - Real.log y) / (2 * (x - y))) ∧
      ((∀ v : ι → ℝ, purityResponse m v = 0) ↔ (occupiedValues m).Subsingleton) ∧
      ((∀ v : ι → ℝ, modularResponse m K v = 0) ↔ (occupiedValues m).Subsingleton)

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have hm : (fun _ : PUnit.{u + 1} => (1 : ℝ)) ≠ 0 := fun e => one_ne_zero (congrFun e PUnit.unit)
  have hs : (occupiedValues fun _ : PUnit.{u + 1} => (1 : ℝ)).Subsingleton := by
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩
    rw [Subsingleton.elim i j]
  have hone := (purity_modular_response_criterion (fun _ : PUnit.{u + 1} => (1 : ℝ))
    (fun i => -Real.log (population (fun _ => 1) i)) hm fun _ _ => rfl).2.2.2.2.2 hs
  have hle : (Set.univ : Set ℝ).encard ≤ 2 :=
    (h (fun _ : PUnit.{u + 1} => (1 : ℝ)) (fun i => -Real.log (population (fun _ => 1) i)) hm
      fun _ _ => rfl).1.1 ⟨0, fun v => by rw [hone v, zero_mul]⟩
  rw [Set.infinite_univ.encard_eq] at hle
  exact absurd hle (by decide)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, inferInstance⟩, (fun _ => 1), (fun _ => 0), ?_⟩
  change occupiedValues (fun _ : PUnit.{u + 1} => (1 : ℝ)) ≠
    occupiedValues (fun _ : PUnit.{u + 1} => (0 : ℝ))
  intro h
  have h1 : population (fun _ : PUnit.{u + 1} => (1 : ℝ)) PUnit.unit ∈
      occupiedValues (fun _ : PUnit.{u + 1} => (1 : ℝ)) := ⟨PUnit.unit, one_ne_zero, rfl⟩
  rw [h] at h1
  obtain ⟨_, h0, _⟩ := h1
  exact h0 rfl

def source : Registration arena.{u} (type_of% @purity_modular_response_criterion.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@purity_modular_response_criterion, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@purity_modular_response_criterion.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Divergence.TraceEntropy.PurityModularResponseCriterion.purity_modular_response_criterion.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.TraceEntropy.PurityModularResponseCriterion.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p m => @occupiedValues p.1 p.2 m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.TraceEntropy.PurityModularResponseCriterion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Divergence.TraceEntropy.PurityModularResponseCriterion
