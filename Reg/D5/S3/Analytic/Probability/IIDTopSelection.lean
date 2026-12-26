import D5.S3.Analytic.Probability.IIDTopSelection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators
open _root_.D5.S3.Analytic.Probability.IIDTopSelection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.UniverseSingleReadout (signature sensitivity)

namespace Reg.D5.S3.Analytic.Probability.IIDTopSelection

noncomputable section

universe u

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ k => k) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    {n k : ℕ} (_hk : k ≤ n + 1) (W : Fin (n + 1) → Ω → ℝ)
    (_hW : ∀ i, Integrable (W i) P) (_hi : iIndepFun W P)
    (_h0 : ∀ᵐ ω ∂P, ∀ i, 0 ≤ W i ω)
    (_hLaw : ∀ i, P.map (W i) = P.map (W 0)),
    let Q := (P.map (W 0)).quantile
    let bound := ∫ u in Ioo (0 : ℝ) 1, Q u * rankTail n (R.readout () () k) u
    (∀ A : Fin (n + 1) → Ω → ℝ, (∀ i, AEMeasurable (A i) P) →
      (∀ᵐ ω ∂P, (∀ i, A i ω ∈ Icc 0 1) ∧ (∑ i, A i ω) ≤ k) →
      (∫ ω, ∑ i, W i ω * A i ω ∂P) / (n+1 : ℝ) ≤ bound)
    ∧ ∃ A : Fin (n + 1) → Ω → ℝ, (∀ i, Measurable (A i)) ∧
      (∀ ω, (∀ i, A i ω = 0 ∨ A i ω = 1) ∧ (∑ i, A i ω) = k) ∧
      (∫ ω, ∑ i, W i ω * A i ω ∂P) / (n+1 : ℝ) = bound

private theorem bad : ¬ arena.{u}.Law rejected := by
  intro H
  let Ω := ULift.{u} Unit
  let : MeasurableSpace Ω := ⊤
  let P := Measure.dirac (ULift.up () : Ω)
  let : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  let W (_ : Fin (0 + 1)) (_ : Ω) := (1 : ℝ)
  have h := (H P (n := 0) (k := 1) (by decide) W
    (fun _ => integrable_const _) iIndepFun.of_subsingleton
    (Filter.Eventually.of_forall fun _ _ => zero_le_one)
    (fun _ => rfl)).1 W (fun _ => aemeasurable_const)
    (Filter.Eventually.of_forall fun _ => by simp [W])
  norm_num [W, rejected, realize, rankTail] at h

def source : Registration arena.{u} (type_of% @sharp_selection.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_selection.{u}, rejected, bad.{u}⟩
  sensitivity := sensitivity arena.{u}.Law actual rejected bad.{u}
  dependence := by
    intro _
    exact ⟨(), 0, 1, zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_selection.{u}) (Realization sig) Unit Unit where
  unitName := .str ``sharp_selection "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Probability.IIDTopSelection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Probability.IIDTopSelection
