import D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedOrbitMixing
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The support bound in native mixing from stretched orbit moments. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedOrbitMixing

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout
open LeanInformationAudit Set
open PrimePowerRelations PositiveOrbitTransfer StretchedOrbitMixing
open scoped BigOperators ComplexConjugate

noncomputable section

private abbrev supportSignature : Signature := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private abbrev supportReadout : Unit → Unit → ℕ → ℕ := fun _ _ N => (N / 2) ^ 2 + 1

private def actual : Realization supportSignature :=
  realize supportSignature supportReadout (fun e => nomatch e)

private def rejected : Realization supportSignature :=
  realize supportSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := supportSignature
  Law R := ∀ {q k₀ : ℕ}, Odd q →
    ∀ (w₀ : Fin k₀ → ℝ) (z : Fin k₀ → PathIndex q → Circle) (stretch : ℝ),
    1 < stretch → (∀ a, 0 ≤ w₀ a) → (∑ a, w₀ a) = 1 →
    (∀ a, z a ∈ closure (phaseOrbit q '' Ioi 0)) →
    (∀ i j, i ≠ j →
      (∑ a, (w₀ a : ℂ) * ((z a i : ℂ) * conj (z a j : ℂ))) =
        (-stretch / ((q - 1 : ℕ) : ℝ) : ℝ)) →
    (∀ i j, (∑ a, (w₀ a : ℂ) * ((z a i : ℂ) * (z a j : ℂ))) = 0) →
    let N := q - 1
    ∃ (k : ℕ) (t w : Fin k → ℝ), 1 ≤ k ∧ k ≤ R.readout () () N ∧
      Function.Injective t ∧ (∀ j, 0 < t j) ∧ (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
      ∀ u v : Fin N, (∑ j, w j * mixingMatrix N (t j) u v) = 1 / (N : ℝ)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have emptyIndex (i : PathIndex 1) : False := by
    have hi := Finset.mem_Icc.mp i.property
    omega
  obtain ⟨k, _, _, hk, hbound, _⟩ :=
    h (q := 1) (k₀ := 1) (by decide) (fun _ => 1) (fun _ => phaseOrbit 1 1) 2
      (by norm_num) (by norm_num) (by simp)
      (fun _ => subset_closure ⟨1, Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1), rfl⟩)
      (fun i _ _ => (emptyIndex i).elim) (fun i _ => (emptyIndex i).elim)
  change k ≤ 0 at hbound
  omega

def supportFamily : Registration arena (type_of% @mixing_of_stretched_phase_moments) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mixing_of_stretched_phase_moments, rejected, rejected_fails⟩
  sensitivity := sensitivity _ _ _ rejected_fails
  dependence := by
    intro _
    refine ⟨(), 0, 2, ?_⟩
    change (1 : ℕ) ≠ 2
    decide

def supportAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mixing_of_stretched_phase_moments) (Realization supportSignature) Unit Unit where
  unitName := Lean.Name.str ``mixing_of_stretched_phase_moments "__information_unit"
  realizationName := ``supportFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨supportFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize supportSignature supportReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedOrbitMixing
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg",
        "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg", "fn", "arg", "arg", "fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedOrbitMixing
