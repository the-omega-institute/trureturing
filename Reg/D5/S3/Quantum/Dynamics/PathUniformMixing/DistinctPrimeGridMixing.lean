import D5.S3.Quantum.Dynamics.PathUniformMixing.DistinctPrimeGridMixing
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The normalization of native Cartesian mixing for distinct odd prime path denominators. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.DistinctPrimeGridMixing

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing
open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.DistinctPrimeGridMixing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout
open LeanInformationAudit NormedSpace SimpleGraph
open scoped BigOperators

noncomputable section

private abbrev normalization : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization normalization :=
  realize normalization (fun _ _ n => 1 / n) (fun e => nomatch e)

private def rejected : Realization normalization :=
  realize normalization (fun _ _ _ => -1) (fun e => nomatch e)

open scoped Classical in
private abbrev arena : Arena where
  signature := normalization
  Law R := ∀ {p q : ℕ}, p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
    let N := p - 1
    let M := q - 1
    ∃ (m : ℕ) (t w : Fin m → ℝ),
      1 ≤ m ∧ m ≤ (1 + N ^ 2 / 4) * (1 + M ^ 2 / 4) ∧
      Function.Injective t ∧ (∀ a, 0 < t a) ∧ (∀ a, 0 < w a) ∧ (∑ a, w a) = 1 ∧
      (∀ (r s : Fin N) (c d : Fin M),
        (∑ a, w a * (Real.cos ((eigenvalue r - eigenvalue s) * t a) *
          Real.cos ((eigenvalue c - eigenvalue d) * t a))) = targetMoment r s * targetMoment c d) ∧
      (∀ u v : Fin N × Fin M,
        (∑ a, w a * Complex.normSq (exp (((t a : ℂ) * Complex.I) •
          (pathGraph N □ pathGraph M).adjMatrix ℂ) u v)) =
          R.readout () () ((N : ℝ) * M))

private theorem rejected_fails : ¬ arena.Law rejected := by
  classical
  intro h
  obtain ⟨m, t, w, _, _, _, _, hw, _, _, hentry⟩ :=
    h (p := 5) (q := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  let u : Fin 4 × Fin 6 := (0, 0)
  have hu := hentry u u
  let sum := ∑ a : Fin m, w a * Complex.normSq (exp (((t a : ℂ) * Complex.I) •
    (pathGraph 4 □ pathGraph 6).adjMatrix ℂ) u u)
  change sum = -1 at hu
  have hnonneg : 0 ≤ sum :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a).le (Complex.normSq_nonneg _)
  linarith

def normalizationFamily :
    Registration arena (type_of% @distinct_odd_prime_native_uniform_mixing) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@distinct_odd_prime_native_uniform_mixing, rejected, rejected_fails⟩
  sensitivity := sensitivity _ _ _ rejected_fails
  dependence := by
    intro _
    refine ⟨(), 24, 40, ?_⟩
    change (1 : ℝ) / 24 ≠ 1 / 40
    norm_num

def normalizationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@distinct_odd_prime_native_uniform_mixing) (Realization normalization) Unit Unit where
  unitName := Lean.Name.str ``distinct_odd_prime_native_uniform_mixing "__information_unit"
  realizationName := ``normalizationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨normalizationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normalization (fun _ _ n => 1 / n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.DistinctPrimeGridMixing
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "body", "arg", "body", "arg", "arg", "arg",
        "arg", "arg", "arg", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.DistinctPrimeGridMixing
