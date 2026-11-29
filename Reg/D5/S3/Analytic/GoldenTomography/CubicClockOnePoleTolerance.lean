import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Analytic.GoldenTomography.CubicClockOnePoleTolerance
import Mathlib.Tactic.NormNum

/-! At fixed first two moments, the fitted pole changes with the third moment. -/

set_option autoImplicit false

namespace Reg.D5.S3.Analytic.GoldenTomography.CubicClockOnePoleTolerance

open _root_.D5.S3.Analytic.GoldenTomography.CubicClockOnePoleTolerance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

private abbrev signature : Signature.{u+1,u,0,u,0} where
  Params := Σ K : Type u, Σ _ : Field K, K × K
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p m₂ => letI := p.2.1; (p.2.2.2 - m₂) / (p.2.2.1 - p.2.2.2))
    (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.2.1; (0 : p.1)) (fun e => nomatch e)

private abbrev arena : Arena.{u+1,u,0,u,0} where
  signature := signature
  Law R := ∀ {K : Type u} [field : Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m₀ m₁ m₂ t w ε : K} (_hd : 0 < m₀ - m₁) (_hh : 0 < m₀ - 2 * m₁ + m₂)
    (_he : 0 < m₀ - m₂),
    (-1 < t ∧ t < 1 ∧ 0 < w ∧ w * (1 - t) = m₀ - m₁ ∧ w * t * (1 - t) = m₁ - m₂ ∧
      |(m₀ + m₁ + m₂) - w * (1 + t + t ^ 2)| ≤ ε) ↔
    t = R.readout () ⟨K, field, m₀, m₁⟩ m₂ ∧
      w = (m₀ - m₁) ^ 2 / (m₀ - 2 * m₁ + m₂) ∧
      |3 * (m₀ * m₂ - m₁ ^ 2) / (m₀ - 2 * m₁ + m₂)| ≤ ε

private instance liftedOrder : IsStrictOrderedRing (ULift.{u} ℚ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl) Iff.rfl Iff.rfl

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro hlaw
  let K := ULift.{u} ℚ
  have he := (hlaw (K := K) (m₀ := 3) (m₁ := 1) (m₂ := 0) (t := 1 / 2)
    (w := 4) (ε := 3) (by decide) (by decide) (by decide)).mp (by decide)
  exact (by decide : (1 / 2 : K) ≠ 0) he.1

private theorem sensitivity : Sensitivity arena.{u} actual.{u} := by
  constructor
  · intro role
    refine ⟨rejected, ?_, ?_, rejected_law⟩
    · intro other different
      exact (different (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro role
  cases role
  let K := ULift.{u} ℚ
  exact ⟨⟨K, inferInstance, 3, 1⟩, 0, 1, by decide⟩

def family : Registration arena.{u} (type_of% @cubic_clock_one_pole_tolerance.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cubic_clock_one_pole_tolerance.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity
  dependence := dependence

def audit : Contract.Registration.{u+1,0,1,0,0,0,u+1,u,0,u,0,0}
    (@cubic_clock_one_pole_tolerance.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Analytic.GoldenTomography.CubicClockOnePoleTolerance.cubic_clock_one_pole_tolerance.__information_unit
  realizationName := `Reg.D5.S3.Analytic.GoldenTomography.CubicClockOnePoleTolerance.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p m₂ => letI := p.2.1; (p.2.2.2 - m₂) / (p.2.2.1 - p.2.2.2))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.GoldenTomography.CubicClockOnePoleTolerance
    definition := none
    coordinates := #[0, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.GoldenTomography.CubicClockOnePoleTolerance
