import LeanInformationAuditInterface.Contract.Registration
import D5.S3.StatisticalMechanics.HiddenExcursionDissipation
import Reg.Support.SingleDependentReadout

/-! Source evidence for the hidden entropy-production readout. -/

set_option autoImplicit false

namespace Reg.D5.S3.StatisticalMechanics.HiddenExcursionDissipation

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.StatisticalMechanics.HiddenExcursionDissipation
open _root_.D5.S3.StatisticalMechanics.CrossCorrelationActivityBoundRefutation
  (IsStationaryNetwork activity entropyRate)
open _root_.D5.S3.StatisticalMechanics.MarkovMpembaTripletRefutation (generator)
open scoped Matrix Matrix.Norms.Operator

noncomputable section

private abbrev Rates := Σ _ : ℝ, Σ _ : ℝ, ℝ

abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Rates (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ r θ => entropyRate (familyRates r.1 r.2.1 r.2.2 θ) liftedMass)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law S := ∀ {c d κ : ℝ}, 0 < c → 0 < d → 0 < κ →
    projection *ᵥ liftedMass = coarseMass ∧
    (∀ θ : ℝ, 0 ≤ θ →
      IsStationaryNetwork (familyRates c d κ θ) liftedMass ∧
      activity (familyRates c d κ θ) liftedMass = c + d + κ / 3 ∧
      Real.log ((familyRates c d κ θ 2 1 / familyRates c d κ θ 1 2) *
        (familyRates c d κ θ 3 2 / familyRates c d κ θ 2 3) *
        (familyRates c d κ θ 1 3 / familyRates c d κ θ 3 1)) = 3 * θ ∧
      (∀ t : ℝ, projection * NormedSpace.exp (t • generator (familyRates c d κ θ)) =
        NormedSpace.exp (t • generator (coarseRates c d)) * projection)) ∧
    (fun θ => S.readout () ⟨c, ⟨d, κ⟩⟩ θ) '' Set.Ici (0 : ℝ) =
      Set.Ici (entropyRate (coarseRates c d) coarseMass)

private theorem rejected_not_law : ¬ arena.Law rejected := by
  intro h
  have hr := (h (c := 1) (d := 1) (κ := 1) zero_lt_one zero_lt_one zero_lt_one).2.2
  let q := entropyRate (coarseRates 1 1) coarseMass
  have hq : |q| + 1 ∈ Set.Ici q := by
    exact (le_abs_self q).trans (le_add_of_nonneg_right zero_le_one)
  rw [← hr] at hq
  obtain ⟨θ, _, hθ⟩ := hq
  change 0 = |q| + 1 at hθ
  linarith [abs_nonneg q]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  let q := entropyRate (coarseRates 1 1) coarseMass
  have hr := (fixed_observer_and_activity (c := 1) (d := 1) (κ := 1)
    zero_lt_one zero_lt_one zero_lt_one).2.2
  have hq : q ∈ Set.Ici q := Set.mem_Ici.mpr le_rfl
  have hq' : q + 1 ∈ Set.Ici q := Set.mem_Ici.mpr (le_add_of_nonneg_right zero_le_one)
  rw [← hr] at hq hq'
  obtain ⟨x, _, hx⟩ := hq
  obtain ⟨y, _, hy⟩ := hq'
  refine ⟨⟨1, ⟨1, 1⟩⟩, x, y, ?_⟩
  change entropyRate (familyRates 1 1 1 x) liftedMass ≠
    entropyRate (familyRates 1 1 1 y) liftedMass
  intro heq
  change entropyRate (familyRates 1 1 1 x) liftedMass = q at hx
  change entropyRate (familyRates 1 1 1 y) liftedMass = q + 1 at hy
  linarith

def family : Registration arena (type_of% @fixed_observer_and_activity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_observer_and_activity, rejected, rejected_not_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_not_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_observer_and_activity) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.HiddenExcursionDissipation.mainUnit
  realizationName := `Reg.D5.S3.StatisticalMechanics.HiddenExcursionDissipation.family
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
    (fun _ r θ => entropyRate (familyRates r.1 r.2.1 r.2.2 θ) liftedMass) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.HiddenExcursionDissipation
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg",
        "fn", "arg", "fn", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.StatisticalMechanics.HiddenExcursionDissipation
