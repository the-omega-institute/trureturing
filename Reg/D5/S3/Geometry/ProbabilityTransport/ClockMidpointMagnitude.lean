import D5.S3.Geometry.ProbabilityTransport.ClockMidpointMagnitude
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Geometry.ProbabilityTransport.ClockMidpointMagnitude

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport
open ClockMidpointMagnitude ClockOffsetMidpoint ClockOffsetSeparation
open FiniteRateDelayStability (activation)
open Filter LeanInformationAudit
open scoped Topology

noncomputable section

abbrev profileSignature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization profileSignature :=
  realize profileSignature (fun _ _ d => midpointToleranceFactor d) (fun e => nomatch e)

def rejected : Realization profileSignature :=
  realize profileSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence profileSignature actual := by
  intro role
  refine ⟨(), 0, 1/1000, ?_⟩
  change midpointToleranceFactor 0 ≠ midpointToleranceFactor (1/1000)
  have h := (midpoint_tolerance_factor_bounds (d := 1/1000) (by norm_num) le_rfl).1
  have hz : midpointToleranceFactor 0 = 0 := by simp [midpointToleranceFactor]
  rw [hz]
  norm_num at h
  linarith

abbrev fittingArena : Arena where
  signature := profileSignature
  Law R := ∀ {n : ℕ} (rate : Fin (n + 1) → ℝ) (b : ℝ),
    0 < b → 0 < rate 0 → (∀ j ≠ 0, 4 * b ≤ activation rate j - activation rate 0) →
    let J := Real.log 2 / Real.sqrt 2
    let d := rate 0 * b
    let ε := J * R.readout () () d
    (∀ τ : ℝ,
      (∃ u, |u| ≤ b ∧ Fits (firstColumns rate b u) (endpointMidpoint rate b) τ) ↔ ε ≤ τ) ∧
    (d ≤ 1 / 1000 →
      J * ((5 / 21) * d ^ 3) ≤ ε ∧ ε ≤ J * (((101 / 100) ^ 3 / 4) * d ^ 3))

private theorem fitting_rejected : ¬ fittingArena.Law rejected := by
  intro h
  let rate : Fin 1 → ℝ := fun _ => 1
  have hb : 0 < (1 : ℝ) := by norm_num
  have hr : 0 < rate 0 := hb
  have hg (j : Fin 1) (hj : j ≠ 0) :
      4 * (1 : ℝ) ≤ activation rate j - activation rate 0 :=
    (hj (Fin.fin_one_eq_zero j)).elim
  obtain ⟨u, hu, hfit⟩ := ((h rate 1 hb hr hg).1 0).2 (by simp [rejected, realize])
  exact ((endpoint_midpoint_pointwise_only rate 1 hb hr hg).1 u hu).1 hfit

def fittingSource : Registration fittingArena (type_of% @midpoint_fits_iff_rationalized_tolerance) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨midpoint_fits_iff_rationalized_tolerance, rejected, fitting_rejected⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, fitting_rejected⟩,
    fun e => nomatch e⟩
  dependence := dependence

def fittingAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@midpoint_fits_iff_rationalized_tolerance) (Realization profileSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockMidpointMagnitude.fittingUnit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockMidpointMagnitude.fittingSource
  realizationSource := none
  generated := false
  arena := .source ⟨fittingArena⟩
  objectArena := .source ⟨fittingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fittingArena ⟨fittingSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize profileSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ClockMidpointMagnitude
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "value", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev cubicLimitArena : Arena where
  signature := profileSignature
  Law R := Tendsto (fun d => R.readout () () d / d ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (1/4))

private theorem cubicLimit_rejected : ¬ cubicLimitArena.Law rejected := by
  intro h
  simp [rejected, realize] at h

def cubicLimitSource : Registration cubicLimitArena (type_of% @midpoint_tolerance_factor_cubic_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨midpoint_tolerance_factor_cubic_limit, rejected, cubicLimit_rejected⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, cubicLimit_rejected⟩,
    fun e => nomatch e⟩
  dependence := dependence

def cubicLimitAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@midpoint_tolerance_factor_cubic_limit) (Realization profileSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockMidpointMagnitude.cubicLimitUnit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockMidpointMagnitude.cubicLimitSource
  realizationSource := none
  generated := false
  arena := .source ⟨cubicLimitArena⟩
  objectArena := .source ⟨cubicLimitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubicLimitArena ⟨cubicLimitSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize profileSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ClockMidpointMagnitude
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev boundsArena : Arena where
  signature := profileSignature
  Law R := ∀ {d : ℝ}, 0 < d → d ≤ 1/1000 →
    (5/21) * d^3 ≤ R.readout () () d ∧ midpointToleranceFactor d ≤ ((101/100)^3/4) * d^3

private theorem bounds_rejected : ¬ boundsArena.Law rejected := by
  intro h
  have hc := (h (d := 1/1000) (by norm_num) le_rfl).1
  norm_num [rejected, realize] at hc

def boundsSource : Registration boundsArena (type_of% @midpoint_tolerance_factor_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨midpoint_tolerance_factor_bounds, rejected, bounds_rejected⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, bounds_rejected⟩,
    fun e => nomatch e⟩
  dependence := dependence

def boundsAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@midpoint_tolerance_factor_bounds) (Realization profileSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockMidpointMagnitude.boundsUnit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockMidpointMagnitude.boundsSource
  realizationSource := none
  generated := false
  arena := .source ⟨boundsArena⟩
  objectArena := .source ⟨boundsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundsArena ⟨boundsSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize profileSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ClockMidpointMagnitude
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.ClockMidpointMagnitude
