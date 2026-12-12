import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthTail
import Reg.Support.SingleDependentReadout

/-! Escape registrations for the root-profile orbit count and mixture moment. -/

open Set MeasureTheory LeanInformationAudit
open _root_.D5.S3.Topology.Measures.SphericalFourthTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators

namespace Reg.D5.S3.Topology.Measures.SphericalFourthTail

noncomputable section

abbrev CountParameters := Σ _ : ℕ, ℝ

abbrev countSignature := _root_.Reg.Support.SingleDependentReadout.signature
  CountParameters (fun p => Fin p.1 → ℝ) (fun _ => ℕ)

def countConstantTwo : Realization countSignature :=
  realize countSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem oneSimplex : simplex (fun _ : Fin 1 => (1 : ℝ)) := by
  exact ⟨fun _ => zero_le_one, by simp⟩

abbrev orbitCountArena : Arena where
  signature := countSignature
  Law R := ∀ {d : ℕ} {y : Fin d → ℝ}, simplex y → ∀ t : ℝ,
    SphereLaw (orbit (rootProfile y)) ∧
      ∀ᵐ x ∂orbit (rootProfile y), R.readout () ⟨d, t⟩ x = (counted t y).card

def orbitCountActual : Realization countSignature :=
  realize countSignature (fun _ p x => (counted p.2 (squared x)).card) (fun e => nomatch e)

private theorem orbitCountDependence : ObservationalDependence countSignature orbitCountActual := by
  intro role
  refine ⟨⟨1, 1⟩, fun _ => 0, fun _ => 1, ?_⟩
  change (counted 1 (squared (fun _ : Fin 1 => (0 : ℝ)))).card ≠
    (counted 1 (squared (fun _ : Fin 1 => (1 : ℝ)))).card
  norm_num [squared, counted]

private theorem orbitCountTwo_fails : ¬ orbitCountArena.Law countConstantTwo := by
  intro bad
  have h₁ := orbit_root_count oneSimplex 1
  have h₂ := bad oneSimplex 1
  let := h₁.1.probability
  obtain ⟨x, hx₁, hx₂⟩ := (h₁.2.and h₂.2).exists
  change 2 = (counted 1 (fun _ : Fin 1 => (1 : ℝ))).card at hx₂
  have hy : (counted 1 (fun _ : Fin 1 => (1 : ℝ))).card = 1 := by simp [counted]
  simp [hy] at hx₂

abbrev energySignature := _root_.Reg.Support.SingleDependentReadout.signature
  ℕ (fun d => Fin d → ℝ) (fun _ => ℝ)

def energyActual : Realization energySignature :=
  realize energySignature (fun _ _ y => energy y) (fun e => nomatch e)

def energyConstantZero : Realization energySignature :=
  realize energySignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev orbitMomentArena : Arena where
  signature := energySignature
  Law R := ∀ {d : ℕ} {a b : Fin d → ℝ} {w : ℝ}, simplex a → simplex b → w ∈ Icc (0 : ℝ) 1 →
    let μ := orbitMix (rootProfile a) (rootProfile b) w
    SphereLaw μ ∧ SignInvariant μ ∧
      (∫ x, fourthSum x ∂μ) = (1-w)*energy a+w*R.readout () d b

private theorem orbitMomentZero_fails : ¬ orbitMomentArena.Law energyConstantZero := by
  intro bad
  have hw : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ := (orbitMix_root_moment oneSimplex oneSimplex hw).2.2
  have h₂ := (bad oneSimplex oneSimplex hw).2.2
  change (∫ x, fourthSum x ∂orbitMix (rootProfile (fun _ : Fin 1 => 1))
    (rootProfile (fun _ : Fin 1 => 1)) 1) =
      (1 - 1) * energy (fun _ : Fin 1 => 1) + 1 * 0 at h₂
  rw [h₂] at h₁
  norm_num [energy] at h₁

private theorem energyDependence : ObservationalDependence energySignature energyActual := by
  intro role
  refine ⟨1, fun _ => 0, fun _ => 1, ?_⟩
  change energy (fun _ : Fin 1 => 0) ≠ energy (fun _ : Fin 1 => 1)
  norm_num [energy]

def orbitCountFamily : Registration orbitCountArena (type_of% @orbit_root_count) where
  actual := orbitCountActual
  bridge := Iff.rfl
  variation := ⟨@orbit_root_count, countConstantTwo, orbitCountTwo_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity orbitCountArena.Law
    orbitCountActual countConstantTwo orbitCountTwo_fails
  dependence := orbitCountDependence

def orbitCountAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@orbit_root_count) (Realization countSignature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.orbit_root_count "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.orbitCountFamily
  realizationSource := none
  generated := false
  arena := .source ⟨orbitCountArena⟩
  objectArena := .source ⟨orbitCountArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source orbitCountArena ⟨orbitCountFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ p x => (counted p.2 (squared x)).card)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def orbitMomentFamily : Registration orbitMomentArena (type_of% @orbitMix_root_moment) where
  actual := energyActual
  bridge := Iff.rfl
  variation := ⟨@orbitMix_root_moment, energyConstantZero, orbitMomentZero_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity orbitMomentArena.Law energyActual
    energyConstantZero orbitMomentZero_fails
  dependence := energyDependence

def orbitMomentAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@orbitMix_root_moment) (Realization energySignature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.orbitMix_root_moment "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.orbitMomentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨orbitMomentArena⟩
  objectArena := .source ⟨orbitMomentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source orbitMomentArena ⟨orbitMomentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize energySignature (fun _ _ y => energy y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Topology.Measures.SphericalFourthTail
