import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction
import Reg.Support.SingleDependentReadout

/-! Source-bound four-slot registrations for the universal balanced even Fock attenuator
vacuum-majorization obstruction. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit
open scoped InnerProductSpace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.QuantumChannels.FockAttenuator
open _root_.D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedHalfCap
open _root_.D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

namespace Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction

private abbrev scalarSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actualEq : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e)

private def actualLe : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def actualLt : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x < y) (fun e => nomatch e)

private def rejectedFalse : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependenceEq : ObservationalDependence scalarSignature actualEq := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h0 := congrFun h 0
  norm_num [actualEq, realize] at h0

private theorem dependenceLe : ObservationalDependence scalarSignature actualLe := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have h1 : (1 : ℝ) ≤ 0 := Eq.mp (congrFun h 0) h0
  exact (not_le_of_gt zero_lt_one) h1

private theorem dependenceLt : ObservationalDependence scalarSignature actualLt := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h0 : (0 : ℝ) < 1 := zero_lt_one
  have h1 : (1 : ℝ) < 1 := Eq.mp (congrFun h 1) h0
  exact lt_irrefl _ h1

namespace InputNorm

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := R.readout () () ‖obstructionInput‖ 1

private theorem rejectedLaw : ¬ arena.Law rejectedFalse := fun h => h

def family : Registration arena (type_of% @obstructionInput_norm) where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@obstructionInput_norm, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@obstructionInput_norm) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction.obstructionInput_norm.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction.InputNorm.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InputNorm

namespace ProbeOrthonormal

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ {k : ℕ}, 1 ≤ k →
    R.readout () () ‖probeOne k‖ 1 ∧ ‖probeTwo k‖ = 1 ∧ ⟪probeOne k, probeTwo k⟫_ℂ = 0

private theorem rejectedLaw : ¬ arena.Law rejectedFalse := fun h => (h (k := 1) le_rfl).1

def family : Registration arena (type_of% @probe_orthonormal) where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@probe_orthonormal, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@probe_orthonormal) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction.probe_orthonormal.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction.ProbeOrthonormal.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProbeOrthonormal

namespace VacuumKyFan2

private def observedLaw (R : Realization scalarSignature) : Prop :=
  ∀ {k : ℕ}, 1 ≤ k →
    ∀ (u₁ u₂ : Bargmann.Fock), ‖u₁‖ = 1 → ‖u₂‖ = 1 → ⟪u₁, u₂⟫_ℂ = 0 →
    let b : ℝ := ((2 * k).choose k : ℝ) / 2 ^ (2 * k)
    let r : ℝ := (k : ℝ) / ((k : ℝ) + 1)
    let Avac := Attenuator.attenuatorOperator (1 / 2) balanced
      (Bargmann.pointMassEnvironment (2 * k)) (Attenuator.fockDensity 0)
    R.readout () () ((⟪u₁, Avac u₁⟫_ℂ).re + (⟪u₂, Avac u₂⟫_ℂ).re) (b * (1 + r))

private abbrev arena : Arena := ⟨scalarSignature, observedLaw⟩

private def statement : Prop := type_of% @balanced_even_vacuum_kyfan2_le

private theorem rejectedLaw : ¬ arena.Law rejectedFalse := by
  intro h
  have ho := probe_orthonormal (k := 1) le_rfl
  exact h (k := 1) le_rfl (probeOne 1) (probeTwo 1) ho.1 ho.2.1 ho.2.2

def family : Registration arena statement where
  actual := actualLe
  bridge := Iff.rfl
  variation := ⟨@balanced_even_vacuum_kyfan2_le, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualLe rejectedFalse rejectedLaw
  dependence := dependenceLe

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@balanced_even_vacuum_kyfan2_le) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction.balanced_even_vacuum_kyfan2_le.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction.VacuumKyFan2.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end VacuumKyFan2

namespace ObstructionKyFan2

private def observedLaw (R : Realization scalarSignature) : Prop :=
  ∀ {k : ℕ}, 1 ≤ k →
    let b : ℝ := ((2 * k).choose k : ℝ) / 2 ^ (2 * k)
    let r : ℝ := (k : ℝ) / ((k : ℝ) + 1)
    let Aout := Attenuator.attenuatorOperator (1 / 2) balanced
      (Bargmann.pointMassEnvironment (2 * k))
      (Attenuator.pureDensity obstructionInput obstructionInput_norm)
    R.readout () () (b * (1 + r) + b / 40)
      ((⟪probeOne k, Aout (probeOne k)⟫_ℂ).re + (⟪probeTwo k, Aout (probeTwo k)⟫_ℂ).re)

private abbrev arena : Arena := ⟨scalarSignature, observedLaw⟩

private def statement : Prop := type_of% @balanced_even_obstruction_kyfan2_gt

private theorem rejectedLaw : ¬ arena.Law rejectedFalse := fun h => h (k := 1) le_rfl

def family : Registration arena statement where
  actual := actualLe
  bridge := Iff.rfl
  variation := ⟨@balanced_even_obstruction_kyfan2_gt, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualLe rejectedFalse rejectedLaw
  dependence := dependenceLe

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@balanced_even_obstruction_kyfan2_gt) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction.balanced_even_obstruction_kyfan2_gt.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction.ObstructionKyFan2.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ObstructionKyFan2

namespace StrictSeparation

private def observedLaw (R : Realization scalarSignature) : Prop :=
  ∀ {k : ℕ}, 1 ≤ k →
    ∀ (u₁ u₂ : Bargmann.Fock), ‖u₁‖ = 1 → ‖u₂‖ = 1 → ⟪u₁, u₂⟫_ℂ = 0 →
    let Avac := Attenuator.attenuatorOperator (1 / 2) balanced
      (Bargmann.pointMassEnvironment (2 * k)) (Attenuator.fockDensity 0)
    let Aout := Attenuator.attenuatorOperator (1 / 2) balanced
      (Bargmann.pointMassEnvironment (2 * k))
      (Attenuator.pureDensity obstructionInput obstructionInput_norm)
    R.readout () () ((⟪u₁, Avac u₁⟫_ℂ).re + (⟪u₂, Avac u₂⟫_ℂ).re)
      ((⟪probeOne k, Aout (probeOne k)⟫_ℂ).re + (⟪probeTwo k, Aout (probeTwo k)⟫_ℂ).re)

private abbrev arena : Arena := ⟨scalarSignature, observedLaw⟩

private def statement : Prop := type_of% @balanced_even_strict_kyfan2_separation

private theorem rejectedLaw : ¬ arena.Law rejectedFalse := by
  intro h
  have ho := probe_orthonormal (k := 1) le_rfl
  exact h (k := 1) le_rfl (probeOne 1) (probeTwo 1) ho.1 ho.2.1 ho.2.2

def family : Registration arena statement where
  actual := actualLt
  bridge := Iff.rfl
  variation := ⟨@balanced_even_strict_kyfan2_separation, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualLt rejectedFalse rejectedLaw
  dependence := dependenceLt

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@balanced_even_strict_kyfan2_separation) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction.balanced_even_strict_kyfan2_separation.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction.StrictSeparation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x < y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end StrictSeparation

end Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction
