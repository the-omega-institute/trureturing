import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.PendantTheta.RootLimits
import Reg.Support.SingleDependentReadout

/-! Observe the squared shifted modulus and the evaluation at successive indices. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.PendantTheta.RootLimits

open _root_.D5.S3.Combinatorics.Graph.PendantTheta.RootLimits
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter
open scoped Topology

noncomputable section

abbrev modulusSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

def modulusActual : Realization modulusSignature :=
  realize modulusSignature (fun _ _ z => ‖1 + z‖ ^ 2) (fun e => nomatch e)

private def modulusRejected : Realization modulusSignature :=
  realize modulusSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem modulusDependence : ObservationalDependence modulusSignature modulusActual := by
  intro role
  cases role
  refine ⟨(), -1, 0, ?_⟩
  change ‖1 + (-1 : ℂ)‖ ^ 2 ≠ ‖1 + (0 : ℂ)‖ ^ 2
  simp

private theorem zeroOutsideRejectedLocus :
    ¬ ((0 : ℂ) = -1 ∨ modulusRejected.readout () () 0 = ‖1 + 2 * (0 : ℂ)‖) := by
  simp [modulusRejected, realize]

private theorem zeroRoot (n : ℕ) : rootValue n 0 = 0 := by
  simp [rootValue]

abbrev rootArena : Arena where
  signature := modulusSignature
  Law R := ∀ {n : ℕ}, 0 < n → ∀ {z : ℂ}, rootValue n z = 0 →
    z = -1 ∨ R.readout () () z = ‖1 + 2 * z‖

private theorem rootRejected : ¬ rootArena.Law modulusRejected := by
  intro h
  exact zeroOutsideRejectedLocus (h (n := 1) (by decide) (zeroRoot 1))

def rootFamily : Registration rootArena (type_of% @root_mem_locus) where
  actual := modulusActual
  bridge := Iff.rfl
  variation := ⟨root_mem_locus, modulusRejected, rootRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity rootArena.Law modulusActual
    modulusRejected rootRejected
  dependence := modulusDependence

def rootRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@root_mem_locus) (Realization modulusSignature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.PendantTheta.RootLimits.root_mem_locus.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PendantTheta.RootLimits.rootFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rootArena⟩
  objectArena := .source ⟨rootArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source rootArena ⟨rootFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize modulusSignature (fun _ _ z => ‖1 + z‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PendantTheta.RootLimits
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev limitArena : Arena where
  signature := modulusSignature
  Law R := ∀ {z : ℂ} {indices : ℕ → ℕ} {roots : ℕ → ℂ},
    (∀ k, 0 < indices k) → (∀ k, rootValue (indices k) (roots k) = 0) →
    Tendsto roots atTop (𝓝 z) →
    z = -1 ∨ R.readout () () z = ‖1 + 2 * z‖

private theorem limitRejected : ¬ limitArena.Law modulusRejected := by
  intro h
  exact zeroOutsideRejectedLocus (h (indices := fun _ => 1) (roots := fun _ => 0)
    (fun _ => by decide) (fun _ => zeroRoot 1) tendsto_const_nhds)

def limitFamily : Registration limitArena (type_of% @limit_mem_locus) where
  actual := modulusActual
  bridge := Iff.rfl
  variation := ⟨limit_mem_locus, modulusRejected, limitRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity limitArena.Law modulusActual
    modulusRejected limitRejected
  dependence := modulusDependence

def limitRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@limit_mem_locus) (Realization modulusSignature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.PendantTheta.RootLimits.limit_mem_locus.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PendantTheta.RootLimits.limitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source limitArena ⟨limitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize modulusSignature (fun _ _ z => ‖1 + z‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PendantTheta.RootLimits
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev sequenceSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℂ) (fun _ => ℂ)

def sequenceActual : Realization sequenceSignature :=
  realize sequenceSignature (fun _ k => rootValue (k + 1)) (fun e => nomatch e)

private def sequenceRejected : Realization sequenceSignature :=
  realize sequenceSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev sequenceArena : Arena where
  signature := sequenceSignature
  Law R := ∀ {z : ℂ}, ‖1 + z‖ ^ 2 = ‖1 + 2 * z‖ →
    ∃ roots : ℕ → ℂ, (∀ k, R.readout () k (roots k) = 0) ∧ Tendsto roots atTop (𝓝 z)

private theorem sequenceRejection : ¬ sequenceArena.Law sequenceRejected := by
  intro h
  obtain ⟨roots, hroot, _⟩ := h (z := 0) (by simp)
  exact one_ne_zero (hroot 0)

def sequenceFamily : Registration sequenceArena (type_of% @locus_root_sequence) where
  actual := sequenceActual
  bridge := Iff.rfl
  variation := ⟨locus_root_sequence, sequenceRejected, sequenceRejection⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity sequenceArena.Law sequenceActual
    sequenceRejected sequenceRejection
  dependence := by
    intro role
    cases role
    refine ⟨0, 0, 1, ?_⟩
    change rootValue (0 + 1) 0 ≠ rootValue (0 + 1) 1
    rw [zeroRoot]
    norm_num [rootValue]

def sequenceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@locus_root_sequence) (Realization sequenceSignature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.PendantTheta.RootLimits.locus_root_sequence.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PendantTheta.RootLimits.sequenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sequenceArena⟩
  objectArena := .source ⟨sequenceArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source sequenceArena ⟨sequenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sequenceSignature (fun _ k => rootValue (k + 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PendantTheta.RootLimits
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev limitsArena : Arena where
  signature := modulusSignature
  Law R := ∀ z : ℂ,
    (∃ (indices : ℕ → ℕ) (roots : ℕ → ℂ), StrictMono indices ∧
      (∀ k, 0 < indices k) ∧ (∀ k, rootValue (indices k) (roots k) = 0) ∧
      Tendsto roots atTop (𝓝 z)) ↔
    z = -1 ∨ R.readout () () z = ‖1 + 2 * z‖

private theorem limitsRejected : ¬ limitsArena.Law modulusRejected := by
  intro h
  have hmono : StrictMono (fun k : ℕ => k + 1) := fun _ _ hlt => Nat.add_lt_add_right hlt 1
  exact zeroOutsideRejectedLocus ((h 0).mp ⟨fun k => k + 1, fun _ => 0, hmono,
    fun k => Nat.succ_pos k, fun k => zeroRoot (k + 1), tendsto_const_nhds⟩)

def limitsFamily : Registration limitsArena (type_of% root_limits_iff) where
  actual := modulusActual
  bridge := Iff.rfl
  variation := ⟨root_limits_iff, modulusRejected, limitsRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity limitsArena.Law modulusActual
    modulusRejected limitsRejected
  dependence := modulusDependence

def limitsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    root_limits_iff (Realization modulusSignature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.PendantTheta.RootLimits.root_limits_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PendantTheta.RootLimits.limitsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitsArena⟩
  objectArena := .source ⟨limitsArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source limitsArena ⟨limitsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize modulusSignature (fun _ _ z => ‖1 + z‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PendantTheta.RootLimits
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.PendantTheta.RootLimits
