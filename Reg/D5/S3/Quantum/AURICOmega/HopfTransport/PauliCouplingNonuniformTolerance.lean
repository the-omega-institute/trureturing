import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleTolerance
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNonuniformTolerance

set_option autoImplicit false
noncomputable section

open Convexity Finset
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber (realizesCyclicRecord)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleTolerance
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNonuniformTolerance

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNonuniformTolerance

private abbrev Law := StdSimplex ℝ (Fin 4)

abbrev RadiusParams := Σ _ : Bool, Σ _ : Law, Σ _ : Law, Law

abbrev radiusSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature RadiusParams (fun _ => Fin 3 → ℝ) (fun _ => ℝ)

def radiusActual : Realization radiusSignature :=
  realize radiusSignature (fun _ p g => calibrationRadius p.1 p.2.1 p.2.2.1 p.2.2.2 g)
    (fun e => nomatch e)

def radiusRejected : Realization radiusSignature :=
  realize radiusSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev radiusArena : Arena where
  signature := radiusSignature
  Law model := ∀ (rev : Bool) (p r q : Law) (g : Fin 3 → ℝ)
      (_ : ∃ h table, realizesCyclicRecord rev p.weights r.weights q.weights h table),
    IsLeast {e : ℝ | ∃ h table, realizesCyclicRecord rev p.weights r.weights q.weights h table ∧
      ∀ k, |h k - g k| ≤ e} (model.readout () ⟨rev, p, r, q⟩ g)

private def uniformLaw : Law where
  weights := Finsupp.equivFunOnFinite.symm (fun _ => 1 / 4)
  nonneg := fun _ => by norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    norm_num [Fin.sum_univ_four]

private def extreme : Fin 3 → ℝ := ![1, 1, -1]

private def corrected : Fin 3 → ℝ := ![1 / 3, 1 / 3, -1 / 3]

private theorem uniformExtreme :
    (IsLeast {e : ℝ | ∃ h table, realizesCyclicRecord false uniformLaw.weights uniformLaw.weights
      uniformLaw.weights h table ∧ ∀ k, |h k - extreme k| ≤ e} (2 / 3)) ∧
    (∃ table, realizesCyclicRecord false uniformLaw.weights uniformLaw.weights
      uniformLaw.weights corrected table) := by
  obtain ⟨least, equality⟩ := uniform_cycle_tolerance false uniformLaw (fun _ => rfl) extreme
    (fun k => by fin_cases k <;> norm_num [extreme])
  obtain ⟨radius, table⟩ := equality rfl
  exact ⟨radius ▸ least, table⟩

private theorem feasible :
    ∃ h table, realizesCyclicRecord false uniformLaw.weights uniformLaw.weights uniformLaw.weights
      h table := by
  obtain ⟨table, ht⟩ := uniformExtreme.2
  exact ⟨corrected, table, ht⟩

private theorem radius_at_extreme :
    calibrationRadius false uniformLaw uniformLaw uniformLaw extreme = 2 / 3 :=
  (sharp_nonuniform_cyclic_tolerance false uniformLaw uniformLaw uniformLaw extreme feasible).unique
    uniformExtreme.1

private theorem radius_at_corrected :
    calibrationRadius false uniformLaw uniformLaw uniformLaw corrected = 0 := by
  apply (sharp_nonuniform_cyclic_tolerance false uniformLaw uniformLaw uniformLaw corrected
    feasible).unique
  constructor
  · obtain ⟨table, ht⟩ := uniformExtreme.2
    exact ⟨corrected, table, ht, fun k => by simp⟩
  · rintro e ⟨h, table, _, hg⟩
    exact (abs_nonneg (h 0 - corrected 0)).trans (hg 0)

private theorem radiusRejectedLaw : ¬ radiusArena.Law radiusRejected := by
  intro h
  have hz := (h false uniformLaw uniformLaw uniformLaw extreme feasible).unique uniformExtreme.1
  change (0 : ℝ) = 2 / 3 at hz
  norm_num at hz

private theorem radiusDependence : ObservationalDependence radiusSignature radiusActual := by
  intro role
  refine ⟨⟨false, uniformLaw, uniformLaw, uniformLaw⟩, corrected, extreme, ?_⟩
  change calibrationRadius false uniformLaw uniformLaw uniformLaw corrected ≠
    calibrationRadius false uniformLaw uniformLaw uniformLaw extreme
  rw [radius_at_corrected, radius_at_extreme]
  norm_num

def radiusSource : Registration radiusArena (type_of% @sharp_nonuniform_cyclic_tolerance) where
  actual := radiusActual
  bridge := Iff.rfl
  variation := ⟨@sharp_nonuniform_cyclic_tolerance, radiusRejected, radiusRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity radiusArena.Law
    radiusActual radiusRejected radiusRejectedLaw
  dependence := radiusDependence

def radiusRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sharp_nonuniform_cyclic_tolerance) (Realization radiusSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNonuniformTolerance.radiusUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNonuniformTolerance.radiusSource
  realizationSource := none
  generated := false
  arena := .source ⟨radiusArena⟩
  objectArena := .source ⟨radiusArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source radiusArena ⟨radiusSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize radiusSignature
    (fun _ p g => calibrationRadius p.1 p.2.1 p.2.2.1 p.2.2.2 g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNonuniformTolerance
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNonuniformTolerance
