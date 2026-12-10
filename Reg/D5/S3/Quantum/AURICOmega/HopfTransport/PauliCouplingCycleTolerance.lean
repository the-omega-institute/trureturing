import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleTolerance

set_option autoImplicit false
noncomputable section

open Convexity Finset
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber (realizesCyclicRecord)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleTolerance

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleTolerance

abbrev ToleranceParams := Σ _ : Bool, StdSimplex ℝ (Fin 4)

abbrev toleranceSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ToleranceParams (fun _ => Fin 3 → ℝ) (fun _ => ℝ)

def toleranceActual : Realization toleranceSignature :=
  realize toleranceSignature (fun _ _ g => max 0 (-smallestSlack g) / 3) (fun e => nomatch e)

def toleranceRejected : Realization toleranceSignature :=
  realize toleranceSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev toleranceArena : Arena where
  signature := toleranceSignature
  Law model := ∀ (rev : Bool) (p : StdSimplex ℝ (Fin 4)) (_ : ∀ i, p.weights i = 1 / 4)
      (g : Fin 3 → ℝ) (_ : ∀ k, |g k| ≤ 1),
    let tolerance := model.readout () ⟨rev, p⟩ g
    IsLeast {e : ℝ | ∃ h table,
      realizesCyclicRecord rev p.weights p.weights p.weights h table ∧
        ∀ k, |h k - g k| ≤ e} tolerance ∧
    (g = ![1, 1, -1] → tolerance = 2 / 3 ∧
      ∃ table, realizesCyclicRecord rev p.weights p.weights p.weights ![1 / 3, 1 / 3, -1 / 3] table)

private def uniformLaw : StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm (fun _ => 1 / 4)
  nonneg := fun _ => by norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    norm_num [Fin.sum_univ_four]

private theorem uniform_weight (i : Fin 4) : uniformLaw.weights i = 1 / 4 := rfl

private theorem extreme_admissible (k : Fin 3) : |(![1, 1, -1] : Fin 3 → ℝ) k| ≤ 1 := by
  fin_cases k <;> norm_num

private theorem tolerance_at_zero :
    toleranceActual.readout () ⟨false, uniformLaw⟩ 0 = 0 := by
  have hslack : 0 ≤ smallestSlack (0 : Fin 3 → ℝ) := by
    unfold smallestSlack
    apply le_min'
    intro x hx
    obtain ⟨s, _, rfl⟩ := mem_image.mp hx
    change 0 ≤ 1 + ∑ k : Fin 3, (_ : ℝ) * (0 : ℝ)
    simp
  change max 0 (-smallestSlack (0 : Fin 3 → ℝ)) / 3 = 0
  rw [max_eq_left (neg_nonpos.mpr hslack), zero_div]

private theorem tolerance_at_extreme :
    toleranceActual.readout () ⟨false, uniformLaw⟩ ![1, 1, -1] = 2 / 3 :=
  ((uniform_cycle_tolerance false uniformLaw uniform_weight ![1, 1, -1] extreme_admissible).2 rfl).1

private theorem toleranceRejectedLaw : ¬ toleranceArena.Law toleranceRejected := by
  intro h
  have he := ((h false uniformLaw uniform_weight ![1, 1, -1] extreme_admissible).2 rfl).1
  change (0 : ℝ) = 2 / 3 at he
  norm_num at he

private theorem toleranceDependence :
    ObservationalDependence toleranceSignature toleranceActual := by
  intro role
  refine ⟨⟨false, uniformLaw⟩, 0, ![1, 1, -1], ?_⟩
  change toleranceActual.readout () ⟨false, uniformLaw⟩ 0 ≠
    toleranceActual.readout () ⟨false, uniformLaw⟩ ![1, 1, -1]
  rw [tolerance_at_zero, tolerance_at_extreme]
  norm_num

def toleranceSource : Registration toleranceArena (type_of% @uniform_cycle_tolerance) where
  actual := toleranceActual
  bridge := Iff.rfl
  variation := ⟨@uniform_cycle_tolerance, toleranceRejected, toleranceRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity toleranceArena.Law
    toleranceActual toleranceRejected toleranceRejectedLaw
  dependence := toleranceDependence

def toleranceRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@uniform_cycle_tolerance) (Realization toleranceSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleTolerance.toleranceUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleTolerance.toleranceSource
  realizationSource := none
  generated := false
  arena := .source ⟨toleranceArena⟩
  objectArena := .source ⟨toleranceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source toleranceArena ⟨toleranceSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize toleranceSignature
    (fun _ _ g => max 0 (-smallestSlack g) / 3) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleTolerance
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleTolerance
