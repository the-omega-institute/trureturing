import LeanInformationAuditInterface.Contract.Registration
import D5.S3.ArithSums.HannaFloorPrefixEstimates
import Mathlib.Analysis.Complex.ExponentialBounds
import Reg.Support.SingleDependentReadout

/-! # Observation of the floor prefix estimates -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.ArithSums.HannaA075885FloorGrowth
open _root_.D5.S3.ArithSums.HannaFloorPrefixEstimates
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Finset Filter Topology
open scoped Asymptotics BigOperators

namespace Reg.D5.S3.ArithSums.HannaFloorPrefixEstimates

noncomputable section

private abbrev signature (Y : Type) : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => Y)

def plateauActual : Realization (signature ℕ) :=
  realize (signature ℕ) (fun _ _ n => a n) (fun e => nomatch e)

def plateauRejected : Realization (signature ℕ) :=
  realize (signature ℕ) (fun _ _ _ => 3) (fun e => nomatch e)

def plateauArena : Arena where
  signature := signature ℕ
  Law R :=
    (∀ n : ℕ,
      let P := ((∏ k ∈ Icc 1 n, n / k : ℕ) : ℝ)
      0 < ((n - n / 2 + 2 : ℕ) : ℝ) - (a n : ℝ) / P ∧
        ((n - n / 2 + 2 : ℕ) : ℝ) - (a n : ℝ) / P ≤
          1 / (2 : ℝ) ^ (n / 2 - n / 3)) ∧
    (fun n : ℕ => (a n : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) / 2 * ((∏ k ∈ Icc 1 n, n / k : ℕ) : ℝ)) ∧
    (∀ n : ℕ, (R.readout () () n : ℝ) ≤ Real.exp (n : ℝ)) ∧
    Tendsto (fun n : ℕ => ((a n : ℝ) / Real.exp (n : ℝ)) ^ (1 / (n : ℝ)))
      atTop (𝓝 (Real.exp ((∑' j, logSummand j) - 1))) ∧
    Real.exp ((∑' j, logSummand j) - 1) < 1

private theorem plateau_rejected : ¬ plateauArena.Law plateauRejected := by
  intro h
  exact Real.exp_one_lt_three.not_ge (by simpa [plateauRejected, realize] using h.2.2.1 1)

def plateauEvidence : Registration plateauArena (type_of% (@plateauAndExponential)) where
  actual := plateauActual
  bridge := Iff.rfl
  variation := ⟨plateauAndExponential, plateauRejected, plateau_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    plateauArena.Law plateauActual plateauRejected plateau_rejected
  dependence := by
    change ObservationalDependence (signature ℕ) plateauActual
    intro i
    refine ⟨(), 0, 1, ?_⟩
    norm_num [plateauActual, realize, a]

private noncomputable def productObservation (n : ℕ) : ℝ :=
  ((∏ k ∈ Icc 1 n, ⌊(n : ℝ) / (k : ℝ)⌋₊ : ℕ) : ℝ)

def logarithmicActual : Realization (signature ℝ) :=
  realize (signature ℝ) (fun _ _ n => productObservation n) (fun e => nomatch e)

def logarithmicRejected : Realization (signature ℝ) :=
  realize (signature ℝ) (fun _ _ _ => 1) (fun e => nomatch e)

def logarithmicArena : Arena where
  signature := signature ℝ
  Law R := ∀ n : ℕ, 0 < n →
    let P := R.readout () () n
    let c := ∑' j, logSummand j
    Real.log P = (∑ j ∈ Icc 2 n,
      Real.log ((j : ℝ) / ((j : ℝ) - 1)) * (⌊(n : ℝ) / (j : ℝ)⌋₊ : ℝ)) ∧
    (n : ℝ) * c - Real.log (n : ℝ) - 1 ≤ Real.log P ∧
    Real.log P ≤ (n : ℝ) * c ∧
    (n : ℝ) * c - Real.log (n : ℝ) - 1 ≤ Real.log (a n : ℝ) ∧
    Real.log (a n : ℝ) ≤ (n : ℝ) * c + Real.log ((n : ℝ) + 1)

private theorem logarithmic_rejected : ¬ logarithmicArena.Law logarithmicRejected := by
  intro h
  have he := (h 2 (by decide)).1
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  norm_num [logarithmicRejected, realize, Nat.floor_div_eq_div] at he
  linarith

def logarithmicEvidence : Registration logarithmicArena (type_of% (@logarithmicBounds)) where
  actual := logarithmicActual
  bridge := Iff.rfl
  variation := ⟨logarithmicBounds, logarithmicRejected, logarithmic_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    logarithmicArena.Law logarithmicActual logarithmicRejected logarithmic_rejected
  dependence := by
    change ObservationalDependence (signature ℝ) logarithmicActual
    intro i
    refine ⟨(), 1, 2, ?_⟩
    norm_num [logarithmicActual, realize, productObservation, Nat.floor_div_eq_div,
      show Icc 1 2 = ({1, 2} : Finset ℕ) by decide]

def weightedActual : Realization (signature ℝ) :=
  realize (signature ℝ) (fun _ _ n => printedSum n) (fun e => nomatch e)

def weightedRejected : Realization (signature ℝ) :=
  realize (signature ℝ) (fun _ _ _ => 1) (fun e => nomatch e)

def weightedArena : Arena where
  signature := signature ℝ
  Law R :=
    (∀ t : ℝ, 1 ≤ t → Tendsto (fun n : ℕ => weightedSum t n ^ (1 / (n : ℝ)))
      atTop (𝓝 (t * Real.exp (∑' j, logSummand j)))) ∧
    (∀ n : ℕ, printedSum n = ∑ m ∈ range (n + 1), (2 : ℝ) ^ (m * (m + 1) / 2) *
      ((∏ k ∈ Icc 1 m, n / k : ℕ) : ℝ)) ∧
    Tendsto (fun n : ℕ => R.readout () () n ^ (1 / (n : ℝ))) atTop atTop

private theorem weighted_rejected : ¬ weightedArena.Law weightedRejected := by
  intro h
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop atTop := by
    simpa [weightedRejected, realize, Real.one_rpow] using h.2.2
  exact not_tendsto_const_atTop (1 : ℝ) (atTop : Filter ℕ) hconst

def weightedEvidence : Registration weightedArena (type_of% (@weightedRootLimits)) where
  actual := weightedActual
  bridge := Iff.rfl
  variation := ⟨weightedRootLimits, weightedRejected, weighted_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    weightedArena.Law weightedActual weightedRejected weighted_rejected
  dependence := by
    change ObservationalDependence (signature ℝ) weightedActual
    intro i
    refine ⟨(), 0, 1, ?_⟩
    norm_num [weightedActual, realize, printedSum, sum_range_succ]

def plateauAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.ArithSums.HannaFloorPrefixEstimates.plateauAndExponential)
    (type_of% (realize (signature ℕ) (fun _ _ n => a n) (fun e => nomatch e)))
    Unit Unit := {
  unitName := `D5.S3.ArithSums.HannaFloorPrefixEstimates.plateauAndExponential.__information_unit
  realizationName := `Reg.D5.S3.ArithSums.HannaFloorPrefixEstimates.plateauEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨plateauArena⟩
  objectArena := .source ⟨plateauArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source plateauArena ⟨plateauEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature ℕ) (fun _ _ n => a n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ArithSums.HannaFloorPrefixEstimates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "fn", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def logarithmicAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.ArithSums.HannaFloorPrefixEstimates.logarithmicBounds)
    (type_of% (realize (signature ℝ) (fun _ _ n => productObservation n) (fun e => nomatch e)))
    Unit Unit := {
  unitName := `D5.S3.ArithSums.HannaFloorPrefixEstimates.logarithmicBounds.__information_unit
  realizationName := `Reg.D5.S3.ArithSums.HannaFloorPrefixEstimates.logarithmicEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨logarithmicArena⟩
  objectArena := .source ⟨logarithmicArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source logarithmicArena ⟨logarithmicEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature ℝ) (fun _ _ n => productObservation n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ArithSums.HannaFloorPrefixEstimates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def weightedAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.ArithSums.HannaFloorPrefixEstimates.weightedRootLimits)
    (type_of% (realize (signature ℝ) (fun _ _ n => printedSum n) (fun e => nomatch e)))
    Unit Unit := {
  unitName := `D5.S3.ArithSums.HannaFloorPrefixEstimates.weightedRootLimits.__information_unit
  realizationName := `Reg.D5.S3.ArithSums.HannaFloorPrefixEstimates.weightedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨weightedArena⟩
  objectArena := .source ⟨weightedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source weightedArena ⟨weightedEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature ℝ) (fun _ _ n => printedSum n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ArithSums.HannaFloorPrefixEstimates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.ArithSums.HannaFloorPrefixEstimates
