import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.AdjacentCountVariance
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.AdjacentCountVariance
open _root_.D5.S3.Observer.Conditioning.AdjacentCountVariance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev reportedMean := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization reportedMean := realize reportedMean (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization reportedMean := realize reportedMean (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence reportedMean measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

open scoped BigOperators
universe u

abbrev countArena : Arena where
  signature := reportedMean
  Law observer := ∀ {ι : Type u} [Fintype ι] (w : ι → ℝ) (count : ι → ℤ)
    (m : ℝ) (k : ℤ) (_nonneg : ∀ i, 0 ≤ w i) (_total : ∑ i, w i = 1)
    (_mean : ∑ i, w i * (count i : ℝ) = m) (_left : (k : ℝ) ≤ m) (_right : m ≤ k + 1),
    (m - k) * (k + 1 - m) ≤ variance w count m ∧
    (variance w count (observer.readout () () m) = (m - k) * (k + 1 - m) ↔
      ∀ i, 0 < w i → count i = k ∨ count i = k + 1) ∧
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ p * k + (1 - p) * (k + 1) = m ∧
      p * ((k : ℝ) - m) ^ 2 + (1 - p) * (k + 1 - m) ^ 2 = (m - k) * (k + 1 - m)

private theorem erased_fails : ¬ countArena.{u}.Law erased := by
  intro law
  let w : PUnit.{u+1} → ℝ := fun _ => 1
  let count : PUnit.{u+1} → ℤ := fun _ => 1
  have result := law w count 1 1 (by simp [w]) (by simp [w]) (by simp [w, count])
    (by norm_num) (by norm_num)
  have support : ∀ i, 0 < w i → count i = 1 ∨ count i = 1 + 1 := by simp [count]
  have impossible := result.2.1.mpr support
  change variance w count 0 = _ at impossible
  norm_num [variance, w, count] at impossible

def registrationEvidence : Registration countArena (type_of% (@variance_floor)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@variance_floor,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity countArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@variance_floor) (Realization reportedMean) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.AdjacentCountVariance.variance_floor.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.AdjacentCountVariance.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reportedMean (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the centering mean used to report the variance.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.AdjacentCountVariance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.AdjacentCountVariance
