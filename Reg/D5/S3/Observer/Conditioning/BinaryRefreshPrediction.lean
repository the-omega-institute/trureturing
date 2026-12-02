import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.BinaryRefreshPrediction
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.BinaryRefreshPrediction
open _root_.D5.S3.Observer.Conditioning.BinaryRefreshPrediction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev retention := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization retention := realize retention (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization retention := realize retention (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence retention measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

abbrev predictionArena : Arena where
  signature := retention
  Law observer := ∀ (r : ℝ) (bit : Bool) (p : Moments) (_hp : admissible p)
    (_hr : 0 ≤ r) (_hu : r ≤ 1),
    (∀ h : Moments, admissible h → 0 < mass r bit p h →
      lower (observer.readout () () r) bit p ≤ predict r bit p h ∧
        predict r bit p h ≤ lower r bit p + r^2/capacity r bit p) ∧
    (∀ h k : Moments, admissible h → admissible k → 0 < mass r bit p h → 0 < mass r bit p k →
      |predict r bit p h-predict r bit p k| ≤ r^2/capacity r bit p ∧
      (0 < evidence bit p → r^2/capacity r bit p ≤ r^2/evidence bit p)) ∧
    (0<r → r<1 → 0<evidence bit p →
      (∀ y : ℝ, (∃ h : Moments, admissible h ∧ 0<mass r bit p h ∧ readBit bit (predict r bit p h)=y) ↔
        y∈Set.Icc (sharpLower r bit p) (sharpUpper r bit p)) ∧
      sharpUpper r bit p-sharpLower r bit p < r^2/capacity r bit p ∧
      (∀ h k : Moments, admissible h → admissible k → 0<mass r bit p h → 0<mass r bit p k →
        |predict r bit p h-predict r bit p k| ≤ sharpUpper r bit p-sharpLower r bit p) ∧
      ∃ h k : Moments, admissible h ∧ admissible k ∧ 0<mass r bit p h ∧ 0<mass r bit p k ∧
        |predict r bit p h-predict r bit p k| = sharpUpper r bit p-sharpLower r bit p) ∧
    (0<r → evidence bit p=0 → ∀ y : ℝ,
      (∃ h : Moments, admissible h ∧ 0<mass r bit p h ∧ readBit bit (predict r bit p h)=y) ↔
      y ∈ Set.Ioc 0 r) ∧
    (r=0 → ∀ h : Moments, predict r bit p h=p.1) ∧
    (r=1 → ∀ y : ℝ, (∃ h : Moments, admissible h ∧ 0<mass r bit p h ∧ readBit bit (predict r bit p h)=y) ↔
      y∈Set.Ioc 0 1)

private theorem erased_fails : ¬ predictionArena.Law erased := by
  intro law
  have witness := (law 1 false ((1/2,1/4) : Moments) (by norm_num [admissible])
    (by norm_num) (by norm_num)).1 (0,0)
    (by norm_num [admissible]) (by norm_num [mass,evidence])
  obtain ⟨bad,_⟩ := witness
  change lower 0 false ((1/2,1/4) : Moments) ≤ predict 1 false ((1/2,1/4) : Moments) (0,0) at bad
  norm_num [lower,predict,capacity,mass,joint,evidence] at bad

def registrationEvidence : Registration predictionArena (type_of% (@prediction_diameter)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@prediction_diameter,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity predictionArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prediction_diameter) (Realization retention) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.BinaryRefreshPrediction.prediction_diameter.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.BinaryRefreshPrediction.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨predictionArena⟩
  objectArena := .source ⟨predictionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source predictionArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize retention (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the observed retention rate.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.BinaryRefreshPrediction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.BinaryRefreshPrediction
