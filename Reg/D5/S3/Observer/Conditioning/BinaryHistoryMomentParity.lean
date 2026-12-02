import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.BinaryHistoryMomentParity
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.BinaryHistoryMomentParity
open _root_.D5.S3.Observer.Conditioning.BinaryHistoryMomentParity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev retention := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization retention := realize retention (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization retention := realize retention (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence retention measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

abbrev wordArena : Arena where
  signature := retention
  Law observer := ∀ (M N : ℕ → ℝ) (r : ℝ) (b : Bool) (w : List Bool)
    (_hm : ∀ i≤w.length, M i=N i),
    word M (observer.readout () () r) b w-word N r b w =
    r^w.length*parity (b::w)*(M (w.length+1)-N (w.length+1))

private theorem erased_fails : ¬ wordArena.Law erased := by
  intro law
  let M := fun (k : ℕ) => if k=0 then (1:ℝ) else 1/2
  have bad := law M M 1 true [true] (fun _ _ => rfl)
  change word M 0 true [true]-word M 1 true [true]=_ at bad
  norm_num [word,prior,observe,M] at bad

def registrationEvidence : Registration wordArena (type_of% (@word_parity)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@word_parity,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity wordArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@word_parity) (Realization retention) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.BinaryHistoryMomentParity.word_parity.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.BinaryHistoryMomentParity.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨wordArena⟩
  objectArena := .source ⟨wordArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source wordArena ⟨registrationEvidence⟩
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
    owner := `D5.S3.Observer.Conditioning.BinaryHistoryMomentParity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.BinaryHistoryMomentParity
