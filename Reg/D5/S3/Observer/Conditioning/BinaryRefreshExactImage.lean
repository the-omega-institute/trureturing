import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.BinaryRefreshExactImage
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.BinaryRefreshExactImage
open _root_.D5.S3.Observer.Conditioning.BinaryRefreshExactImage
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev proposedReading := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization proposedReading := realize proposedReading (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization proposedReading := realize proposedReading (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence proposedReading measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

abbrev imageArena : Arena where
  signature := proposedReading
  Law observer := ∀ (a b r y : ℝ) (_ha : 0<a) (_hb : 0≤b) (_hu : b≤a) (_hr : 0<r),
    ((∃ z w, domain z w ∧ posterior a b r z w=observer.readout () () y) ↔
      2*vertex a b r ≤ y ∧ y ≤ (b+r)/(a+r)) ∧
    ((2*vertex a b r ≤ y ∧ y ≤ (b+r)/(a+r)) ↔
      ∃! z, z ∈ Set.Icc (vertex a b r) 1 ∧ posterior a b r z (z^2)=y)

private theorem erased_fails : ¬ imageArena.Law erased := by
  intro law
  have included := (attainable_interval 1 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1.mp ⟨1,1,by norm_num [domain,posterior]⟩
  obtain ⟨z,w,hd,hy⟩ := (law 1 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1.mpr included
  obtain ⟨hz,_,hw,_⟩ := hd
  have wn : 0≤w := (sq_nonneg z).trans hw
  change posterior 1 1 1 z w=0 at hy
  unfold posterior at hy
  have positive : (0:ℝ)<(1+1*w)/(1+1*z) := by positivity
  linarith

def registrationEvidence : Registration imageArena (type_of% (@attainable_interval)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@attainable_interval,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity imageArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attainable_interval) (Realization proposedReading) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.BinaryRefreshExactImage.attainable_interval.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.BinaryRefreshExactImage.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨imageArena⟩
  objectArena := .source ⟨imageArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source imageArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize proposedReading (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the observed target posterior value.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.BinaryRefreshExactImage
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "body", "arg", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.BinaryRefreshExactImage
