import D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open scoped Quaternion

universe u

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {β : Type u} (n : ℕ)
    (observe : (ℍ[ℝ] → ProjectiveReadout ℝ) → β) (decideDepth : β → Bool),
    let p := (1 + 2 * (-(1 / 2 : ℝ)) ^ (R.readout () () n + 2)) / 3
    let U := 1 - (1 - p) ^ 2 / 2
    wordSuccess n observe decideDepth ≤ U ∧
      wordSuccess n observeResetPair decodeResetPair = U ∧
      (wordSuccess n observe decideDepth = U ↔ ∀ i : Side × Side,
        decideDepth (observe (realEndpoint i)) = (isAxisClass i.1 || isAxisClass i.2))

private def actual : Realization signature :=
  realize signature (fun _ _ p => p) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro hlaw
  let observe := fun _ : ℍ[ℝ] → ProjectiveReadout ℝ => PUnit.unit.{u + 1}
  let decideDepth := fun _ : PUnit.{u + 1} => true
  have h := (hlaw 1 observe decideDepth).2.1
  have h' := (shared_word_full_endpoint_optimum 1 observe decideDepth).2.1
  change wordSuccess 1 observeResetPair decodeResetPair =
    1 - (1 - (1 + 2 * (-(1 / 2 : ℝ)) ^ ((0 : ℕ) + 2)) / 3) ^ 2 / 2 at h
  norm_num at h
  have h'' : wordSuccess 1 observeResetPair decodeResetPair = (23 / 32 : ℝ) := by
    norm_num at h' ⊢
    exact h'
  have hc := h.symm.trans h''
  norm_num at hc

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℕ) ≠ 1; decide⟩

def source : Registration arena.{u} (type_of% (@shared_word_full_endpoint_optimum.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shared_word_full_endpoint_optimum, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@shared_word_full_endpoint_optimum.{u}) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum.shared_word_full_endpoint_optimum.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "value", "fn", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum
