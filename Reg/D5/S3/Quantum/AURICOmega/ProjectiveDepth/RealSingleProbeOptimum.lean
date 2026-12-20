import D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealSingleProbeOptimum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealSingleProbeOptimum

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealSingleProbeOptimum
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealProbeFibers
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
open scoped Quaternion

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {q : ℍ[ℝ]}, q ≠ 0 → ∀ n : ℕ,
    let size := (realCommonGroup q).card
    let p := zeroResidueMass (R.readout () () n + 2)
    let value := if size ≤ 2 then 1-(1-p)^2/2 else 1/2+p*(2-3*p)/4
    (size = 1 ∨ size = 2 ∨ size = 3 ∨ size = 12) ∧
    (∀ D : ProjectiveReadout ℝ → Bool, wordSuccess n (fun o => o q) D ≤ value) ∧
    ∃ D : ProjectiveReadout ℝ → Bool, wordSuccess n (fun o => o q) D = value

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let q : ℍ[ℝ] := 1
  have hq : q ≠ 0 := one_ne_zero
  have observed := (word_real_single_probe_optimum hq 1).2
  have perturbed := (h hq 1).2
  dsimp only [erased, realize] at perturbed observed
  by_cases small : (realCommonGroup q).card ≤ 2
  · obtain ⟨D, hD⟩ := perturbed.2
    have hBound := observed.1 D
    simp only [small, if_pos, if_neg] at hD hBound
    norm_num [zeroResidueMass] at hD hBound
    linarith
  · obtain ⟨D, hD⟩ := observed.2
    have hBound := perturbed.1 D
    simp only [small, if_pos, if_neg] at hD hBound
    norm_num [zeroResidueMass] at hD hBound
    linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℕ) ≠ 1; decide⟩

def source : Registration arena (type_of% (@word_real_single_probe_optimum)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨word_real_single_probe_optimum, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@word_real_single_probe_optimum) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealSingleProbeOptimum.word_real_single_probe_optimum.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealSingleProbeOptimum.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealSingleProbeOptimum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "value", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealSingleProbeOptimum
