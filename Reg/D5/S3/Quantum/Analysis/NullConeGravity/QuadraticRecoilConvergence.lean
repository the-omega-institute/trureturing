import D5.S3.Quantum.Analysis.NullConeGravity.QuadraticRecoilConvergence
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.QuadraticRecoilConvergence
open Filter LeanInformationAudit
open scoped Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.QuadraticRecoilConvergence

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ)
    (fun _ => Ladder →L[ℂ] Ladder)

private def actual : Realization signature :=
  realize signature (fun _ _ θ => recoilDefect θ) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let defect : ℝ → Ladder →L[ℂ] Ladder := R.readout () ()
    defect 0 = 0 ∧
    (∀ θ, defect θ =
      (quadraticUnitary θ).comp
        ((shift : Ladder →L[ℂ] Ladder).comp (quadraticUnitary (-θ))) -
        (shift : Ladder →L[ℂ] Ladder)) ∧
    (∀ ψ : Ladder, Tendsto (fun θ : ℝ => defect θ ψ) (𝓝 0) (𝓝 0)) ∧
    ∃ angles : ℕ → ℝ, Tendsto angles atTop (𝓝 0) ∧
      (∀ j, 0 < angles j ∧ ‖defect (angles j)‖ = 2)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨_, _, norms⟩ := law.2.2.2
  have hz := (norms 0).2
  change ‖(0 : Ladder →L[ℂ] Ladder)‖ = 2 at hz
  norm_num at hz

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  have hz : recoilDefect 0 = 0 := recoil_topology.1
  obtain ⟨angles, _, norms⟩ := recoil_topology.2.2.2
  refine ⟨(), 0, angles 0, ?_⟩
  intro hsame
  have hv : recoilDefect 0 = recoilDefect (angles 0) := hsame
  have hn := (norms 0).2
  change ‖recoilDefect (angles 0)‖ = 2 at hn
  rw [← hv, hz] at hn
  norm_num at hn

def source : Registration arena (type_of% @recoil_topology) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@recoil_topology, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@recoil_topology) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.NullConeGravity.QuadraticRecoilConvergence.recoil_topology.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.QuadraticRecoilConvergence.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ θ => recoilDefect θ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.QuadraticRecoilConvergence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.QuadraticRecoilConvergence
