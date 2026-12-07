import D5.S3.Quantum.Analysis.NullConeGravity.ResonantCommutator
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.ResonantCommutator
open LeanInformationAudit Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.ResonantCommutator

noncomputable section

universe u v

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℂ → ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ first second => first - second) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : E →L[ℂ] F) (x dx : ℕ → E) (y dy : ℕ → F) (energy boundX boundY : ℝ),
    (∀ n, ‖x n‖ ≤ boundX) → (∀ n, ‖y n‖ ≤ boundY) →
    Tendsto (fun n => ‖dx n - (energy : ℂ) • x n‖) atTop (𝓝 0) →
    Tendsto (fun n => ‖dy n - (energy : ℂ) • y n‖) atTop (𝓝 0) →
    let difference := R.readout () ()
    Tendsto (fun n => difference ⟪dy n, A (x n)⟫_ℂ ⟪y n, A (dx n)⟫_ℂ) atTop (𝓝 0)

set_option maxHeartbeats 800000 in
private theorem erased_fails : ¬ arena.{u, v}.Law erased := by
  intro law
  let E := EuclideanSpace ℂ PUnit.{u+1}
  let F := EuclideanSpace ℂ PUnit.{v+1}
  let zeroX : ℕ → E := fun _ => 0
  let zeroY : ℕ → F := fun _ => 0
  have zeroLimitX : Tendsto (fun n => ‖zeroX n - ((0 : ℝ) : ℂ) • zeroX n‖)
      atTop (𝓝 0) := by simpa [zeroX] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have zeroLimitY : Tendsto (fun n => ‖zeroY n - ((0 : ℝ) : ℂ) • zeroY n‖)
      atTop (𝓝 0) := by simpa [zeroY] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have impossible := law (E := E) (F := F) (0 : E →L[ℂ] F)
    zeroX zeroX zeroY zeroY 0 1 1
    (by simp [zeroX]) (by simp [zeroY]) zeroLimitX zeroLimitY
  change Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 0) at impossible
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds impossible)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro heq
  have impossible : (0 : ℂ) - 0 = 1 - 0 := congrFun heq 0
  norm_num at impossible

def source : Registration arena.{u, v} (type_of% @tendsto_commutator_entry.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tendsto_commutator_entry.{u, v}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tendsto_commutator_entry.{u, v}) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.NullConeGravity.ResonantCommutator.tendsto_commutator_entry.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.ResonantCommutator.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ first second => first - second) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.ResonantCommutator
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.ResonantCommutator
