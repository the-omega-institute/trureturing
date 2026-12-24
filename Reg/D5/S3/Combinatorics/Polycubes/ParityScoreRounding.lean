import D5.S3.Combinatorics.Polycubes.ParityScoreRounding
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Dependent readouts for the score and rounding laws. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.ParityScoreRounding

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.ParityScoreRounding
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ v => v) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 0, 1, by simp [actual, signature, realize]⟩

private def decrease : Realization signature :=
  realize signature (fun _ _ v => v - 1) (fun e => nomatch e)

private abbrev roundingArena : Arena where
  signature := signature
  Law T := ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (l u : ι → ℤ) (a : κ → ι → ℝ) (c : κ → ℝ)
    (_ : ∀ i, l i ≤ u i) (_ : ∀ i, (u i - l i) % 2 = 0) (_ : ∀ j i, a j i = 1 ∨ a j i = -1),
    let loss := min (Fintype.card ι) (if Fintype.card κ = 3 then 1 else Fintype.card κ - 1)
    ∃ x ∈ boundedScore (fun i => l i) (fun i => u i) a c,
      (∀ y ∈ boundedScore (fun i => l i) (fun i => u i) a c, y none ≤ x none) ∧
      ∃ z : ι → ℤ, (∀ i, l i ≤ z i ∧ z i ≤ u i ∧ (z i - l i) % 2 = 0) ∧
        ∀ j, x none - (loss : ℝ) ≤ T.readout () () (c j) + ∑ i, a j i * (z i : ℝ)

universe u v in
private theorem rounding_rejected : ¬ roundingArena.{u, v}.Law decrease := by
  intro h
  let lo : ULift.{u} (Fin 0) → ℤ := isEmptyElim
  let a : ULift.{v} Unit → ULift.{u} (Fin 0) → ℝ := fun _ => isEmptyElim
  obtain ⟨x, _, hmax, z, _, hrows⟩ :=
    h lo lo a (fun _ => 0) (fun i => isEmptyElim i) (fun i => isEmptyElim i)
      (fun _ i => isEmptyElim i)
  have hzero : (fun _ : Option (ULift.{u} (Fin 0)) => (0 : ℝ)) ∈
      boundedScore (fun i => lo i) (fun i => lo i) a (fun _ => 0) := by
    simp [boundedScore]
  have hopt := hmax _ hzero
  have hrow := hrows (ULift.up ())
  norm_num [decrease, signature, realize] at hrow
  linarith

def roundingFamily : Registration roundingArena (type_of% @signed_parity_approximation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_parity_approximation, decrease, rounding_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rounding_rejected
  dependence := depends

def roundingRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_parity_approximation) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Polycubes.ParityScoreRounding.signed_parity_approximation.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ParityScoreRounding.roundingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨roundingArena⟩
  objectArena := .source ⟨roundingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source roundingArena ⟨roundingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ v => v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.ParityScoreRounding
