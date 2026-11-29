import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Trace
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The ambient dimension bounds the squared total spherical weight. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Trace

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit KLLChordalGap SimpleGraph
open scoped BigOperators

noncomputable section

universe i v x

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ _ d => d) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev law (A : Realization sig) : Prop :=
  ∀ {I : Type i} {V : Type v} {X : Type x} [Fintype I] [Finite V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {d : ℕ} (_hd : 2 ≤ d) (_hdX : Module.finrank ℝ X = d)
    {G : SimpleGraph V} (_hG : G.IsChordal) (g : V → V → X)
    (_hrev : ∀ u v, G.Adj u v → g v u = -g u v)
    (_htri : ∀ u v w, G.Adj u v → G.Adj v w → G.Adj u w →
      ‖g u v + g v w - g u w‖ ≤ 1)
    (s t : I → V) (_hedge : ∀ i, G.Adj (s i) (t i))
    (φ : I → X →L[ℝ] ℝ) (_hmass : ∑ i, ‖φ i‖ ≤ 1)
    (_hbal : ∀ a : V → X, ∑ i, φ i (a (s i) - a (t i)) = 0),
    ∃ (u : I → Fin d → ℝ) (ν : I → ℝ) (R : I → I → ℝ),
      (∀ i, 0 ≤ ν i) ∧ (∀ i, (∑ k, u i k * u i k) = 1) ∧
      (∀ i j, |R i j| ≤ 1) ∧
      (∑ i, ν i)^2 ≤ A.readout () () d ∧
      (∑ i, ∑ j, ν i * ν j * (∑ k, u i k * u j k)^2) ≤ 1 ∧
      (∑ i, φ i (g (s i) (t i))) = ∑ i, ∑ j, ν i * ν j * R i j * (∑ k, u i k * u j k)

private abbrev arena : Arena := ⟨sig, law.{i, v, x}⟩

private theorem rejected_law : ¬ law.{i, v, x} rejected := by
  intro h
  let I := ULift.{i} Empty
  let V := ULift.{v} Empty
  let X := ULift.{x} (Fin 2 → ℝ)
  have hdim : Module.finrank ℝ X = 2 := by simp [X]
  have hG : (⊥ : SimpleGraph V).IsChordal := by intro z; exact isEmptyElim z
  obtain ⟨_, ν, _, _, _, _, hbad, _, _⟩ :=
    h (I := I) (X := X) (by decide) hdim hG (fun _ _ => 0) (by simp) (by simp)
      isEmptyElim isEmptyElim (by simp) (fun _ => 0) (by simp) (by simp)
  change (∑ j : I, ν j)^2 ≤ -1 at hbad
  linarith only [hbad, sq_nonneg (∑ j : I, ν j)]

def family : Registration arena.{i, v, x}
    (type_of% (@exists_spherical_trace.{i, v, x})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_spherical_trace.{i, v, x}, rejected, rejected_law⟩
  sensitivity := sensitivity law.{i, v, x} actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 2, 3, ?_⟩
    change (2 : ℝ) ≠ 3
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_spherical_trace.{i, v, x}) (Realization sig) Unit Unit where
  unitName := `KLLChordalGap.exists_spherical_trace.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Trace.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{i, v, x}⟩
  objectArena := .source ⟨arena.{i, v, x}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Trace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "fn",
        "arg",
        "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Trace
