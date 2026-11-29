import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.HighDimension
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The dimensional readouts for the fixed and square-dimension reconstruction margins. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.HighDimension

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit KLLChordalGap SimpleGraph

noncomputable section

universe u v

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def high : Realization sig :=
  realize sig (fun _ _ d => kllBound d - 1 / 10) (fun e => nomatch e)

private def square : Realization sig :=
  realize sig (fun _ _ q => kllBound (q ^ 2 - 2) - 1 / ((2 : ℝ)^42 * (q : ℝ)^7))
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev highLaw (R : Realization sig) : Prop :=
  ∀ {X : Type u} {V : Type v} [NormedAddCommGroup X] [Finite V]
    {d : ℕ} (_hd : 18 ≤ d) {G : SimpleGraph V} (_hG : G.IsChordal) (g : V → V → X)
    (_hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (_htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → ‖g x y + g y z + g z x‖ ≤ 1),
    ∃ p : V → X, ∀ x y, G.Adj x y → ‖g x y + p x - p y‖ ≤ R.readout () () d

private abbrev squareLaw (R : Realization sig) : Prop :=
  ∀ {X : Type u} {V : Type v} [NormedAddCommGroup X] [Finite V]
    {q : ℕ} (_hq : 5 ≤ q) [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (_hdX : Module.finrank ℝ X = q ^ 2 - 2)
    {G : SimpleGraph V} (_hG : G.IsChordal) (g : V → V → X)
    (_hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (_htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → ‖g x y + g y z + g z x‖ ≤ 1),
    ∃ p : V → X, ∀ x y, G.Adj x y → ‖g x y + p x - p y‖ ≤ R.readout () () q

private abbrev highArena : Arena := ⟨sig, highLaw.{u, v}⟩
private abbrev squareArena : Arena := ⟨sig, squareLaw.{u, v}⟩

private theorem chordal_two : (⊤ : SimpleGraph (ULift.{v} (Fin 2))).IsChordal := by
  intro x c hc hlen
  have hsize := hc.support_nodup.length_le_card
  rw [List.length_tail, c.length_support] at hsize
  simp only [Fintype.card_ulift, Fintype.card_fin] at hsize
  omega

private theorem adj_two : (⊤ : SimpleGraph (ULift.{v} (Fin 2))).Adj ⟨0⟩ ⟨1⟩ := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down h)

private theorem rejected_high : ¬ highLaw.{u, v} rejected := by
  intro h
  obtain ⟨p, hp⟩ := h (X := ULift.{u} ℝ) (by decide : 18 ≤ (18 : ℕ)) chordal_two.{v}
    (fun _ _ => 0) (by simp) (by simp)
  have hbad := hp _ _ adj_two
  change ‖(0 : ULift.{u} ℝ) + p _ - p _‖ ≤ -1 at hbad
  linarith only [hbad, norm_nonneg ((0 : ULift.{u} ℝ) + p ⟨0⟩ - p ⟨1⟩)]

private theorem rejected_square : ¬ squareLaw.{u, v} rejected := by
  intro h
  let X := ULift.{u} (Fin 23 → ℝ)
  have hdim : Module.finrank ℝ X = 5 ^ 2 - 2 := by simp [X]
  obtain ⟨p, hp⟩ := h (X := X) (by decide : 5 ≤ (5 : ℕ)) hdim chordal_two.{v}
    (fun _ _ => 0) (by simp) (by simp)
  have hbad := hp _ _ adj_two
  change ‖(0 : X) + p _ - p _‖ ≤ -1 at hbad
  linarith only [hbad, norm_nonneg ((0 : X) + p ⟨0⟩ - p ⟨1⟩)]

def highFamily : Registration highArena.{u, v}
    (type_of% (@kll_chordal_gap_high_dimension.{u, v})) where
  actual := high
  bridge := Iff.rfl
  variation := ⟨@kll_chordal_gap_high_dimension.{u, v}, rejected, rejected_high⟩
  sensitivity := sensitivity highLaw.{u, v} high rejected rejected_high
  dependence := by
    intro _
    refine ⟨(), 2, 7, ?_⟩
    change kllBound 2 - 1 / 10 ≠ kllBound 7 - 1 / 10
    norm_num [kllBound]

def squareFamily : Registration squareArena.{u, v}
    (type_of% (@kll_chordal_gap_odd_square.{u, v})) where
  actual := square
  bridge := Iff.rfl
  variation := ⟨@kll_chordal_gap_odd_square.{u, v}, rejected, rejected_square⟩
  sensitivity := sensitivity squareLaw.{u, v} square rejected rejected_square
  dependence := by
    intro _
    refine ⟨(), 2, 3, ?_⟩
    change kllBound (2 ^ 2 - 2) - 1 / ((2 : ℝ)^42 * (2 : ℝ)^7) ≠
      kllBound (3 ^ 2 - 2) - 1 / ((2 : ℝ)^42 * (3 : ℝ)^7)
    norm_num [kllBound]

def highRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kll_chordal_gap_high_dimension.{u, v}) (Realization sig) Unit Unit where
  unitName := `KLLChordalGap.kll_chordal_gap_high_dimension.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.HighDimension.highFamily
  realizationSource := none
  generated := false
  arena := .source ⟨highArena.{u, v}⟩
  objectArena := .source ⟨highArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source highArena ⟨highFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig high.readout high.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.HighDimension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body",
        "arg", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def squareRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kll_chordal_gap_odd_square.{u, v}) (Realization sig) Unit Unit where
  unitName := `KLLChordalGap.kll_chordal_gap_odd_square.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.HighDimension.squareFamily
  realizationSource := none
  generated := false
  arena := .source ⟨squareArena.{u, v}⟩
  objectArena := .source ⟨squareArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source squareArena ⟨squareFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig square.readout square.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.HighDimension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body",
        "body", "body", "body", "arg", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.HighDimension
