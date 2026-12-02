import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ArithmeticGap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The dimensional readout in the arithmetic spherical bound. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ArithmeticGap

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open KLLChordalGap LeanInformationAudit

noncomputable section

universe u

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ _ d => kllBound d) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev law (R : Realization sig) : Prop :=
  ∀ {I : Type u} [Fintype I] {d : ℕ} (_hd : 4 ≤ d) (b : Bool)
    (_hnonsq : b = false → ¬ IsSquare (d + 2))
    (_heven : b = true → ∃ q : ℕ, Even q ∧ q ^ 2 = d + 2)
    (u : I → Fin d → ℝ) (ν : I → ℝ)
    (_hν : ∀ i, 0 ≤ ν i) (_hu : ∀ i, dot (u i) (u i) = 1)
    (_h0 : (∑ i, ν i) ^ 2 ≤ (d : ℝ))
    (_h2 : (∑ i, ∑ j, ν i * ν j * (dot (u i) (u j)) ^ 2) ≤ 1),
    (∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|) ≤
      R.readout () () d - seidelGap d b

private abbrev arena : Arena := ⟨sig, law.{u}⟩

private theorem rejected_law : ¬ law.{u} rejected := by
  intro h
  have hbad := h (I := ULift.{u} Empty) (d := 14) (by decide) true (by simp)
    (fun _ => ⟨4, by decide, by decide⟩) (fun i => nomatch i.down)
    (fun i => nomatch i.down) (fun i => nomatch i.down) (fun i => nomatch i.down)
    (by simp) (by simp)
  have hgap := seidelGap_pos (d := 14) (by decide) true
  norm_num [rejected, realize] at hbad
  linarith

def family : Registration arena.{u} (type_of% (@spherical_gap_nonsquare_or_even_square.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spherical_gap_nonsquare_or_even_square.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 2, 7, ?_⟩
    change kllBound 2 ≠ kllBound 7
    norm_num [kllBound]

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@spherical_gap_nonsquare_or_even_square.{u}) (Realization sig) Unit Unit where
  unitName := `KLLChordalGap.spherical_gap_nonsquare_or_even_square.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ArithmeticGap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ArithmeticGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ArithmeticGap
