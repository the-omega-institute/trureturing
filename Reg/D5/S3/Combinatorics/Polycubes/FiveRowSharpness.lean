import D5.S3.Combinatorics.Polycubes.FiveRowSharpness
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The all-radius bound and attaining rectangle read their original grid scores. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.FiveRowSharpness

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.FiveRowSharpness
open _root_.D5.S3.Combinatorics.Polycubes.FourRowParityFill
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.ParityScoreRounding
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section


private abbrev scoreSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℝ)

private def actual : Realization scoreSignature :=
  realize scoreSignature (fun _ _ n => (n : ℝ)) (fun e => nomatch e)

private def shifted : Realization scoreSignature :=
  realize scoreSignature (fun _ _ n => (n : ℝ) - 4) (fun e => nomatch e)

private abbrev attainingArena : Arena where
  signature := scoreSignature
  Law T :=
    let lo (W : mixed exampleCover) : ℝ := low exampleCover 5 W.val
    let hi (W : mixed exampleCover) : ℝ := high exampleCover 5 W.val
    let a (S : exampleCover) (W : mixed exampleCover) : ℤ := coefficient S.val W.val
    let c (S : exampleCover) : ℤ :=
      ∑ W ∈ groups exampleCover \ mixed exampleCover, coefficient S.val W * fixedValue exampleCover 5 W
    let K := boundedScore lo hi (fun j i => a j i) (fun j => c j)
    ∃ hS : (signFamily exampleLeftMargins exampleRightMargins 10).Nonempty,
      ∃ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) ∧
        T.readout () () (gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hS 5) = 1 ∧
        x none = 10 / 3

private theorem attaining_shifted_rejected : ¬ attainingArena.Law shifted := by
  intro h
  obtain ⟨hs, _, _, _, hshift, _⟩ := h
  obtain ⟨_, _, _, _, hp, _⟩ := rectangle_loss_attained
  have hp' : (gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hs 5 : ℝ) = 1 := hp
  simp only [shifted, scoreSignature, realize] at hshift
  linarith only [hp', hshift]

def attainingFamily : Registration attainingArena (type_of% @rectangle_loss_attained) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rectangle_loss_attained, shifted, attaining_shifted_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ attaining_shifted_rejected
  dependence := fun _ => ⟨(), 0, 1, by simp [actual, scoreSignature, realize]⟩

def attainingRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rectangle_loss_attained) (Realization scoreSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FiveRowSharpness.rectangle_loss_attained.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FiveRowSharpness.attainingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨attainingArena⟩
  objectArena := .source ⟨attainingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source attainingArena ⟨attainingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature (fun _ _ n => (n : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FiveRowSharpness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.FiveRowSharpness
