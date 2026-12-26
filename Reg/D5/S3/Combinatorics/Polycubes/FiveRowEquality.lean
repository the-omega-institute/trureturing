import D5.S3.Combinatorics.Polycubes.FiveRowEquality
import D5.S3.Combinatorics.Polycubes.FiveRowSharpness
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The equality classification depends on the original-grid optimum. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.FiveRowEquality

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.FiveRowEquality
open _root_.D5.S3.Combinatorics.Polycubes.FiveRowSharpness
open _root_.D5.S3.Combinatorics.Polycubes.FourRowVertex
open _root_.D5.S3.Combinatorics.Polycubes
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
  realize scoreSignature (fun _ _ n => (n : ℝ) + 1) (fun e => nomatch e)

private abbrev scoreArena : Arena where
  signature := scoreSignature
  Law T := ∀ {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k)))
    (_ : M.Nonempty) (_ : M.card ≤ 5),
    let F := (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℤ := coefficient S.val W.val
    let c (S : M) : ℤ := ∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W
    let lo (W : mixed M) : ℝ := low M r W.val
    let hi (W : mixed M) : ℝ := high M r W.val
    let K := boundedScore lo hi (fun j i => a j i) (fun j => c j)
    ∀ (hS : (signFamily L R D).Nonempty) (x : Option (mixed M) → ℝ),
      x ∈ K.extremePoints ℝ → (∀ z ∈ K, z none ≤ x none) →
      let y (i : mixed M) := (x (some i) - lo i) / 2
      let I := {i : mixed M // (⌊y i⌋ : ℝ) < y i}
      let dist (i : mixed M) := FiveRowEqualityEndpoint.nearestDistance (y i)
      x none - T.readout () () (gridLevel (signFamily L R D) hS r) = 7 / 3 ↔
      ∃ (coords : Fin 4 ≃ I) (rows : M ≃ Fin 5),
        (∀ i, dist (coords i).val = FiveRowEqualityEndpoint.fractionalPoint i) ∧
        ∀ j i, (if 1 / 2 ≤ Int.fract (y (coords i).val) then
          -a j (coords i).val else a j (coords i).val) =
          FiveRowSharpRounding.sign (FiveRowEqualityCorner.rowPattern (rows j)) i

private def feasibleSets : Finset (Finset (Fin 5)) :=
  (thresholdSigns (marginGap exampleLeftMargins exampleRightMargins ∘ exampleAxes)
    (2 * (10 : ℤ) - baseCapacity exampleLeftMargins exampleRightMargins)).image posSet

private theorem shifted_rejected : ¬ scoreArena.Law shifted := by
  intro h
  have hsub : exampleCover ⊆ feasibleSets := by decide
  have hgen : ∀ S ∈ feasibleSets, ∃ U ∈ exampleCover, U ⊆ S := by decide
  have hM : exampleCover.Nonempty := by decide
  have hm : exampleCover.card ≤ 5 := by decide
  obtain ⟨hS, x, hx, hmax, hp, hu⟩ := rectangle_loss_attained
  have hshape := (rectangle_exceptional_shape_iff exampleLeftMargins exampleRightMargins
    10 5 exampleAxes exampleCover hM hm hsub hgen hS x hx hmax).mp (by linarith only [hp, hu])
  have hwrong := (h exampleLeftMargins exampleRightMargins
    10 5 exampleAxes exampleCover hM hm hsub hgen hS x hx hmax).mpr hshape
  simp only [shifted, scoreSignature, realize] at hwrong
  linarith only [hp, hu, hwrong]

def scoreFamily : Registration scoreArena (type_of% @rectangle_exceptional_shape_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rectangle_exceptional_shape_iff, shifted, shifted_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ shifted_rejected
  dependence := fun _ => ⟨(), 0, 1, by simp [actual, scoreSignature, realize]⟩

def scoreRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rectangle_exceptional_shape_iff) (Realization scoreSignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Polycubes.FiveRowEquality.rectangle_exceptional_shape_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FiveRowEquality.scoreFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scoreArena⟩
  objectArena := .source ⟨scoreArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scoreArena ⟨scoreFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature (fun _ _ n => (n : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FiveRowEquality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.FiveRowEquality
