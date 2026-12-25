import D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The all-radius bound and attaining rectangle read their original grid scores. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding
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
    ∃ hS : (signFamily L R D).Nonempty,
      ∃ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) ∧
        let P := T.readout () () (gridLevel (signFamily L R D) hS r)
        0 ≤ x none - P ∧ x none - P ≤ 7 / 3

private def margins : Fin 2 → ℕ := fun _ => 1

private def axes : Fin 2 ≃ Axis margins margins where
  toFun i := ⟨i, by fin_cases i <;> decide⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private def cover : Finset (Finset (Fin 2)) := {∅, {0}, {1}, Finset.univ}

private def feasibleSets : Finset (Finset (Fin 2)) :=
  (thresholdSigns (marginGap margins margins ∘ axes)
    (2 * (2 : ℤ) - baseCapacity margins margins)).image posSet

private theorem shifted_rejected : ¬ scoreArena.Law shifted := by
  intro h
  have he : cover = feasibleSets := by decide
  have hsub : cover ⊆ feasibleSets := he ▸ Finset.Subset.rfl
  have hgen : ∀ S ∈ feasibleSets, ∃ U ∈ cover, U ⊆ S := by decide
  have hn : cover.Nonempty := by decide
  have hc : cover.card ≤ 5 := by decide
  obtain ⟨hs, x, hx, hopt, _, hu⟩ :=
    h margins margins 2 0 axes cover hn hc hsub hgen
  obtain ⟨ht, y, hy, hyopt, hlo, _⟩ :=
    rectangle_sharp_loss margins margins 2 0 axes cover hn hc hsub hgen
  have heq : x none = y none := le_antisymm
    (hyopt x (mem_extremePoints_iff_left.mp hx).1)
    (hopt y (mem_extremePoints_iff_left.mp hy).1)
  simp only [shifted, scoreSignature, realize] at hu
  rw [heq] at hu
  linarith only [hlo, hu]

def scoreFamily : Registration scoreArena (type_of% @rectangle_sharp_loss) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rectangle_sharp_loss, shifted, shifted_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ shifted_rejected
  dependence := fun _ => ⟨(), 0, 1, by simp [actual, scoreSignature, realize]⟩

def scoreRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rectangle_sharp_loss) (Realization scoreSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding.rectangle_sharp_loss.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding.scoreFamily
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
    owner := `D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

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
  unitName := `D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding.rectangle_loss_attained.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding.attainingFamily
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
    owner := `D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding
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
end Reg.D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding
