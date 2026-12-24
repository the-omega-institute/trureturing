import D5.S3.Combinatorics.Polycubes.FourRowParityFill
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Dependent readouts for the score and rounding laws. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.FourRowParityFill

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

open _root_.D5.S3.Combinatorics.Polycubes.FourRowParityFill
open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.ParityScoreRounding

universe u v

private abbrev offsetSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)

private def offsetActual : Realization offsetSignature :=
  realize offsetSignature (fun _ _ v => v) (fun e => nomatch e)

private def offsetDecrease : Realization offsetSignature :=
  realize offsetSignature (fun _ _ v => v - 1) (fun e => nomatch e)

private abbrev scoreArena : Arena where
  signature := offsetSignature
  Law T := ∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] [Nonempty κ]
    (l u : ι → ℤ) (a : κ → ι → ℝ) (c : κ → ℝ)
    (_ : ∀ i, l i ≤ u i) (_ : ∀ i, (u i - l i) % 2 = 0)
    (_ : 1 < Fintype.card κ → ∀ j i, l i < u i → |a j i| ≤ 1)
    (_ : Fintype.card κ = 3 ∨ Fintype.card κ = 4 →
      ∀ j i, l i < u i → a j i = 1 ∨ a j i = -1),
    let m := Fintype.card κ
    let cap := if m = 4 then 2 else if m = 3 then 1 else m - 1
    let loss := min (univ.filter (fun i => l i < u i)).card cap
    ∃ x ∈ (boundedScore (fun i => l i) (fun i => u i) a c).extremePoints ℝ,
      (∀ y ∈ boundedScore (fun i => l i) (fun i => u i) a c, y none ≤ x none) ∧
      ∃ z : ι → ℤ, (∀ i, parityOK (l i) (u i) (z i)) ∧
        (Fintype.card κ = 1 → ∀ i, (z i : ℝ) = x (some i)) ∧
        ∀ j, x none - (loss : ℝ) ≤ T.readout () () (c j) + ∑ i, a j i * (z i : ℝ)

private theorem decreased_offset_fails : ¬ scoreArena.{u,v}.Law offsetDecrease := by
  intro h
  let lo : ULift.{u} (Fin 0) → ℤ := isEmptyElim
  let a : ULift.{v} (Fin 4) → ULift.{u} (Fin 0) → ℝ := fun _ => isEmptyElim
  obtain ⟨x, _, hmax, z, _, _, hrows⟩ :=
    h lo lo a (fun _ => 0) (fun i => isEmptyElim i) (fun i => isEmptyElim i)
      (fun _ _ i => isEmptyElim i) (fun _ _ i => isEmptyElim i)
  have hzero : (fun _ : Option (ULift.{u} (Fin 0)) => (0 : ℝ)) ∈
      boundedScore (fun i => lo i) (fun i => lo i) a (fun _ => 0) := by
    simp [boundedScore]
  have hopt := hmax _ hzero
  have hrow := hrows (ULift.up 0)
  norm_num [offsetDecrease, offsetSignature, realize] at hrow
  linarith

def scoreFamily : Registration scoreArena.{u,v} (type_of% @four_row_parity_approximation.{u,v}) where
  actual := offsetActual
  bridge := Iff.rfl
  variation := ⟨@four_row_parity_approximation, offsetDecrease, decreased_offset_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ decreased_offset_fails
  dependence := fun _ => ⟨(), 0, 1, by simp [offsetActual, offsetSignature, realize]⟩

def scoreRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_row_parity_approximation.{u,v}) (Realization offsetSignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Polycubes.FourRowParityFill.four_row_parity_approximation.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FourRowParityFill.scoreFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scoreArena.{u, v}⟩
  objectArena := .source ⟨scoreArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scoreArena.{u, v} ⟨scoreFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize offsetSignature (fun _ _ v => v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FourRowParityFill
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "body",
        "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev castSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℝ)

private def castActual : Realization castSignature :=
  realize castSignature (fun _ _ v => (v : ℝ)) (fun e => nomatch e)

private theorem castDepends : ObservationalDependence castSignature castActual := by
  intro i
  exact ⟨(), 0, 1, by simp [castActual, castSignature, realize]⟩

private def decreasedGrid : Realization castSignature :=
  realize castSignature (fun _ _ v => (v : ℝ) - 3) (fun e => nomatch e)

private abbrev rectangleArena : Arena where
  signature := castSignature
  Law T := ∀ {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R)
    (M : Finset (Finset (Fin k))) (_ : M.Nonempty) (_ : M.card ≤ 4),
    let signs := thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)
    let F := signs.image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℝ := coefficient S.val W.val
    let offset (S : M) : ℝ := (∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W : ℤ)
    let cap := if M.card = 4 ∧ ¬ ∃ S ∈ M, ∃ U ∈ M, S ⊂ U then 2
      else if M.card = 1 then 0 else 1
    let K := boundedScore (fun i : mixed M => (low M r i.val : ℝ))
      (fun i : mixed M => (high M r i.val : ℝ)) a offset
    ∃ hS : (signFamily L R D).Nonempty,
      ∃ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) ∧
        (gridLevel (signFamily L R D) hS r : ℝ) ≤ x none ∧
        x none ≤ T.readout () () (gridLevel (signFamily L R D) hS r) +
          (if r < 2 ∨ (r % 2 = 0 ∧ ∃ A B : M, ∀ W : mixed M, A.val ∉ W.val ∨ B.val ∉ W.val) ∨
            (∃ S ∈ M, ∀ W : mixed M, S ∉ W.val) then 0 else min (mixed M).card cap : ℕ)

private def margins : Fin 2 → ℕ := fun _ => 1

private def axes : Fin 2 ≃ Axis margins margins where
  toFun i := ⟨i, by fin_cases i <;> decide⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private def cover : Finset (Finset (Fin 2)) := {∅,{0},{1},Finset.univ}
private def feasibleSets : Finset (Finset (Fin 2)) :=
  (thresholdSigns (marginGap margins margins ∘ axes)
    (2 * (2 : ℤ) - baseCapacity margins margins)).image posSet

private theorem decreased_grid_fails : ¬ rectangleArena.Law decreasedGrid := by
  intro h
  have hexact : cover = feasibleSets := by decide
  have hcover : ∀ S ∈ feasibleSets, ∃ U ∈ cover, U ⊆ S := by decide
  have hcard : cover.card ≤ 4 := by decide
  obtain ⟨_, x, _, _, hlo, hhi⟩ :=
    h margins margins 2 0 axes cover (by decide) hcard
      (hexact ▸ Finset.Subset.rfl) hcover
  norm_num [decreasedGrid, castSignature, realize] at hhi
  linarith only [hlo, hhi]

def rectangleFamily : Registration rectangleArena (type_of% @four_group_rounding) where
  actual := castActual
  bridge := Iff.rfl
  variation := ⟨@four_group_rounding, decreasedGrid, decreased_grid_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ decreased_grid_fails
  dependence := castDepends

def rectangleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_group_rounding) (Realization castSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FourRowParityFill.four_group_rounding.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FourRowParityFill.rectangleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rectangleArena⟩
  objectArena := .source ⟨rectangleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rectangleArena ⟨rectangleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize castSignature (fun _ _ v => (v : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FourRowParityFill
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
end Reg.D5.S3.Combinatorics.Polycubes.FourRowParityFill
