import D5.S3.Combinatorics.Polycubes.FourPatternParityFill
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Dependent readouts for the score and rounding laws. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.FourPatternParityFill

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.FourPatternParityFill
open _root_.D5.S3.Combinatorics.Polycubes.FourPatternStar
open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.ParityScoreRounding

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
    (M : Finset (Finset (Fin k))) (_ : M.card = 4) (_ : (mixed M).card ≤ 4)
    (_ : ∀ S ∈ M, ∀ U ∈ M, S ⊆ U → S = U),
    let signs := thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)
    let F := signs.image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℝ := coefficient S.val W.val
    let offset (S : M) : ℝ := (∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W : ℤ)
    let K := boundedScore (fun i : mixed M => (low M r i.val : ℝ))
      (fun i : mixed M => (high M r i.val : ℝ)) a offset
    let sharp := starParityObstruction M r
    let rows (p : mixed M ≃ Fin 4) := M.image (fun S => (FourPatternIncidence.rowOf M S).map p.toEmbedding)
    let IsStar (p : mixed M ≃ Fin 4) := rows p = FourPatterns.starAndTriple
    (mixed M).card = 4 ∧ (bilateralAxes L R).card < D ∧ ∃ hS : (signFamily L R D).Nonempty,
      ∃ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) ∧
        (gridLevel (signFamily L R D) hS r : ℝ) ≤ x none ∧
        x none ≤ T.readout () () (gridLevel (signFamily L R D) hS r) + 3/2 ∧
        (x none = (gridLevel (signFamily L R D) hS r : ℝ) + 3/2 ↔ sharp) ∧
        (¬ sharp → x none ≤ (gridLevel (signFamily L R D) hS r : ℝ) + 1) ∧
        (r < 2 ∨ (r % 2 = 0 ∧ ∃ A B : M, ∀ W : mixed M, A.val ∉ W.val ∨ B.val ∉ W.val) →
          x none = (gridLevel (signFamily L R D) hS r : ℝ)) ∧
        (∀ p : mixed M ≃ Fin 4, IsStar p →
          let n (i : Fin 4) := (axesAt M (p.symm i).val).card
          let L₁ := leafFloor r n
          ∀ S : M, x none = offset S + starReal r L₁ ∧
            (gridLevel (signFamily L R D) hS r : ℝ) = offset S + (starGrid r L₁:ℝ)) ∧
        ((∃ p, rows p = FourPatterns.singletonRows) →
          x none = (gridLevel (signFamily L R D) hS r : ℝ)) ∧
        (r%2 = 0 →
          ((∃ p, IsStar p) → x none - (gridLevel (signFamily L R D) hS r : ℝ) = ((r/2)%2 : ℕ)) ∧
          ((¬ ∃ p, IsStar p) → x none = (gridLevel (signFamily L R D) hS r : ℝ))) ∧
        (∀ p : mixed M ≃ Fin 4, rows p = FourPatterns.triangleAndSingleton →
          r%2 = 1 →
            let n (i : Fin 4) := (axesAt M (p.symm i).val).card
            let L₁ := leafFloor r n
            ∀ S : M, x none = offset S - L₁ - (if r = 1 then 1 else 0) ∧
              (gridLevel (signFamily L R D) hS r : ℝ) = offset S - L₁ - 1)

private def left : Fin 4 → ℕ := fun _ => 1
private def right : Fin 4 → ℕ := ![3,2,2,2]

private def axes : Fin 4 ≃ Axis left right where
  toFun i := ⟨i, by fin_cases i <;> decide⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private def cover : Finset (Finset (Fin 4)) := {{0,1},{0,2},{0,3},{1,2,3}}
private def feasibleSets : Finset (Finset (Fin 4)) :=
  (thresholdSigns (marginGap left right ∘ axes)
    (2 * (7 : ℤ) - baseCapacity left right)).image posSet

private theorem decreased_grid_fails : ¬ rectangleArena.Law decreasedGrid := by
  intro h
  have hsub : cover ⊆ feasibleSets := by decide
  have hcover : ∀ S ∈ feasibleSets, ∃ U ∈ cover, U ⊆ S := by decide
  obtain ⟨_, _, _, _, _, _, hlo, hhi, _, _, _, _, _, _, _⟩ :=
    h left right 7 3 axes cover (by decide) (by decide) (by decide) hsub hcover
  norm_num [decreasedGrid, castSignature, realize] at hhi
  linarith only [hlo, hhi]

def rectangleFamily : Registration rectangleArena (type_of% @rectangle_four_patterns) where
  actual := castActual
  bridge := Iff.rfl
  variation := ⟨@rectangle_four_patterns, decreasedGrid, decreased_grid_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ decreased_grid_fails
  dependence := castDepends

def rectangleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rectangle_four_patterns) (Realization castSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FourPatternParityFill.rectangle_four_patterns.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FourPatternParityFill.rectangleFamily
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
    owner := `D5.S3.Combinatorics.Polycubes.FourPatternParityFill
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "arg", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
end Reg.D5.S3.Combinatorics.Polycubes.FourPatternParityFill
