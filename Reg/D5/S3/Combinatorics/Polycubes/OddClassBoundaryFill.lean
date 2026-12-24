import D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source readout evidence for the odd-radius readout. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ h => h) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 0, 1, by simp [actual, signature, realize]⟩

private abbrev boundaryArena : Arena where
  signature := signature
  Law T := ∀ {d k : ℕ} (L R : Fin d → ℕ) (D h : ℕ)
    (e : Fin k ≃ Axis L R) (_ : (bilateralAxes L R).card ≤ D)
    (hS : (signFamily L R D).Nonempty) (A B : Finset (Fin k))
    (_ : ¬ A ⊆ B) (_ : ¬ B ⊆ A) (_ : (A \ B).card ≤ (B \ A).card)
    (_ : ∀ S, 2 * (D : ℤ) - baseCapacity L R ≤
        2 * (∑ i ∈ S, marginGap L R (e i)) - ∑ i, marginGap L R (e i) ↔
      A ⊆ S ∨ B ⊆ S),
    let r : ℤ := 2 * (T.readout () () h : ℤ) + 1
    let q : ℤ := (B \ A).card
    let common := (A ∩ B).card * r - (univ \ (A ∪ B)).card
    let M := common - min (q - 1) |q - r|
    let isCutoff (a : ℤ) (t : Axis L R → Fin (2*h+1+1)) :=
      ∀ i, alignedCoordinate t (e i) = if a ≤ marginGap L R (e i) then r else 1
    (A \ B).card = 1 ∧
      gridLevel (signFamily L R D) hS (2*h+1) =
        common - max (q-r) ((q-1) % 2) ∧
      (∀ a t, isCutoff a t → probeMin (signFamily L R D) hS t ≤ M) ∧
      (∃ a t, isCutoff a t ∧ probeMin (signFamily L R D) hS t = M) ∧
      (M = gridLevel (signFamily L R D) hS (2*h+1) ↔
        q ≤ 2 ∨ r ≤ q + ((q-1) % 2))

private def left : Fin 5 → ℕ := fun _ => 1
private def right : Fin 5 → ℕ := ![2, 2, 2, 4, 5]

private def axes : Fin 5 ≃ Axis left right where
  toFun i := ⟨i, by fin_cases i <;> decide⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private def first : Finset (Fin 5) := {3, 4}
private def second : Finset (Fin 5) := {0, 1, 2, 4}

private theorem threshold :
    ∀ S : Finset (Fin 5), 2 * (12 : ℤ) - baseCapacity left right ≤
        2 * (∑ i ∈ S, marginGap left right (axes i)) - ∑ i, marginGap left right (axes i) ↔
      first ⊆ S ∨ second ⊆ S := by
  decide

private theorem reachable : (signFamily left right 12).Nonempty := by
  let σ : Fin 5 → Bool := ![false, false, false, true, true]
  exact ⟨reversedSign left right σ, mem_signFamily.mpr ⟨σ, by unfold feasible; decide, rfl⟩⟩

private theorem boundary_rejected : ¬ boundaryArena.Law zero := by
  intro h
  have signed := (odd_rectangle_cutoffs left right 12 1 axes
    (by decide) reachable first second (by decide) (by decide) (by decide) threshold).2.1
  have altered := (h left right 12 1 axes
    (by decide) reachable first second (by decide) (by decide) (by decide) threshold).2.1
  have hc : (first ∩ second).card = 1 := by decide
  have he : (univ \ (first ∪ second)).card = 0 := by decide
  have hq : (second \ first).card = 3 := by decide
  norm_num [hc, he, hq, zero, signature, realize] at signed altered
  omega

def boundaryFamily : Registration boundaryArena (type_of% @odd_rectangle_cutoffs) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@odd_rectangle_cutoffs, zero, boundary_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ boundary_rejected
  dependence := depends

def boundaryRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@odd_rectangle_cutoffs) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill.odd_rectangle_cutoffs.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill.boundaryFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundaryArena⟩
  objectArena := .source ⟨boundaryArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundaryArena ⟨boundaryFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "value", "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill
