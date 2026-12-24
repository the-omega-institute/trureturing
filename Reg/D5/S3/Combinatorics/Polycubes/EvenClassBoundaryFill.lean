import D5.S3.Combinatorics.Polycubes.EvenClassBoundaryFill
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source readout for the even-radius boundary criterion. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.EvenClassBoundaryFill

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.ClassCountFillRate
open _root_.D5.S3.Combinatorics.Polycubes.EvenClassBoundaryFill
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.MultiGapFill
open _root_.D5.S3.Combinatorics.Polycubes.CommonSuffixFill
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => d) (fun e => nomatch e)

private def one : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 0, 1, by simp [actual, signature, realize]⟩

private def emptyMargins : Fin 0 → ℕ := fun i => i.elim0

private theorem emptyDirections : (feasibleVectors emptyMargins emptyMargins 0).Nonempty :=
  ⟨signVector emptyMargins emptyMargins (fun i => i.elim0), _, Nat.zero_le _, rfl⟩

private abbrev boundaryArena : Arena where
  signature := signature
  Law T := ∀ {d k : ℕ} {L R : Fin d → ℕ} (e : Fin k ≃ Axis L R) (D : ℕ)
    (_ : (bilateralAxes L R).card ≤ D) (hne : (feasibleVectors L R D).Nonempty),
    let hA := signFamily_nonempty L R D hne
    ∃ (n : ℕ) (m g : Fin n → ℕ) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k),
      StrictMono g ∧ (∀ j, 0 < m j) ∧ (∀ j i, marginGap L R (e (b ⟨j,i⟩)) = g j) ∧
      let H := 2 * (T.readout () () D : ℤ) - baseCapacity L R
      let C := classCountHull m g H
      let cost (q : Fin n → ℝ) := ∑ j, |2 * q j - (m j : ℝ)|
      let admissible (p : Fin n → ℕ) :=
        (∀ j, p j ≤ m j) ∧ requiredCapacity m g H ≤ ∑ j, g j * p j
      ∃ q ∈ C, (∀ p ∈ C, cost q ≤ cost p) ∧
        ∃ u : ℕ → ℕ, (∀ j ≤ n, (∃ p, admissible p ∧ suffixCount p j = u j) ∧
          ∀ p, admissible p → u j ≤ suffixCount p j) ∧
        let S (j : ℕ) : ℤ := 2 * (u j : ℤ) - suffixCount m j
        (∃ a ≤ n, ∀ j ≤ n, S j ≤ S a) ∧
        ∀ a ≤ n,
          (∀ r : ℕ, Even r → ∃ t : Axis L R → Fin (r + 1),
            (∀ j i, alignedCoordinate t (e (b ⟨j, i⟩)) = if a ≤ j.val then (r : ℤ) else 0) ∧
            probeMin (signFamily L R D) hA t = (r : ℤ) * S a) ∧
          ((∀ r : ℕ, Even r → gridLevel (signFamily L R D) hA r = (r : ℤ) * S a) ↔
            cost q = (S a : ℝ)) ∧
          ∀ r : ℕ, ((bilateralAxes L R).card : ℝ) < r * (cost q - S a) →
            (r : ℤ) * S a < gridLevel (signFamily L R D) hA r

private theorem boundary_rejected : ¬ boundaryArena.Law one := by
  intro h
  let numbering : Fin 0 ≃ Axis emptyMargins emptyMargins := Equiv.equivOfIsEmpty _ _
  obtain ⟨n, m, g, b, _, hm, _, q, hq, _⟩ :=
    h numbering 0 (by decide) emptyDirections
  have : IsEmpty (Fin n) := ⟨fun j => (b ⟨j, ⟨0, hm j⟩⟩).elim0⟩
  have hEmpty : classCountHull m g (2 - baseCapacity emptyMargins emptyMargins) = ∅ := by
    unfold classCountHull
    rw [show {q : Fin n → ℝ | ∃ p : Fin n → ℕ,
      (∀ j, p j ≤ m j) ∧ requiredCapacity m g (2 - baseCapacity emptyMargins emptyMargins) ≤
      ∑ j, g j * p j ∧ q = fun j => (p j : ℝ)} = ∅ by
        ext q
        simp [baseCapacity, requiredCapacity]]
    exact convexHull_empty
  have hMem : q ∈ classCountHull m g (2 - baseCapacity emptyMargins emptyMargins) := hq
  rw [hEmpty] at hMem
  exact hMem

def boundaryFamily : Registration boundaryArena (type_of% @class_boundary_even_criterion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@class_boundary_even_criterion, one, boundary_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ boundary_rejected
  dependence := depends

def boundaryRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@class_boundary_even_criterion) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.EvenClassBoundaryFill.class_boundary_even_criterion.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.EvenClassBoundaryFill.boundaryFamily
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
    owner := `D5.S3.Combinatorics.Polycubes.EvenClassBoundaryFill
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg",
        "value", "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.EvenClassBoundaryFill
