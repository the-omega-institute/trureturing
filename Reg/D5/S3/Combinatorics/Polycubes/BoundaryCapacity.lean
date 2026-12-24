import D5.S3.Combinatorics.Polycubes.BoundaryCapacity
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound capacity and odd-width timing readouts. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.BoundaryCapacity

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.BoundaryCapacity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def one : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def seven : Realization signature :=
  realize signature (fun _ _ _ => 7) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev capacityArena : Arena where
  signature := signature
  Law R :=
    ∀ {d w : ℕ}, 0 < w → ∀ (left right : Fin d → ℕ) (D : ℕ),
      (D ≤ capacitySum left right →
        ∃ S : Set (Offset d), (∀ s ∈ S, coarseBox left right s) ∧ Closest S D ∧
          ∀ n, FullAfter left right w S n ↔ threshold (bilateralAxes left right).card w D ≤ n) ∧
      (Even w → (∃ S : Set (Offset d), (∀ s ∈ S, coarseBox left right s) ∧ Closest S D ∧
        FullAfter left right w S (threshold (bilateralAxes left right).card w D)) →
        R.readout () () D ≤ capacitySum left right)

private theorem capacity_rejected : ¬ capacityArena.Law one := by
  intro h
  let L : Fin 1 → ℕ := fun _ => 0
  have hc : capacitySum L L = 0 := by decide
  have hex := (capacity_criterion (w := 2) (by decide) L L 0).1 (by simp [hc])
  have witness : ∃ S : Set (Offset 1), (∀ s ∈ S, coarseBox L L s) ∧ Closest S 0 ∧
      FullAfter L L 2 S (threshold (bilateralAxes L L).card 2 0) := by
    obtain ⟨S, hS, hD, hF⟩ := hex
    exact ⟨S, hS, hD, (hF _).mpr le_rfl⟩
  have bad := (h (w := 2) (by decide) L L 0).2 (by decide) witness
  change 1 ≤ capacitySum L L at bad
  omega

def capacityFamily : Registration capacityArena (type_of% @capacity_criterion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@capacity_criterion, one, capacity_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ capacity_rejected
  dependence := depends

private abbrev oddArena : Arena where
  signature := signature
  Law R :=
    ∃ (left right : Fin 2 → ℕ) (S : Set (Offset 2)),
      (∀ s ∈ S, coarseBox left right s) ∧ Closest S 3 ∧
      capacitySum left right = 2 ∧ (bilateralAxes left right).card = 2 ∧
      ∀ n, FullAfter left right 3 S n ↔ 7 ≤ R.readout () () n

private theorem odd_rejected : ¬ oddArena.Law seven := by
  rintro ⟨left, right, S, hS, hD, _, hk, hf⟩
  have hfull := (hf 0).mpr (show 7 ≤ 7 from le_rfl)
  have bad := (actual_bounds (w := 3) (by decide) left right S hS 3 hD).1 0 hfull
  rw [hk] at bad
  exact (by decide : ¬ threshold 2 3 3 ≤ 0) bad

def oddFamily : Registration oddArena (type_of% odd_counterexample) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨odd_counterexample, seven, odd_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ odd_rejected
  dependence := depends

def capacityRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@capacity_criterion) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.BoundaryCapacity.capacity_criterion.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.BoundaryCapacity.capacityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨capacityArena⟩
  objectArena := .source ⟨capacityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source capacityArena ⟨capacityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.BoundaryCapacity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def oddRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@odd_counterexample) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.BoundaryCapacity.odd_counterexample.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.BoundaryCapacity.oddFamily
  realizationSource := none
  generated := false
  arena := .source ⟨oddArena⟩
  objectArena := .source ⟨oddArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source oddArena ⟨oddFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.BoundaryCapacity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "body", "arg", "arg",
        "arg", "arg", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev allocationArena : Arena where
  signature := signature
  Law R := ∀ {ι : Type} [Fintype ι] (B : Finset ι) (capacity : ι → ℕ),
    (∀ i ∈ B, 0 < capacity i) → ∀ n : ℕ, n ≤ ∑ i, capacity i →
    ∃ a : ι → ℕ, (∀ i, a i ≤ capacity i) ∧ ∑ i, a i = R.readout () () n ∧
      (B.filter (fun i => a i ≠ 0)).card = min B.card n

private theorem allocation_rejected : ¬ allocationArena.Law one := by
  intro h
  let B : Finset (Fin 0) := ∅
  let capacity : Fin 0 → ℕ := fun _ => 0
  obtain ⟨a,_,hs,_⟩ := h B capacity (fun i => Fin.elim0 i) 0 (Nat.zero_le _)
  change (∑ i, a i) = 1 at hs
  simp at hs

def allocationFamily : Registration allocationArena (type_of% @allocate_with_support) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@allocate_with_support, one, allocation_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ allocation_rejected
  dependence := depends

def allocationRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@allocate_with_support) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.BoundaryCapacity.allocate_with_support.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.BoundaryCapacity.allocationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨allocationArena⟩
  objectArena := .source ⟨allocationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source allocationArena ⟨allocationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.BoundaryCapacity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Polycubes.BoundaryCapacity
