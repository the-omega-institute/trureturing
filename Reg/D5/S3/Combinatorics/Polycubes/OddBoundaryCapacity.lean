import D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.BoundaryCapacity
open _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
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

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private theorem emptyAttains : Attains (fun _ : Fin 0 => 0) (fun _ : Fin 0 => 0) 1 0 := by
  exact (capacity_criterion (w := 1) (by decide) _ _ 0).1 (Nat.zero_le _)

private abbrev timingArena : Arena where
  signature := signature
  Law R := ∀ {d w : ℕ}, 0 < w → ∀ (left right : Fin d → ℕ) (D n : ℕ),
    (bilateralAxes left right).card ≤ D →
    ((∃ S : Set (Offset d), (∀ s ∈ S, coarseBox left right s) ∧ Closest S D ∧
      FullAfter left right w S n) ↔
      ∀ t : Point d w, ∃ σ, feasible left right D σ ∧
        w*D ≤ R.readout () () n + ∑ i ∈ bilateralAxes left right, probeValue σ t i)

private theorem timing_rejected : ¬ timingArena.Law one := by
  intro h
  let L : Fin 1 → ℕ := fun _ => 0
  let R : Fin 1 → ℕ := fun _ => 1
  have hk : (bilateralAxes L R).card ≤ 1 := by decide
  have rhs : ∀ t : Point 1 1, ∃ σ, feasible L R 1 σ ∧
      1*1 ≤ 1 + ∑ i ∈ bilateralAxes L R, probeValue σ t i := by
    intro t
    refine ⟨fun _ => true, ?_, by omega⟩
    unfold feasible
    decide
  obtain ⟨S,hS,hD,hF⟩ := (h (w := 1) (by decide) L R 1 0 hk).mpr rhs
  have bad := (actual_bounds (w := 1) (by decide) L R S hS 1 hD).1 0 hF
  have ht : threshold (bilateralAxes L R).card 1 1 = 1 := by decide
  omega

def timingFamily : Registration timingArena (type_of% @timing_criterion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@timing_criterion, one, timing_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ timing_rejected
  dependence := depends

private abbrev probeArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (left right : Fin d → ℕ) (D h : ℕ),
    (bilateralAxes left right).card ≤ D →
    (Attains left right (2*h+1) D ↔ ∀ t : Point d (2*h+1),
      ∃ σ, feasible left right (R.readout () () D) σ ∧ coversProbe left right σ t)

private theorem probe_rejected : ¬ probeArena.Law one := by
  intro h
  let L : Fin 0 → ℕ := fun _ => 0
  have hk : (bilateralAxes L L).card ≤ 0 := by decide
  let t : Point 0 1 := fun i => Fin.elim0 i
  obtain ⟨σ, hσ, _⟩ := (h L L 0 0 hk).mp emptyAttains t
  have bad : feasible L L 1 σ := hσ
  unfold feasible at bad
  simp at bad

def probeFamily : Registration probeArena (type_of% @probe_criterion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@probe_criterion, one, probe_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ probe_rejected
  dependence := depends

private abbrev pairArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (left right : Fin d → ℕ) (D h : ℕ),
    (bilateralAxes left right).card ≤ D →
    (Complementary left right D → Attains left right (2*h+1) D) ∧
    ((∀ i ∈ bilateralAxes left right, left i ≤ right i + h ∧ right i ≤ left i + h) →
      Attains left right (2*h+1) D → Complementary left right (R.readout () () D))

private theorem pair_rejected : ¬ pairArena.Law one := by
  intro h
  let L : Fin 0 → ℕ := fun _ => 0
  have hk : (bilateralAxes L L).card ≤ 0 := by decide
  have hr : ∀ i ∈ bilateralAxes L L, L i ≤ L i + 0 ∧ L i ≤ L i + 0 := fun i => Fin.elim0 i
  obtain ⟨σ,hσ,_⟩ := (h L L 0 0 hk).2 hr emptyAttains
  have bad : feasible L L 1 σ := hσ
  unfold feasible at bad
  simp at bad

def pairFamily : Registration pairArena (type_of% @complementary_criterion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@complementary_criterion, one, pair_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ pair_rejected
  dependence := depends

private abbrev familyArena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ}, 3 ≤ m → ∀ h : ℕ,
    (Attains (fun _ : Fin (m+1) => 1) (Fin.cons m (fun _ : Fin m => 2))
      (2*h+1) (2*m+1) ↔ R.readout () () h < m-1) ∧
    ¬ Complementary (fun _ : Fin (m+1) => 1) (Fin.cons m (fun _ : Fin m => 2)) (2*m+1)

private theorem family_rejected : ¬ familyArena.Law zero := by
  intro h
  have has := (h (m := 3) (by decide) 2).1.mpr (by decide)
  have bad := (family_attainment (m := 3) (by decide) 2).1.mp has
  omega

def thresholdFamily : Registration familyArena (type_of% @family_attainment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@family_attainment, zero, family_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ family_rejected
  dependence := depends

def timingRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@timing_criterion) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity.timing_criterion.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity.timingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨timingArena⟩
  objectArena := .source ⟨timingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source timingArena ⟨timingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def probeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@probe_criterion) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity.probe_criterion.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity.probeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨probeArena⟩
  objectArena := .source ⟨probeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source probeArena ⟨probeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def pairRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@complementary_criterion) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity.complementary_criterion.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity.pairFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pairArena⟩
  objectArena := .source ⟨pairArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairArena ⟨pairFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def thresholdRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@family_attainment) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity.family_attainment.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity.thresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨familyArena⟩
  objectArena := .source ⟨familyArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source familyArena ⟨thresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
