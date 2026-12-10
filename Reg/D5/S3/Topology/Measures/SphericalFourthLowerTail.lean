import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthLowerTail
import Reg.Support.SingleDependentReadout

/-! Registrations of the simplex energy readout in the lower threshold supports. -/

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Topology.Measures.SphericalFourthTail
open _root_.D5.S3.Topology.Measures.SphericalFourthLowerTail

namespace Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail

noncomputable section

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  ℕ (fun d => Fin d → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ d y => energy (d := d) y) (fun e => nomatch e)

def zeroEnergy : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨1, fun _ => 0, fun _ => 1, ?_⟩
  cases role
  change energy (fun _ : Fin 1 => (0 : ℝ)) ≠ energy (fun _ : Fin 1 => (1 : ℝ))
  norm_num [energy]

private theorem one_simplex : simplex (fun _ : Fin 1 => (1 : ℝ)) := by
  constructor <;> simp

namespace LowEnergy

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {t : ℝ} {y : Fin d → ℝ}, simplex y → (d : ℝ) * t < 1 →
    ∀ (s : Finset (Fin d)), (∀ i ∈ s, y i ≤ t) →
      s.card < d ∧ lowerEnergy d t s.card ≤ R.readout () d y ∧
        ((∃ i ∈ s, y i < t) → lowerEnergy d t s.card < R.readout () d y)

private theorem rejected_fails : ¬ arena.Law zeroEnergy := by
  intro h
  have hbad := (h (t := 0) one_simplex (by norm_num) ∅ (by simp)).2.1
  change lowerEnergy 1 0 (∅ : Finset (Fin 1)).card ≤ 0 at hbad
  norm_num [lowerEnergy] at hbad

def family : Registration arena (type_of% @low_energy) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@low_energy, zeroEnergy, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroEnergy rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@low_energy) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthLowerTail.low_energy "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.LowEnergy.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d y => energy (d := d) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
        stateBinder := 2, functionOperand := false, stateOperand := none, booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "body", "arg"]
        stateBinder := 2, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LowEnergy

namespace AdjacentSupport

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d j : ℕ} {t : ℝ} {y : Fin d → ℝ},
    simplex y → (d : ℝ) * t < 1 → j + 1 < d →
    ∀ (s : Finset (Fin d)), (∀ i ∈ s, y i ≤ t) →
      let Δ := lowerEnergy d t (j+1) - lowerEnergy d t j
      let line := (d : ℝ) - j - (R.readout () d y - lowerEnergy d t j) / Δ
      0 < Δ ∧ line ≤ (d : ℝ) - s.card ∧
        ((∃ i ∈ s, y i < t) → line < (d : ℝ) - s.card)

private theorem rejected_fails : ¬ arena.Law zeroEnergy := by
  intro h
  have hy : simplex (fun _ : Fin 2 => (1 / 2 : ℝ)) := by
    constructor
    · intro i
      norm_num
    · norm_num
  have hbad := (h (j := 0) (t := 0) hy (by norm_num) (by decide) ∅ (by simp)).2.1
  change (2 : ℝ) - 0 - (0 - lowerEnergy 2 0 0) /
    (lowerEnergy 2 0 1 - lowerEnergy 2 0 0) ≤ 2 - ((∅ : Finset (Fin 2)).card : ℝ) at hbad
  norm_num [lowerEnergy] at hbad

def family : Registration arena (type_of% @low_adjacent_support) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@low_adjacent_support, zeroEnergy, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroEnergy rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@low_adjacent_support) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthLowerTail.low_adjacent_support "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.AdjacentSupport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d y => energy (d := d) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "value", "arg", "fn", "arg", "fn", "arg"]
        stateBinder := 3, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AdjacentSupport

namespace CappedEnergy

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {t : ℝ} {y : Fin d → ℝ}, simplex y → 0 < t → t ≤ 1 →
    (∀ i, y i ≤ t) → R.readout () d y ≤ upperEnergy t (maxCount d t + 1) ∧
      ((∀ i, y i < t) → R.readout () d y < upperEnergy t (maxCount d t + 1))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hbad := (h (t := 1) one_simplex (by norm_num) le_rfl (fun _ => le_rfl)).1
  change (2 : ℝ) ≤ upperEnergy 1 (maxCount 1 1 + 1) at hbad
  norm_num [upperEnergy, maxCount, Nat.findGreatest_succ] at hbad

def family : Registration arena (type_of% @capped_energy) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@capped_energy, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@capped_energy) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthLowerTail.capped_energy "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.CappedEnergy.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d y => energy (d := d) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
        stateBinder := 2, functionOperand := false, stateOperand := none, booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "fn", "arg"]
        stateBinder := 2, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CappedEnergy

end
end Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail
