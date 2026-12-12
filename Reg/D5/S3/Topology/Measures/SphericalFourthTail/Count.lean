import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthTail
import Reg.Support.SingleDependentReadout

/-! Escape registrations for the closed coordinate tail count and its endpoint. -/

open LeanInformationAudit
open _root_.D5.S3.Topology.Measures.SphericalFourthTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Topology.Measures.SphericalFourthTail

noncomputable section

namespace Count

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  ℕ (fun _ => ℝ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ d t => maxCount d t) (fun e => nomatch e)

def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def constantThree : Realization signature :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨1, 0, 2, ?_⟩
  cases role
  change maxCount 1 0 ≠ maxCount 1 2
  norm_num [maxCount, Nat.findGreatest_succ]

namespace DimensionBound

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (d : ℕ) (t : ℝ), R.readout () d t ≤ d

private theorem rejected : ¬ arena.Law constantThree := by
  intro h
  have hbad := h 1 0
  change (3 : ℕ) ≤ 1 at hbad
  omega

def family : Registration arena (type_of% @maxCount_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@maxCount_le, constantThree, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantThree rejected
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@maxCount_le) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.maxCount_le "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.Count.DimensionBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d t => maxCount d t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DimensionBound

namespace CountedBound

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {t : ℝ} {y : Fin d → ℝ}, simplex y →
    (counted t y).card ≤ R.readout () d t

private theorem rejected : ¬ arena.Law constantZero := by
  intro h
  have hy : simplex (fun _ : Fin 1 => (1 : ℝ)) := by simp [simplex]
  have hbad := h (t := 1) hy
  change (counted 1 (fun _ : Fin 1 => (1 : ℝ))).card ≤ 0 at hbad
  simp [counted] at hbad

def family : Registration arena (type_of% @counted_card_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@counted_card_le, constantZero, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantZero rejected
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@counted_card_le) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.counted_card_le "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.Count.CountedBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d t => maxCount d t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CountedBound

namespace FeasibleCount

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d j : ℕ} {t : ℝ},
    j ≤ d → (j : ℝ) * t ≤ 1 → j ≤ R.readout () d t

private theorem rejected : ¬ arena.Law constantZero := by
  intro h
  have hbad := h (d := 1) (j := 1) (t := 0) le_rfl (by norm_num)
  change (1 : ℕ) ≤ 0 at hbad
  omega

def family : Registration arena (type_of% @le_maxCount) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@le_maxCount, constantZero, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantZero rejected
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@le_maxCount) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.le_maxCount "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.Count.FeasibleCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d t => maxCount d t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FeasibleCount

namespace DimensionThreshold

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {t : ℝ},
    0 < d → (R.readout () d t < d ↔ 1 / (d : ℝ) < t)

private theorem rejected : ¬ arena.Law constantZero := by
  intro h
  have hbad := (h (d := 1) (t := 0) (by decide)).1 (by decide)
  norm_num at hbad

def family : Registration arena (type_of% @maxCount_lt_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@maxCount_lt_iff, constantZero, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantZero rejected
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@maxCount_lt_iff) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.maxCount_lt_iff "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.Count.DimensionThreshold.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d t => maxCount d t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DimensionThreshold

namespace FinalDenominator

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (d : ℕ) {t : ℝ},
    0 < t → 0 < 2 * t - (R.readout () d t : ℝ) * t ^ 2

private theorem rejected : ¬ arena.Law constantThree := by
  intro h
  have hbad := h 1 (t := 1) zero_lt_one
  change (0 : ℝ) < 2 * 1 - (3 : ℕ) * 1 ^ 2 at hbad
  norm_num at hbad

def family : Registration arena (type_of% @final_den_pos) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@final_den_pos, constantThree, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantThree rejected
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@final_den_pos) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.final_den_pos "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.Count.FinalDenominator.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d t => maxCount d t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FinalDenominator

namespace FinalEndpoint

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (d : ℕ) (t : ℝ),
    1 - upperEnergy t (maxCount d t) =
      ((R.readout () d t : ℝ) - 1) * (2 * t - (maxCount d t : ℝ) * t ^ 2)

private theorem rejected : ¬ arena.Law constantThree := by
  intro h
  have hbad := h 1 1
  change (1 : ℝ) - upperEnergy 1 (maxCount 1 1) =
    ((3 : ℕ) - (1 : ℝ)) * (2 * 1 - (maxCount 1 1 : ℝ) * 1 ^ 2) at hbad
  norm_num [maxCount, Nat.findGreatest_succ, upperEnergy] at hbad

def family : Registration arena (type_of% @final_endpoint) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@final_endpoint, constantThree, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantThree rejected
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@final_endpoint) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.final_endpoint "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.Count.FinalEndpoint.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d t => maxCount d t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FinalEndpoint

end Count

end

end Reg.D5.S3.Topology.Measures.SphericalFourthTail
