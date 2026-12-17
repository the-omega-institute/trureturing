import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthTail
import Reg.Support.SingleDependentReadout

/-! Source registrations for the count bound, energy step, and mixture weight. -/

open Set MeasureTheory LeanInformationAudit
open _root_.D5.S3.Topology.Measures.SphericalFourthTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Topology.Measures.SphericalFourthTail

noncomputable section

namespace PairCountFeasibility

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  ℕ (fun _ => ℝ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ d t => maxCount d t) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (d : ℕ) (t : ℝ), (R.readout () d t : ℝ) * t ≤ 1

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hbad := h 1 1
  change ((2 : ℕ) : ℝ) * 1 ≤ 1 at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨1, 1, 2, ?_⟩
  cases role
  change maxCount 1 1 ≠ maxCount 1 2
  norm_num [maxCount, Nat.findGreatest_succ]

def family : Registration arena (type_of% @maxCount_mul) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@maxCount_mul, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@maxCount_mul) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthTail.maxCount_mul "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.PairCountFeasibility.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d t => maxCount d t)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairCountFeasibility

namespace PairEnergyStep

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  (Σ _ : ℕ, ℕ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p t => lowerEnergy p.1 t (p.2 + 1) - lowerEnergy p.1 t p.2)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d j : ℕ} {t : ℝ}, j + 1 < d → 1 / (d : ℝ) < t →
    0 < R.readout () ⟨d, j⟩ t

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  exact (lt_irrefl (0 : ℝ)) (h (d := 3) (j := 0) (t := 1 / 2) (by norm_num) (by norm_num))

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨3, 0⟩, 1 / 3, 1 / 2, ?_⟩
  cases role
  change lowerEnergy 3 (1 / 3) (0 + 1) - lowerEnergy 3 (1 / 3) 0 ≠
    lowerEnergy 3 (1 / 2) (0 + 1) - lowerEnergy 3 (1 / 2) 0
  norm_num [lowerEnergy]

def family : Registration arena (type_of% @lowerEnergy_step_pos) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@lowerEnergy_step_pos, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@lowerEnergy_step_pos) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthTail.lowerEnergy_step_pos "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.PairEnergyStep.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p t =>
    lowerEnergy p.1 t (p.2 + 1) - lowerEnergy p.1 t p.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairEnergyStep

namespace PairMixWeight

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p w => (1 - w) * p.1 + w * p.2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b c : ℝ}, c ∈ Icc a b →
    ∃ w ∈ Icc (0 : ℝ) 1, R.readout () ⟨a, b⟩ w = c

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨w, _, hw⟩ := h (a := 1) (b := 1) (c := 1) (by simp)
  exact zero_ne_one (show (0 : ℝ) = 1 from hw)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨0, 1⟩, 0, 1, ?_⟩
  cases role
  change (1 - 0) * (0 : ℝ) + 0 * 1 ≠ (1 - 1) * 0 + 1 * 1
  norm_num

def family : Registration arena (type_of% @mix_parameters) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mix_parameters, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@mix_parameters) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthTail.mix_parameters "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.PairMixWeight.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p w => (1 - w) * p.1 + w * p.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairMixWeight

end

end Reg.D5.S3.Topology.Measures.SphericalFourthTail
