import LeanInformationAuditInterface.Contract.Registration
import D5.S3.ArithSums.ShiftedFloorProductGrowth
import Reg.Support.SingleDependentReadout

/-! # Source-bound audit of shifted floor product growth -/

open _root_.D5.S3.ArithSums.ShiftedFloorProductGrowth
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.ArithSums.ShiftedFloorProductGrowth

noncomputable section

namespace LogIdentity

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ r k => triangle r k) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (r k : ℕ), k ≤ r / 2 →
    Real.log (R.readout () r k : ℝ) =
      ∑' i : ℕ, ((min k (r / (i + 3)) : ℕ) : ℝ) * beta i

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h 0 0 (by decide)
  norm_num [rejected, realize, Real.log_eq_zero] at hzero

def evidence : Registration arena (type_of% (@log_identity)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨log_identity, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    change ObservationalDependence signature actual
    intro i
    refine ⟨4, 0, 1, ?_⟩
    change triangle 4 0 ≠ triangle 4 1
    decide

end LogIdentity

namespace FullRowGrowth

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ r => fullRow r) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := HasSum (fun i : ℕ => beta i / ((i : ℝ) + 3)) d ∧
    (∀ r : ℕ, Real.log (R.readout () () r : ℝ) ≤ (r : ℝ) * d) ∧
    Tendsto (fun r : ℕ => Real.log (fullRow r : ℝ) / r) atTop (𝓝 d)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h.2.1 0
  have hle : Real.log (2 : ℝ) ≤ 0 := by simpa [rejected, realize] using hzero
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).not_ge hle

def evidence : Registration arena (type_of% (@fullRow_growth)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fullRow_growth, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    change ObservationalDependence signature actual
    intro i
    refine ⟨(), 0, 4, ?_⟩
    change fullRow 0 ≠ fullRow 4
    decide

end FullRowGrowth

namespace Radii

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => rowSum n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R :=
    (FormalMultilinearSeries.ofScalars ℝ (fun n => (R.readout () () n : ℝ))).radius =
      ENNReal.ofReal (Real.exp (-d)) ∧
    (FormalMultilinearSeries.ofScalars ℝ (fun n => (antidiagonalSum n : ℝ))).radius =
      ENNReal.ofReal (Real.exp (-((3 / 4) * d)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let p := FormalMultilinearSeries.ofScalars ℝ (fun _ : ℕ => (0 : ℝ))
  have hp : p.radius = ⊤ :=
    p.radius_eq_top_of_eventually_eq_zero
      (Eventually.of_forall fun n => FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero ℝ rfl)
  have he : p.radius = ENNReal.ofReal (Real.exp (-d)) := by
    simpa [rejected, realize] using h.1
  rw [hp] at he
  exact ENNReal.ofReal_ne_top he.symm

def evidence : Registration arena (type_of% (@generating_function_radii)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨generating_function_radii, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    change ObservationalDependence signature actual
    intro i
    refine ⟨(), 0, 2, ?_⟩
    change rowSum 0 ≠ rowSum 2
    decide

end Radii

namespace BorderRoots

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ r => fullRow r) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R :=
    Tendsto (fun n : ℕ => (R.readout () () (2 * n) : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (Real.exp (2 * d))) ∧
    Tendsto (fun n : ℕ => (fullRow (2 * n + 1) : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (Real.exp (2 * d)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz : Tendsto (fun n : ℕ => (0 : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 0) := by
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (Real.zero_rpow (by
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      positivity)).symm
  have he := tendsto_nhds_unique h.1 (by simpa [rejected, realize] using hz)
  exact (Real.exp_pos (2 * d)).ne' he

def evidence : Registration arena (type_of% (@border_root_limits)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨border_root_limits, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    change ObservationalDependence signature actual
    intro i
    refine ⟨(), 0, 4, ?_⟩
    change fullRow 0 ≠ fullRow 4
    decide

end BorderRoots

def registration_log_identity : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@log_identity)
    (type_of% (realize LogIdentity.signature (fun _ r k => triangle r k) (fun e => nomatch e)))
    Unit Unit := {
  unitName := `D5.S3.ArithSums.ShiftedFloorProductGrowth.log_identity.information_unit
  realizationName := `Reg.D5.S3.ArithSums.ShiftedFloorProductGrowth.LogIdentity.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨LogIdentity.arena⟩
  objectArena := .source ⟨LogIdentity.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source LogIdentity.arena ⟨LogIdentity.evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize LogIdentity.signature (fun _ r k => triangle r k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ArithSums.ShiftedFloorProductGrowth
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def registration_fullRow_growth : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@fullRow_growth)
    (type_of% (realize FullRowGrowth.signature (fun _ _ r => fullRow r) (fun e => nomatch e)))
    Unit Unit := {
  unitName := `D5.S3.ArithSums.ShiftedFloorProductGrowth.fullRow_growth.information_unit
  realizationName := `Reg.D5.S3.ArithSums.ShiftedFloorProductGrowth.FullRowGrowth.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨FullRowGrowth.arena⟩
  objectArena := .source ⟨FullRowGrowth.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FullRowGrowth.arena ⟨FullRowGrowth.evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FullRowGrowth.signature (fun _ _ r => fullRow r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ArithSums.ShiftedFloorProductGrowth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def registration_generating_function_radii : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@generating_function_radii)
    (type_of% (realize Radii.signature (fun _ _ n => rowSum n) (fun e => nomatch e)))
    Unit Unit := {
  unitName := `D5.S3.ArithSums.ShiftedFloorProductGrowth.generating_function_radii.information_unit
  realizationName := `Reg.D5.S3.ArithSums.ShiftedFloorProductGrowth.Radii.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨Radii.arena⟩
  objectArena := .source ⟨Radii.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Radii.arena ⟨Radii.evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Radii.signature (fun _ _ n => rowSum n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ArithSums.ShiftedFloorProductGrowth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def registration_border_root_limits : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@border_root_limits)
    (type_of% (realize BorderRoots.signature (fun _ _ r => fullRow r) (fun e => nomatch e)))
    Unit Unit := {
  unitName := `D5.S3.ArithSums.ShiftedFloorProductGrowth.border_root_limits.information_unit
  realizationName := `Reg.D5.S3.ArithSums.ShiftedFloorProductGrowth.BorderRoots.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨BorderRoots.arena⟩
  objectArena := .source ⟨BorderRoots.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source BorderRoots.arena ⟨BorderRoots.evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BorderRoots.signature (fun _ _ r => fullRow r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ArithSums.ShiftedFloorProductGrowth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "fn", "arg", "body", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.ArithSums.ShiftedFloorProductGrowth
