import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Gauge.ThreeContrastGridRadius

/-! Substituting half a grid step underestimates the necessary correction radius. -/

open _root_.D5.S3.Quantum.Gauge.ThreeContrastGridRadius
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Quantum.Gauge.ThreeContrastGridRadius

private abbrev sig := Reg.Support.UniverseSingleReadout.signature
  Unit (fun _ => ℝ) (fun _ => ℝ)

private noncomputable def radius : Realization sig :=
  realize sig (fun _ _ q => 2*q/3) (fun e => nomatch e)

private noncomputable def halfStep : Realization sig :=
  realize sig (fun _ _ q => q/2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (q r : ℝ), 0 < q → (Covers q r ↔ R.readout () () q ≤ r)

private theorem fails : ¬ arena.Law halfStep := by
  intro h
  have hc : Covers 3 (3/2) := (h 3 (3/2) (by norm_num)).2 le_rfl
  obtain ⟨i,j,k,hs,hi,hj,hk⟩ := hc 1 1 (-2) (by norm_num)
  have bound (u : ℤ) (hu : |1 - 3*(u : ℝ)| ≤ 3/2) : u = 0 := by
    obtain ⟨hl,hh⟩ := abs_le.mp hu
    have hL : (-1 : ℝ) < u := by linarith
    have hU : (u : ℝ) < 1 := by linarith
    have hL' : -1 < u := by exact_mod_cast hL
    have hU' : u < 1 := by exact_mod_cast hU
    omega
  have hz : k = 0 := by
    have := bound i hi
    have := bound j hj
    omega
  subst k
  norm_num at hk

private theorem depends : ObservationalDependence sig radius := by
  intro role
  refine ⟨(), 3, 6, ?_⟩
  change (2 * 3 / 3 : ℝ) ≠ 2 * 6 / 3
  norm_num

noncomputable def family : Registration arena (type_of% @covers_iff) where
  actual := radius
  bridge := Iff.rfl
  variation := ⟨@covers_iff, halfStep, fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ fails
  dependence := depends

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@covers_iff) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Gauge.ThreeContrastGridRadius.unit
  realizationName := `Reg.D5.S3.Quantum.Gauge.ThreeContrastGridRadius.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig radius.readout radius.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.ThreeContrastGridRadius
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Gauge.ThreeContrastGridRadius
