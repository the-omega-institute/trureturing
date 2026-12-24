import D5.S3.Analytic.Asymptotics.PhaseResolvedArcThreshold
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The square root of the remaining real radius determines the arc cutoff. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.PhaseResolvedArcThreshold
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

namespace Reg.D5.S3.Analytic.Asymptotics.PhaseResolvedArcThreshold

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ y => Real.sqrt (1-y^2)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arcLaw (R : Realization signature) : Prop :=
  ∀ x y c : ℝ, x^2+y^2 < 1 →
    let root := R.readout () () y
    let edge := (x-root)/2
    (∀ {ι : Type u} [Fintype ι] (w u v : ι → ℝ), ArcPhaseFit c x y w u v →
      c ≤ edge ∧ (c = edge → ∀ i, 0 < w i → u i = c ∨ (u i = x-2*c ∧ v i = y))) ∧
    (c ≤ edge → ∃ w u v : Fin 3 → ℝ, ArcPhaseFit c x y w u v)

private abbrev arena : Arena := ⟨signature, arcLaw.{u}⟩

private theorem erased_fails : ¬ (arena.{u}).Law erased := by
  intro law
  obtain ⟨w, u, v, hfit⟩ := (law 0 0 0 (by norm_num)).2 (by norm_num [erased, realize])
  have heach (i : Fin 3) : w i*u i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hfit.nonneg j) (hfit.support j).1)).mp
      hfit.firstReal i (Finset.mem_univ _)
  have hzero : ∑ i, w i*u i^2 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pow_two, ← mul_assoc, heach, zero_mul]
  rw [hfit.realSquare] at hzero
  norm_num at hzero

def source : Registration arena.{u} (type_of% @phase_resolved_arc_threshold.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@phase_resolved_arc_threshold.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change Real.sqrt (1-0^2) ≠ Real.sqrt (1-1^2)
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@phase_resolved_arc_threshold.{u}) (Realization signature) Unit Unit where
  unitName := `PhaseResolvedArcThreshold.phase_resolved_arc_threshold.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.PhaseResolvedArcThreshold.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => Real.sqrt (1-y^2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.PhaseResolvedArcThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.PhaseResolvedArcThreshold
