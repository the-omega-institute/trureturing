import D5.S3.Analytic.Asymptotics.ArcMomentBoundary
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The square root gives the imaginary height of the two arc endpoints. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.ArcMomentBoundary
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

namespace Reg.D5.S3.Analytic.Asymptotics.ArcMomentBoundary

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ c => Real.sqrt (1 - c ^ 2)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arcLaw (R : Realization signature) : Prop :=
  ∀ x y c : ℝ, x ^ 2 + y ^ 2 < 1 → c < x →
      let height := R.readout () () c
      let q := x - c
      let A := 2 * q * x + (1 - x ^ 2 - y ^ 2)
      let B := 2 * q * y
      let H := Real.sqrt (A ^ 2 + B ^ 2)
      let a := A / H
      let b := B / H
      2 * q ≤ H →
      (∀ {ι : Type u} [Fintype ι] (w u v : ι → ℝ), ArcFit x y c w u v →
        (H - 2 * q) ^ 2 ≤ squaredMismatch x y w u v ∧
        (squaredMismatch x y w u v = (H - 2 * q) ^ 2 ↔
          ∀ i, 0 < w i → u i = c ∨ (u i = a ∧ v i = b))) ∧
      ∃ w : Fin 3 → ℝ, ArcFit x y c w ![a, c, c] ![b, height, -height] ∧
        squaredMismatch x y w ![a, c, c] ![b, height, -height] = (H - 2 * q) ^ 2

private abbrev arena : Arena := ⟨signature, arcLaw.{u}⟩

private theorem erased_fails : ¬ (arena.{u}).Law erased := by
  intro law
  obtain ⟨w, hfit, _⟩ := (law 0 0 (-1/4) (by norm_num) (by norm_num)
    (by norm_num)).2
  have hu := (hfit.support (1 : Fin 3)).2
  norm_num [erased, realize] at hu

def source : Registration arena.{u} (type_of% @nearest_arc_residual.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nearest_arc_residual.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change Real.sqrt (1 - 0 ^ 2) ≠ Real.sqrt (1 - 1 ^ 2)
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nearest_arc_residual.{u}) (Realization signature) Unit Unit where
  unitName := `ArcMomentBoundary.nearest_arc_residual.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.ArcMomentBoundary.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => Real.sqrt (1 - c ^ 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.ArcMomentBoundary
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.ArcMomentBoundary
