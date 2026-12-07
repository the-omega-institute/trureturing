import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation
open _root_.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionRefutation (B realization)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

noncomputable section

namespace Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation

namespace AuditElevation

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun _ => ℝ → ℝ) (fun _ => ℝ[X])

def actual : Realization signature :=
  realize signature (fun _ p f =>
    realization (p.1 + p.2) (fun k => elevate p.1 p.2 (fun i => f ((i : ℝ) / p.1)) k))
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n d : ℕ) (f : ℝ → ℝ), B n f = R.readout () ⟨n, d⟩ f

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 0 0 (fun _ => 1)
  norm_num [rejected, realize, B, bernsteinPolynomial] at hb

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, 0⟩, fun _ => 0, fun _ => 1, ?_⟩
  change realization (0 + 0) (fun k => elevate 0 0 (fun _ => 0) k) ≠
    realization (0 + 0) (fun k => elevate 0 0 (fun _ => 1) k)
  rw [← degree_elevation 0 0 (fun _ => 0), ← degree_elevation 0 0 (fun _ => 1)]
  norm_num [B, bernsteinPolynomial]

def family : Registration arena (type_of% (@degree_elevation)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@degree_elevation, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@degree_elevation) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation.AuditElevation.unit
  realizationName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation.AuditElevation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p f =>
    realization (p.1 + p.2) (fun k => elevate p.1 p.2 (fun i => f ((i : ℝ) / p.1)) k))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end AuditElevation

namespace AuditMoments

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p k => elevate p.1 p.2 (fun i => (i : ℝ) * ((i : ℝ) - 1)) k)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n d k : ℕ), k ≤ n + d → 2 ≤ n + d →
    elevate n d (fun _ => 1) k = 1 ∧
    elevate n d (fun i => i) k = (n : ℝ) * k / ((n : ℝ) + d) ∧
    R.readout () ⟨n, d⟩ k =
      (n : ℝ) * ((n : ℝ) - 1) * k * ((k : ℝ) - 1) /
        (((n : ℝ) + d) * ((n : ℝ) + d - 1))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := (h 2 0 2 (by omega) (by omega)).2.2
  norm_num [rejected, realize] at hb

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, 0⟩, 0, 2, ?_⟩
  change elevate 2 0 (fun i => (i : ℝ) * ((i : ℝ) - 1)) 0 ≠
    elevate 2 0 (fun i => (i : ℝ) * ((i : ℝ) - 1)) 2
  rw [(factorial_moments 2 0 0 (by omega) (by omega)).2.2,
      (factorial_moments 2 0 2 (by omega) (by omega)).2.2]
  norm_num

def family : Registration arena (type_of% (@factorial_moments)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@factorial_moments, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@factorial_moments) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation.AuditMoments.unit
  realizationName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation.AuditMoments.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p k =>
    elevate p.1 p.2 (fun i => (i : ℝ) * ((i : ℝ) - 1)) k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end AuditMoments

end Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation
