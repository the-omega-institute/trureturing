import D5.S3.Analytic.Fourier.CauchyPostCrossoverSchur
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The Schur coefficient and bracket as source-bound real readouts. -/

noncomputable section

open Set

namespace Reg.D5.S3.Analytic.Fourier.CauchyPostCrossoverSchur

open _root_.D5.S3.Analytic.Fourier.CauchyPostCrossoverSchur
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Schur

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ _ : ℕ, Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p r => coefficient p.1 p.2.1 p.2.2 r) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law readout := ∀ (k : ℕ) (_ : 2 ≤ k) (c h ratio : ℝ) (_ : 0 < h) (_ : h < c),
    0 < variance k ∧ 0 < momentGap k ∧ 0 < pivot k c h ∧
      (hookMatrix k c h).det = factoredDet k c (h ^ 2 / c ^ 2) ∧
      readout.readout () ⟨k, c, h⟩ ratio =
        -ratio * factoredDet k c (h ^ 2 / c ^ 2) / pivot k c h

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := (law 2 (by decide) 2 1 1 (by norm_num) (by norm_num)).2.2.2.2
  change 0 = -(1 : ℝ) * factoredDet 2 (2 : ℝ) (1 ^ 2 / 2 ^ 2) / pivot 2 2 1 at h
  norm_num [factoredDet, pivot, momentGap, variance, bracket] at h

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨2, 2, 1⟩, 0, 1, ?_⟩
  change coefficient 2 2 1 0 ≠ coefficient 2 2 1 1
  rw [(hook_schur_factorization 2 (by decide) 2 1 0 (by norm_num) (by norm_num)).2.2.2.2,
    (hook_schur_factorization 2 (by decide) 2 1 1 (by norm_num) (by norm_num)).2.2.2.2]
  norm_num [factoredDet, pivot, momentGap, variance, bracket]

def family : Registration arena (type_of% hook_schur_factorization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨hook_schur_factorization, rejected, rejected_fails⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    hook_schur_factorization (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Analytic.Fourier.CauchyPostCrossoverSchur.hook_schur_factorization "__information_unit"
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyPostCrossoverSchur.Schur.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyPostCrossoverSchur
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Schur

namespace Geometry

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ k x => bracket k x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law readout := ∀ (k : ℕ) (_ : 2 ≤ k),
    ∃ z ∈ Ioo (0 : ℝ) 1,
      (∀ x ∈ Icc (0 : ℝ) 1,
        (readout.readout () k x = 0 ↔ x = z) ∧ (bracket k x < 0 ↔ x < z) ∧
        (0 < bracket k x ↔ z < x)) ∧
      ∀ d m ratio : ℝ, 0 < d → 0 < m → 0 < ratio →
        let c := center d m
        let h := halfWidth d m
        let x := (m / (2 * d + m)) ^ 2
        h ^ 2 / c ^ 2 = x ∧
          (coefficient k c h ratio = 0 ↔ x = z) ∧
          (0 < coefficient k c h ratio ↔ x < z) ∧
          (coefficient k c h ratio < 0 ↔ z < x)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨z, hz, hpoly, _⟩ := law 2 (by decide)
  have h := (hpoly 0 ⟨le_rfl, zero_le_one⟩).1.mp rfl
  exact (ne_of_gt hz.1) h.symm

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨2, 0, 1, ?_⟩
  change bracket 2 0 ≠ bracket 2 1
  norm_num [bracket, variance]

def family : Registration arena (type_of% exceptional_geometry) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exceptional_geometry, rejected, rejected_fails⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    exceptional_geometry (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Analytic.Fourier.CauchyPostCrossoverSchur.exceptional_geometry "__information_unit"
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyPostCrossoverSchur.Geometry.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyPostCrossoverSchur
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "fn", "arg", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Geometry
end Reg.D5.S3.Analytic.Fourier.CauchyPostCrossoverSchur
