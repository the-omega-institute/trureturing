import D5.S3.Analytic.Andreief
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The determinant of the integrated pairings as a readout of the second family. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.checkUnivs false

noncomputable section

namespace Reg.D5.S3.Analytic.Andreief

open LeanInformationAudit MeasureTheory Matrix
open _root_.D5.S3.Analytic.Andreief
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u v

private abbrev Parameters :=
  Σ ι : Type u, Σ α : Type v, Σ _ : Fintype ι, Σ _ : DecidableEq ι,
    Σ m : MeasurableSpace α, Σ _ : @Measure α m, ι → α → ℝ

private abbrev signature : Signature where
  Params := Parameters.{u,v}
  State p := p.1 → p.2.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe : (p : Parameters.{u,v}) → (p.1 → p.2.1 → ℝ) → ℝ
  | ⟨ι, _, hi, hd, hm, μ, f⟩, g =>
    letI := hi
    letI := hd
    letI := hm
    (Fintype.card ι).factorial * (of (fun i j => ∫ t, f i t * g j t ∂μ)).det

private def actual : Realization signature.{u,v} :=
  realize signature (fun _ p f => observe p f) (fun e => nomatch e)

private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {ι : Type u} {α : Type v} [hi : Fintype ι] [hd : DecidableEq ι]
    [hm : MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] (f g : ι → α → ℝ),
    (∀ i j, Integrable (fun x => f i x * g j x) μ) →
    (∫ x : ι → α, (of (fun i j => f i (x j))).det * (of (fun i j => g i (x j))).det
      ∂(Measure.pi fun _ => μ)) = R.readout () ⟨ι, α, hi, hd, hm, μ, f⟩ g

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro hbad
  let inst : MeasurableSpace (PUnit.{v+1}) := ⊤
  have h := @hbad (ULift.{u} (Fin 1)) PUnit.{v+1} inferInstance inferInstance inferInstance
    (Measure.dirac PUnit.unit) inferInstance (fun _ _ => 0) (fun _ _ => 0) (by simp)
  simp [rejected, realize] at h

private theorem actual_dependence : ObservationalDependence signature.{u,v} actual := by
  intro role
  cases role
  let inst : MeasurableSpace (PUnit.{v+1}) := ⊤
  let μ : Measure (PUnit.{v+1}) := Measure.dirac PUnit.unit
  let p : Parameters.{u,v} :=
    ⟨ULift.{u} (Fin 1), _, inferInstance, inferInstance, inferInstance, μ, fun _ _ => 1⟩
  refine ⟨p, fun _ _ => 0, fun _ _ => 1, ?_⟩
  change observe p (fun _ _ => 0) ≠ observe p (fun _ _ => 1)
  simp [observe, p, μ, integral_const, measureReal_def]

def family : Registration arena.{u,v} (type_of% @integral_det_mul_det.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨integral_det_mul_det, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim (α := Unit) j i)).elim
    · intro e
      exact nomatch e
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_det_mul_det.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `D5.S3.Analytic.Andreief.integral_det_mul_det.audit
  realizationName := `Reg.D5.S3.Analytic.Andreief.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p f => observe p f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Andreief
    definition := none
    coordinates := #[0, 1, 5, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Andreief
