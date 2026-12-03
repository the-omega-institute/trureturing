import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The limiting matrix is a depth-dependent readout in the inverse asymptotics. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples (moment moment_pos)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Set
open scoped Topology Matrix.Norms.Operator

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Fin (n + 1) → ℝ) (fun n => Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)

private def actual : Realization signature :=
  realize signature (fun _ n z => limitingMatrix (n := n) z) (fun e => nomatch e)

private def zeroMatrixReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem one_depth_injective (z : Fin 1 → ℝ) : Function.Injective z :=
  fun _ _ _ => Subsingleton.elim _ _

private theorem relativeDepthWeight_one_depth (x : ℝ) :
    relativeDepthWeight (n := 0) (fun _ => x) 0 = (x * x)⁻¹ := by
  rw [relativeDepthWeight,
    show Finset.univ.erase (0 : Fin 1).succ = ({0} : Finset (Fin 2)) by decide,
    Finset.prod_singleton]
  change (x * (x - 0))⁻¹ = _
  rw [sub_zero]

private theorem one_depth_norm (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
    ‖limitingMatrix (n := 0) (fun _ => x)‖ =
      (2 / moment 2) * (|(x * x)⁻¹| + |(x * x)⁻¹|) := by
  rw [(inverse_norm_tendsto (n := 0) (z := fun _ => x)
    (fun _ => hx) (one_depth_injective _)).2.2]
  norm_num [relativeDepthWeight_one_depth, Fin.sum_univ_succ]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, (fun _ => 1), (fun _ => 1 / 2), ?_⟩
  intro he
  have hn := congrArg norm he
  change ‖limitingMatrix (n := 0) (fun _ => 1)‖ =
    ‖limitingMatrix (n := 0) (fun _ => 1 / 2)‖ at hn
  rw [one_depth_norm 1 (by norm_num), one_depth_norm (1 / 2) (by norm_num)] at hn
  norm_num at hn
  exact (moment_pos (by norm_num : 1 ≤ 2)).ne' hn

namespace Limit

private def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {z : Fin (n + 1) → ℝ},
    (∀ i, z i ∈ Ioc (0 : ℝ) 1) → Function.Injective z →
    Tendsto (fun t : ℝ => t ^ (n + 2) • (samplingMatrix z t)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (R.readout () n z))

private theorem rejected_law : ¬ arena.Law zeroMatrixReadout := by
  intro h
  have hg := scaled_inverse_tendsto (n := 0) (z := fun _ => (1 : ℝ))
    (fun _ => by norm_num) (one_depth_injective _)
  have hb := h (n := 0) (z := fun _ => (1 : ℝ))
    (fun _ => by norm_num) (one_depth_injective _)
  have he : limitingMatrix (n := 0) (fun _ => (1 : ℝ)) = 0 :=
    tendsto_nhds_unique hg hb
  have hp := (inverse_norm_tendsto (n := 0) (z := fun _ => (1 : ℝ))
    (fun _ => by norm_num) (one_depth_injective _)).1
  simp [he] at hp

def family : Registration arena (type_of% @scaled_inverse_tendsto) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaled_inverse_tendsto, zeroMatrixReadout, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroMatrixReadout rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaled_inverse_tendsto) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.scaled_inverse_tendsto.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.Limit.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Limit

namespace Rank

private def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {z : Fin (n + 1) → ℝ},
    (∀ i, 0 < z i) → Function.Injective z → (R.readout () n z).rank = 1

private theorem rejected_law : ¬ arena.Law zeroMatrixReadout := by
  intro h
  have hb := h (n := 0) (z := fun _ => (1 : ℝ))
    (fun _ => by norm_num) (one_depth_injective _)
  change (0 : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 at hb
  simp at hb

def family : Registration arena (type_of% @limitingMatrix_rank) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@limitingMatrix_rank, zeroMatrixReadout, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroMatrixReadout rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@limitingMatrix_rank) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.limitingMatrix_rank.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.Rank.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rank

namespace Norm

private def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {z : Fin (n + 1) → ℝ},
    (∀ i, z i ∈ Ioc (0 : ℝ) 1) → Function.Injective z →
    0 < ‖R.readout () n z‖ ∧
      Tendsto (fun t : ℝ => t ^ (n + 2) * ‖(samplingMatrix z t)⁻¹‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖limitingMatrix z‖) ∧
      ‖limitingMatrix z‖ =
        ((n + 2).choose ((n + 2) / 2) : ℝ) / moment (n + 2) *
          (|∑ i, relativeDepthWeight z i| + ∑ i, |relativeDepthWeight z i|)

private theorem rejected_law : ¬ arena.Law zeroMatrixReadout := by
  intro h
  have hb := (h (n := 0) (z := fun _ => (1 : ℝ))
    (fun _ => by norm_num) (one_depth_injective _)).1
  change 0 < ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖ at hb
  simp at hb

def family : Registration arena (type_of% @inverse_norm_tendsto) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@inverse_norm_tendsto, zeroMatrixReadout, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroMatrixReadout rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_norm_tendsto) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.inverse_norm_tendsto.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.Norm.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Norm

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
