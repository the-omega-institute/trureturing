import D5.S3.Analytic.ShiftedXiPoisson.NymanThreeTailThreshold
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The threshold classifies the degree-two coefficient as the first depth varies. -/

set_option autoImplicit false

open LeanInformationAudit Polynomial Set

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeTailThreshold

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeTailThreshold (singular_first_depth_iff)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples (kernel)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ _ a t => (Lagrange.interpolate (insert t {a, 1} : Finset ℝ) id kernel).coeff 2)
    (fun e => nomatch e)

private def bad : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {a : ℝ}, a ∈ Ioo (0 : ℝ) 1 →
    let D := R.readout () () a
    let cutoff := (3*√(5 : ℝ)-5)/2
    ((∃! t, t ∈ Ioo (0 : ℝ) a ∧ D t = 0) ↔ cutoff < a) ∧
      ((∀ t ∈ Ioo (0 : ℝ) a, 0 < D t) ↔ a ≤ cutoff)

private theorem half_below_cutoff : (1 / 2 : ℝ) ≤ (3*√(5 : ℝ)-5)/2 := by
  have hroot : (2 : ℝ) < √(5 : ℝ) := by
    apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg 5)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  linarith

private theorem rejected_law : ¬ arena.Law bad := by
  intro h
  have ha : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have ht : (1 / 4 : ℝ) ∈ Ioo 0 (1 / 2) := by norm_num
  have hp := (h ha).2.mpr half_below_cutoff (1 / 4) ht
  exact (lt_irrefl (0 : ℝ)) hp

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1 / 2, 1, ?_⟩
  intro he
  have ha : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have ht : (1 / 4 : ℝ) ∈ Ioo 0 (1 / 2) := by norm_num
  have hp := (singular_first_depth_iff ha).2.mpr half_below_cutoff (1 / 4) ht
  have hread : (Lagrange.interpolate (insert (1/4) {1/2, 1} : Finset ℝ) id kernel).coeff 2 =
      (Lagrange.interpolate (insert (1/4) {1, 1} : Finset ℝ) id kernel).coeff 2 :=
    congrFun he (1 / 4)
  let S : Finset ℝ := {1/4, 1}
  have hc : S.card = 2 := by norm_num [S, Finset.card_insert_of_notMem]
  have hd := Lagrange.degree_interpolate_lt kernel (Function.injective_id.injOn (s := (↑S : Set ℝ)))
  rw [hc] at hd
  have hz : (Lagrange.interpolate S id kernel).coeff 2 = 0 := coeff_eq_zero_of_degree_lt hd
  rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self 1)] at hread
  change _ = (Lagrange.interpolate S id kernel).coeff 2 at hread
  simp only [hz] at hread
  exact hp.ne' hread

def family : Registration arena (type_of% @singular_first_depth_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@singular_first_depth_iff, bad, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    bad rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@singular_first_depth_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.NymanThreeTailThreshold.singular_first_depth_iff.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeTailThreshold.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanThreeTailThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeTailThreshold
