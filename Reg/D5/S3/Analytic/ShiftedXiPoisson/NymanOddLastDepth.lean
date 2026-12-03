import D5.S3.Analytic.ShiftedXiPoisson.NymanOddLastDepth
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The readout is the coefficient at the specified order for every finite grid. -/

set_option autoImplicit false

open LeanInformationAudit Polynomial Set

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanOddLastDepth

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanOddLastDepth (singular_grid_ending_at_iff)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples (kernel kernel_formula)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℕ) (fun _ => Finset ℝ → ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ _ n s => (Lagrange.interpolate s id kernel).coeff n)
    (fun e => nomatch e)

private def bad : Realization signature :=
  realize signature
    (fun _ _ n _ => if iteratedDeriv n kernel (1/2) < 0 then 1 else 0)
    (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, Even n → 0 < n → ∀ {b : ℝ}, b ∈ Ioo (0 : ℝ) 1 →
    let D := R.readout () () n
    let legal (s : Finset ℝ) := s.card = n+1 ∧ b ∈ s ∧ ∀ x ∈ s, x ∈ Ioc (0 : ℝ) b
    ((∃ s, legal s ∧ D s = 0) ↔ iteratedDeriv n kernel b < 0) ∧
      (0 ≤ iteratedDeriv n kernel b → ∀ s, legal s → 0 < D s)

private theorem rejected_law : ¬ arena.Law bad := by
  intro h
  have hb : (1/2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hc := h (n := 2) (by decide) (by decide) hb
  by_cases hNeg : iteratedDeriv 2 kernel (1/2) < 0
  · obtain ⟨s, _, hzero⟩ := hc.1.mpr hNeg
    change (if iteratedDeriv 2 kernel (1/2) < 0 then (1 : ℝ) else 0) = 0 at hzero
    norm_num [hNeg] at hzero
  · let s : Finset ℝ := {1/8, 1/4, 1/2}
    have hcard : s.card = 3 := by norm_num [s, Finset.card_insert_of_notMem]
    have hmem : (1/2 : ℝ) ∈ s := by simp [s]
    have hDom : ∀ x ∈ s, x ∈ Ioc (0 : ℝ) (1/2) := by
      intro x hx
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num
    have hp := hc.2 (le_of_not_gt hNeg) s ⟨hcard, hmem, hDom⟩
    change 0 < (if iteratedDeriv 2 kernel (1/2) < 0 then (1 : ℝ) else 0) at hp
    rw [if_neg hNeg] at hp
    exact lt_irrefl 0 hp

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hEq := congrFun h ({1} : Finset ℝ)
  change (Lagrange.interpolate ({1} : Finset ℝ) id kernel).coeff 0 =
    (Lagrange.interpolate ({1} : Finset ℝ) id kernel).coeff 1 at hEq
  have hk : kernel 1 = 1 := by
    rw [kernel_formula (r := 1) (by norm_num)]
    norm_num
  rw [Lagrange.interpolate_singleton, hk] at hEq
  norm_num [Polynomial.coeff_one] at hEq

def family : Registration arena (type_of% @singular_grid_ending_at_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@singular_grid_ending_at_iff, bad, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    bad rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@singular_grid_ending_at_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanOddLastDepth.singular_grid_ending_at_iff.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanOddLastDepth.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanOddLastDepth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanOddLastDepth
