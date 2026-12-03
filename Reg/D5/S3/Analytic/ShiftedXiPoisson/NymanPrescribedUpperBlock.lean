import D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The sharp infimum and the zero test depend on the coefficients of the admissible grids. -/

set_option autoImplicit false

open LeanInformationAudit Polynomial Set

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock
  (prescribed_upper_block residual)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples (kernel kernel_formula)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Finset ℝ) (fun _ => ℝ → ℕ → Finset ℝ → ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ _ B a k T => (Lagrange.interpolate (B ∪ insert a T) id kernel).coeff (B.card + k))
    (fun e => nomatch e)

private def bad : Realization signature :=
  realize signature
    (fun _ _ B a k _ => iteratedDeriv k (residual B) a / (k.factorial : ℝ))
    (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (B : Finset ℝ) {a : ℝ}, a ∈ Ioo (0 : ℝ) 1 →
    (∀ b ∈ B, a < b ∧ b ≤ 1) → ∀ (k : ℕ), 0 < k → Even (B.card + k) →
    let D := R.readout () () B
    let C := iteratedDeriv k (residual B) a / (k.factorial : ℝ)
    (∀ T : Finset ℝ, T.card = k → (∀ x ∈ T, x ∈ Ioo (0 : ℝ) a) → C < D a k T) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T : Finset ℝ, T.card = k ∧ (∀ x ∈ T, x ∈ Ioo (0 : ℝ) a) ∧
      D a k T < C + ε) ∧
    ((∃ T : Finset ℝ, T.card = k ∧ (∀ x ∈ T, x ∈ Ioo (0 : ℝ) a) ∧ D a k T = 0) ↔ C < 0)

private theorem rejected_law : ¬ arena.Law bad := by
  intro h
  have ha : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hB : ∀ b ∈ ({1} : Finset ℝ), (1 / 2 : ℝ) < b ∧ b ≤ 1 := by
    intro b hb
    simp only [Finset.mem_singleton] at hb
    subst b
    norm_num
  have hT : ∀ x ∈ ({1 / 4} : Finset ℝ), x ∈ Ioo (0 : ℝ) (1 / 2) := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst x
    norm_num
  have hp := h {1} ha hB 1 (by decide) (by simp)
  exact lt_irrefl _ (hp.1 {1 / 4} (by simp) hT)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ∅, {1}, ?_⟩
  intro he
  have hx := congrFun (congrFun (congrFun he 1) 0) ∅
  change (Lagrange.interpolate ((∅ : Finset ℝ) ∪ insert 1 ∅) id kernel).coeff
      ((∅ : Finset ℝ).card + 0) =
    (Lagrange.interpolate (({1} : Finset ℝ) ∪ insert 1 ∅) id kernel).coeff
      (({1} : Finset ℝ).card + 0) at hx
  have hk : kernel 1 = 1 := by
    rw [kernel_formula ⟨zero_lt_one, le_rfl⟩]
    norm_num
  norm_num [hk, coeff_one] at hx

def family : Registration arena (type_of% @prescribed_upper_block) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prescribed_upper_block, bad, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    bad rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prescribed_upper_block) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock.prescribed_upper_block.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock
