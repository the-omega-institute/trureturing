import D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The sharp infimum and the zero test depend on the coefficients of the admissible grids. -/

set_option autoImplicit false

open Filter LeanInformationAudit Polynomial Set
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock
  (coefficient_union_eq_residual prescribed_upper_block residual residual_odd_bound residual_smooth)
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

namespace CoefficientUnion

private abbrev Parameters := Σ _ : Finset ℝ, Σ _ : Finset ℝ, ℕ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℝ → ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ T f => (Lagrange.interpolate (T.1 ∪ T.2.1) id f).coeff (T.1.card + T.2.2))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (B U : Finset ℝ), Disjoint B U → ∀ k : ℕ, U.card = k + 1 → ∀ f : ℝ → ℝ,
    let p := Lagrange.interpolate B id f
    let q := Lagrange.nodal B id
    R.readout () ⟨B, U, k⟩ f =
      (Lagrange.interpolate U id (fun x => (f x - p.eval x) / q.eval x)).coeff k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h ∅ {0} (by simp) 0 (by simp) (fun _ => 0)
  change (1 : ℝ) = (Lagrange.interpolate ({0} : Finset ℝ) id
    (fun x => (0 - (Lagrange.interpolate (∅ : Finset ℝ) id (fun _ => 0)).eval x) /
      (Lagrange.nodal (∅ : Finset ℝ) id).eval x)).coeff 0 at he
  norm_num [Lagrange.nodal_empty] at he

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨∅, {0}, 0⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  change (Lagrange.interpolate ((∅ : Finset ℝ) ∪ {0}) id (fun _ => (0 : ℝ))).coeff
    ((∅ : Finset ℝ).card + 0) ≠
    (Lagrange.interpolate ((∅ : Finset ℝ) ∪ {0}) id (fun _ => (1 : ℝ))).coeff
      ((∅ : Finset ℝ).card + 0)
  norm_num

def family : Registration arena (type_of% @coefficient_union_eq_residual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coefficient_union_eq_residual, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coefficient_union_eq_residual) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock.coefficient_union_eq_residual.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock.CoefficientUnion.family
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
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoefficientUnion

private theorem residual_empty_ne_singleton : residual ∅ 1 ≠ residual {1} 1 := by
  have hk : kernel 1 = 1 := by
    rw [kernel_formula ⟨zero_lt_one, le_rfl⟩]
    norm_num
  unfold _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock.residual
  norm_num [Lagrange.nodal_eq, hk]

namespace ResidualSmooth

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset ℝ)
    (fun _ => ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ B => residual B) (fun e => nomatch e)

private def step (x : ℝ) : ℝ := if 1 / 2 < x then 1 else 0

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => step) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {B : Finset ℝ} {a x : ℝ} {m : ℕ},
    (∀ b ∈ B, a < b) → x ∈ Ioo (0 : ℝ) 1 → x ≤ a →
    ContDiffAt ℝ m (R.readout () () B) x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hx : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hs : ContDiffAt ℝ 0 step (1 / 2) :=
    h (B := ∅) (a := 1 / 2) (m := 0) (by simp) hx le_rfl
  have hlimit : Tendsto step (𝓝[>] (1 / 2 : ℝ)) (𝓝 (step (1 / 2))) :=
    hs.continuousAt.continuousWithinAt
  have hone : Tendsto step (𝓝[>] (1 / 2 : ℝ)) (𝓝 (1 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_nhdsWithin (a := (1 / 2 : ℝ)) (s := Ioi (1 / 2))] with y hy
    rw [step, if_pos (mem_Ioi.mp hy)]
  have he := tendsto_nhds_unique hlimit hone
  norm_num [step] at he

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(), ∅, {1}, fun he => residual_empty_ne_singleton (congrFun he 1)⟩

def family : Registration arena (type_of% @residual_smooth) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@residual_smooth, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@residual_smooth) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock.residual_smooth.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock.ResidualSmooth.family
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
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ResidualSmooth

namespace ResidualOddBound

private abbrev Parameters := Σ _ : ℝ, ℕ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun _ => Finset ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p B => iteratedDeriv p.2 (residual B) p.1) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {B : Finset ℝ} {a x : ℝ}, a ∈ Ioo (0 : ℝ) 1 →
    (∀ b ∈ B, a < b ∧ b ≤ 1) → x ∈ Ioc (0 : ℝ) a →
    ∀ m : ℕ, Odd (B.card + m) → R.readout () ⟨x, m⟩ B ≤ -2 * (m.factorial : ℝ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have ha : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hx : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := by norm_num
  have he := h (B := ∅) ha (by simp) hx 1 (by simp)
  change (0 : ℝ) ≤ -2 * ((1 : ℕ).factorial : ℝ) at he
  norm_num at he

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 0⟩, ∅, {1}, ?_⟩
  change iteratedDeriv 0 (residual ∅) 1 ≠ iteratedDeriv 0 (residual {1}) 1
  simpa only [iteratedDeriv_zero] using residual_empty_ne_singleton

def family : Registration arena (type_of% @residual_odd_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@residual_odd_bound, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@residual_odd_bound) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock.residual_odd_bound.audit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock.ResidualOddBound.family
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
    coordinates := #[2, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ResidualOddBound

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock
