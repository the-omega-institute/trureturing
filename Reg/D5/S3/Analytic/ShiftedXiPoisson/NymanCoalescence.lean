import D5.S3.Analytic.ShiftedXiPoisson.NymanCoalescence
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The singular grids depend jointly on the residual threshold and grid coefficients. -/

set_option autoImplicit false

open LeanInformationAudit Polynomial Set Filter
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCoalescence

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanCoalescence (singular_grid_coalescence)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock (residual)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
  (kernel kernel_formula contDiffAt_kernel kernel_deriv_even_pos_near_zero
    kernel_deriv_even_neg_near_one)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset ℝ)
    (fun _ => (ℝ → ℕ → Finset ℝ → ℝ) × (ℕ → ℝ → ℝ))

private def actual : Realization signature :=
  realize signature
    (fun _ _ B =>
      ((fun a j T => (Lagrange.interpolate (B ∪ insert a T) id kernel).coeff (B.card + j)),
        (fun j x => iteratedDeriv j (residual B) x)))
    (fun e => nomatch e)

private def bad : Realization signature :=
  realize signature
    (fun _ _ B => (fun _ _ _ => 1, fun j x => iteratedDeriv j (residual B) x))
    (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (B : Finset ℝ) {z : ℝ}, z ∈ Ioo (0 : ℝ) 1 →
    (∀ b ∈ B, z < b ∧ b ≤ 1) → ∀ (k : ℕ), 0 < k → Even (B.card + k) →
    let data := R.readout () () B
    data.2 k z = 0 →
    (∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ (a : ℝ) (T : Finset ℝ), a ∈ Ioo z 1 → (∀ b ∈ B, a < b) →
        T.card = k → (∀ t ∈ T, t ∈ Ioo (0 : ℝ) a) → data.1 a k T = 0 → a - z < δ →
        |(∑ t ∈ T, (a - t)) - ((k : ℝ) + 1) * (a - z)| ≤ K * (a - z) ^ 2) ∧
    (∀ y : Fin k → ℝ,
      (∃ (a : ℕ → ℝ) (t : ℕ → Fin k → ℝ), StrictAnti a ∧ Tendsto a atTop (𝓝 z) ∧
        (∀ n, a n ∈ Ioo z 1 ∧ (∀ b ∈ B, a n < b) ∧ StrictMono (t n) ∧
          (∀ i, t n i ∈ Ioo (0 : ℝ) (a n)) ∧ data.1 (a n) k (Finset.univ.image (t n)) = 0) ∧
        Tendsto (fun n i => (a n - t n i) / (a n - z)) atTop (𝓝 y)) ↔
      Antitone y ∧ (∀ i, 0 ≤ y i) ∧ (∑ i, y i) = (k : ℝ) + 1)

private theorem empty_block_threshold :
    ∃ z ∈ Ioo (0 : ℝ) 1, iteratedDeriv 2 (residual ∅) z = 0 := by
  have he : Even (2 : ℕ) := by decide
  obtain ⟨l, hl, hpos⟩ := kernel_deriv_even_pos_near_zero he
  obtain ⟨u, hu, hneg⟩ := kernel_deriv_even_neg_near_one he (by decide)
  let x := min l (1 / 2) / 2
  let y := (max u (1 / 2) + 1) / 2
  have hlhalf : 0 < min l (1 / 2) := lt_min hl.1 (by norm_num)
  have huhalf : max u (1 / 2) < 1 := max_lt hu.2 (by norm_num)
  have hx0 : 0 < x := half_pos hlhalf
  have hxl : x < l := (half_lt_self hlhalf).trans_le (min_le_left _ _)
  have hy1 : y < 1 := by dsimp [y]; linarith
  have huy : u < y := by
    have hum := le_max_left u (1 / 2)
    dsimp [y]
    linarith
  have hxy : x < y := by
    have h₁ := min_le_right l (1 / 2 : ℝ)
    have h₂ := le_max_right u (1 / 2 : ℝ)
    dsimp [x, y]
    linarith
  have hcont : ContinuousOn (iteratedDeriv 2 kernel) (Icc x y) := by
    intro z hz
    have hs : ContDiffAt ℝ 2 kernel z :=
      contDiffAt_kernel ⟨hx0.trans_le hz.1, hz.2.trans_lt hy1⟩
    rw [iteratedDeriv_eq_equiv_comp]
    exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ).symm.continuous.continuousAt.comp
      (hs.continuousAt_iteratedFDeriv (by norm_num))).continuousWithinAt
  have hmem : 0 ∈ Icc (iteratedDeriv 2 kernel y) (iteratedDeriv 2 kernel x) :=
    ⟨(hneg y ⟨huy, hy1⟩).le, (hpos x ⟨hx0, hxl⟩).le⟩
  obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc' hxy.le hcont hmem
  have hempty : residual ∅ = kernel := by
    funext t
    simp [_root_.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock.residual,
      Lagrange.interpolate_empty, Lagrange.nodal_empty]
  exact ⟨z, ⟨hx0.trans_le hz.1, hz.2.trans_lt hy1⟩, hempty.symm ▸ hzero⟩

private theorem rejected_law : ¬ arena.Law bad := by
  intro h
  obtain ⟨z, hz, hzero⟩ := empty_block_threshold
  have hB : ∀ b ∈ (∅ : Finset ℝ), z < b ∧ b ≤ 1 := by simp
  have he : Even ((∅ : Finset ℝ).card + 2) := by simp
  have hl := h ∅ hz hB 2 (by decide) he hzero
  let y : Fin 2 → ℝ := fun _ => 3 / 2
  have hy : Antitone y ∧ (∀ i, 0 ≤ y i) ∧ (∑ i, y i) = (2 : ℝ) + 1 := by
    refine ⟨fun _ _ _ => le_rfl, fun _ => by norm_num [y], ?_⟩
    norm_num [y]
  obtain ⟨a, t, _, _, hgrid, _⟩ := (hl.2 y).mpr hy
  exact one_ne_zero (α := ℝ) (hgrid 0).2.2.2.2

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ∅, {1}, ?_⟩
  intro he
  have hx := congrFun (congrFun (congrFun (congrArg Prod.fst he) 1) 0) ∅
  change (Lagrange.interpolate ((∅ : Finset ℝ) ∪ insert 1 ∅) id kernel).coeff
      ((∅ : Finset ℝ).card + 0) =
    (Lagrange.interpolate (({1} : Finset ℝ) ∪ insert 1 ∅) id kernel).coeff
      (({1} : Finset ℝ).card + 0) at hx
  have hk : kernel 1 = 1 := by
    rw [kernel_formula ⟨zero_lt_one, le_rfl⟩]
    norm_num
  norm_num [hk, coeff_one] at hx

def family : Registration arena (type_of% @singular_grid_coalescence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@singular_grid_coalescence, bad, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    bad rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@singular_grid_coalescence) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanCoalescence.singular_grid_coalescence.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCoalescence.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanCoalescence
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCoalescence
