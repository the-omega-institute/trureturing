import D5.S3.Analytic.ShiftedXiPoisson.NymanQuadraticCorrection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The singular grids depend jointly on the residual threshold and grid coefficients. -/

set_option autoImplicit false

open LeanInformationAudit Polynomial Set Filter
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanQuadraticCorrection

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanQuadraticCorrection
  (singular_grid_quadratic_correction)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock (residual)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples (kernel kernel_formula)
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
  realize signature (fun _ _ _ => (fun _ _ _ => 0, fun _ _ => 0)) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (B : Finset ℝ) {z : ℝ}, z ∈ Ioo (0 : ℝ) 1 →
    (∀ b ∈ B, z < b ∧ b ≤ 1) → ∀ (k : ℕ), 0 < k → Even (B.card + k) →
    let data := R.readout () () B
    let c := data.2 (k + 1) z / ((k + 1).factorial : ℝ)
    let d := data.2 (k + 2) z / ((k + 2).factorial : ℝ)
    data.2 k z = 0 →
    (∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ (a : ℝ) (T : Finset ℝ), a ∈ Ioo z 1 → (∀ b ∈ B, a < b) →
        T.card = k → (∀ t ∈ T, t ∈ Ioo (0 : ℝ) a) → data.1 a k T = 0 → a - z < δ →
        |(∑ t ∈ T, (a - t)) - ((k : ℝ) + 1) * (a - z) -
          d / (2 * c) * (1 + ∑ t ∈ T, (1 - (a - t) / (a - z)) ^ 2) * (a - z) ^ 2|
          ≤ K * (a - z) ^ 3) ∧
    (∀ (a : ℕ → ℝ) (t : ℕ → Fin k → ℝ) (y : Fin k → ℝ),
      Tendsto a atTop (𝓝 z) →
      (∀ n, a n ∈ Ioo z 1 ∧ (∀ b ∈ B, a n < b) ∧ StrictMono (t n) ∧
        (∀ i, t n i ∈ Ioo (0 : ℝ) (a n)) ∧ data.1 (a n) k (Finset.univ.image (t n)) = 0) →
      Tendsto (fun n i => (a n - t n i) / (a n - z)) atTop (𝓝 y) →
      Tendsto (fun n => ((∑ i, (a n - t n i)) - ((k : ℝ) + 1) * (a n - z)) /
        (a n - z) ^ 2) atTop (𝓝 (d / (2 * c) * (1 + ∑ i, (1 - y i) ^ 2))))

private theorem rejected_law : ¬ arena.Law bad := by
  intro h
  have hz : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hB : ∀ b ∈ (∅ : Finset ℝ), (1 / 2 : ℝ) < b ∧ b ≤ 1 := by simp
  have he : Even ((∅ : Finset ℝ).card + 2) := by simp
  obtain ⟨K, δ, hK, hδ, hr⟩ := (h ∅ hz hB 2 (by decide) he rfl).1
  let u := min (δ / 2) (min (1 / 16) (1 / (K + 1)))
  have hu : 0 < u := lt_min (half_pos hδ) (lt_min (by norm_num) (by positivity))
  have huδ : u < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hus : u ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have huK : u ≤ 1 / (K + 1) := (min_le_right _ _).trans (min_le_right _ _)
  let a : ℝ := 1 / 2 + u
  let T : Finset ℝ := {1 / 2, 1 / 2 - 2 * u}
  have hne : (1 / 2 : ℝ) ≠ 1 / 2 - 2 * u := by linarith
  have ha : a ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hT : ∀ t ∈ T, t ∈ Ioo (0 : ℝ) a := by
    intro t ht
    rcases Finset.mem_insert.mp ht with ht | ht
    · rw [ht]
      exact ⟨by norm_num, ha.1⟩
    · rw [Finset.mem_singleton.mp ht]
      exact ⟨by linarith, by dsimp [a]; linarith⟩
  have hδ' : a - 1 / 2 < δ := by dsimp [a]; linarith
  have hnot : (1 / 2 : ℝ) ∉ ({1 / 2 - 2 * u} : Finset ℝ) :=
    fun hmem => hne (Finset.mem_singleton.mp hmem)
  have hcard : T.card = 2 := by
    change (insert (1 / 2 : ℝ) ({1 / 2 - 2 * u} : Finset ℝ)).card = 2
    rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
  have hrate := hr a T ha (by simp) hcard hT rfl hδ'
  have hd (j : ℕ) : (bad.readout () () ∅).2 j (1 / 2) = 0 := rfl
  have ha' : a - 1 / 2 = u := by dsimp [a]; ring
  have hsum : (∑ t ∈ T, (a - t)) = 4 * u := by
    simp only [T, Finset.sum_insert hnot, Finset.sum_singleton, a]
    ring
  simp only [hd, zero_div, zero_mul, sub_zero, ha', hsum, Nat.cast_ofNat] at hrate
  rw [show 4 * u - ((2 : ℝ) + 1) * u = u by ring, abs_of_pos hu] at hrate
  have hKu : K * u ≤ 1 := by
    have hb := (le_div_iff₀ (by positivity : 0 < K + 1)).mp huK
    nlinarith
  have hb : K * u ^ 3 ≤ u ^ 2 := by
    calc
      _ = (K * u) * u ^ 2 := by ring
      _ ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right hKu (sq_nonneg u)
      _ = _ := one_mul _
  have hu1 : u < 1 := hus.trans_lt (by norm_num)
  exact (not_lt_of_ge (hrate.trans hb)) (by nlinarith [mul_pos hu (sub_pos.mpr hu1)])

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

def family : Registration arena (type_of% @singular_grid_quadratic_correction) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@singular_grid_quadratic_correction, bad, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    bad rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@singular_grid_quadratic_correction) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanQuadraticCorrection.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanQuadraticCorrection.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanQuadraticCorrection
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanQuadraticCorrection
