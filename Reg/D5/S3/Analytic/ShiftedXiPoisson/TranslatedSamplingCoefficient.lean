import D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples

/-! The rank clause of the translation classification depends on the coefficient readings. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient

open _root_.D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
  (depth finiteMultiplicityWeights)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
  (signature actual constantReadout dependence)
open Filter LeanInformationAudit Polynomial Set
open scoped Topology

private def arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ), Even (n + 1) → ∀ (u : Fin (n + 2) → ℝ), StrictMono u →
    u 0 = 0 → u (Fin.last (n + 1)) < 1 →
    let b := 1 - u (Fin.last (n + 1))
    let D := translationCoeff n u
    (∀ t ∈ Ioc (0 : ℝ) b, D t =
      (Lagrange.interpolate Finset.univ (fun i => t + u i)
        (fun i => (1 + Real.sqrt (1 - (t + u i))) ^ 2 / (t + u i) ^ 2)).coeff (n + 1)) ∧
    (∀ t₁ ∈ Ioc (0 : ℝ) b, ∀ t₂ ∈ Ioc (0 : ℝ) b, t₁ < t₂ →
      D t₂ - D t₁ ≤ -2 * (n + 2) * (t₂ - t₁)) ∧
    Tendsto D (𝓝[>] (0 : ℝ)) atTop ∧
    (0 < D b → ∀ t ∈ Ioc (0 : ℝ) b, D t ≠ 0) ∧
    (D b = 0 → ∀ t ∈ Ioc (0 : ℝ) b, D t = 0 ↔ t = b) ∧
    (D b < 0 → ∃! t, t ∈ Ioo (0 : ℝ) b ∧ D t = 0) ∧
    (∀ c ∈ Ioc (0 : ℝ) b, D c = 0 → ∀ t ∈ Ioc (0 : ℝ) b,
      2 * (n + 2) * |t - c| ≤ |D t|) ∧
    (∀ t ∈ Ioc (0 : ℝ) b, ∀ k : Fin (n + 2) → ℝ,
      (∀ i, k i ∈ Ioc (0 : ℝ) 1) → (∀ i, depth (k i) = t + u i) →
      (Function.Injective (fun (w : Fin (n + 2) → ℝ) i =>
        R.readout () () (finiteMultiplicityWeights w) (k i)) ↔ D t ≠ 0))

private theorem exists_parameter {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∃ k ∈ Ioc (0 : ℝ) 1, depth k = r := by
  have hc : ContinuousOn depth (Icc (0 : ℝ) 1) := by
    unfold depth
    exact (continuousOn_const.mul continuous_id.continuousOn).div
      ((continuousOn_const.add continuous_id.continuousOn).pow 2)
      (fun k hk => pow_ne_zero _ (by linarith [hk.1]))
  have h₀ : depth 0 = 0 := by norm_num [depth]
  have h₁ : depth 1 = 1 := by norm_num [depth]
  have hr' : r ∈ Icc (depth 0) (depth 1) := by
    rw [h₀, h₁]
    exact ⟨hr.1.le, hr.2⟩
  obtain ⟨k, hk, he⟩ := intermediate_value_Icc zero_le_one hc hr'
  have hne : k ≠ 0 := by
    rintro rfl
    norm_num [depth] at he
    exact hr.1.ne' he.symm
  exact ⟨k, ⟨lt_of_le_of_ne hk.1 (Ne.symm hne), hk.2⟩, he⟩

private theorem rejected_law : ¬ arena.Law (constantReadout 0) := by
  intro h
  let u (i : Fin 3) : ℝ := (i.val : ℝ) / 4
  have hmono : StrictMono u := by
    intro i j hij
    have hval : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
    dsimp [u]
    linarith
  have hzero : u 0 = 0 := by norm_num [u]
  have hmax : u (Fin.last 2) < 1 := by norm_num [u, Fin.last]
  let b := 1 - u (Fin.last 2)
  have hb : 0 < b := sub_pos.2 hmax
  have hfixed := h 1 (by decide) u hmono hzero hmax
  have hlarge : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < translationCoeff 1 u t :=
    hfixed.2.2.1.eventually (eventually_gt_atTop 0)
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) b := Ioo_mem_nhdsGT hb
  obtain ⟨t, ht, hD⟩ := (hmem.and hlarge).exists
  have hdepth (i : Fin 3) : t + u i ∈ Ioc (0 : ℝ) 1 := by
    have hmin := hmono.monotone (Fin.zero_le i)
    have hmax' := hmono.monotone (Fin.le_last i)
    exact ⟨by linarith [ht.1], by linarith [ht.2, show b = 1 - u (Fin.last 2) from rfl]⟩
  choose k hk hmatch using fun i => exists_parameter (hdepth i)
  have hinj := (hfixed.2.2.2.2.2.2.2 t ⟨ht.1, ht.2.le⟩ k hk hmatch).mpr hD.ne'
  have he : (fun _ : Fin 3 => (0 : ℝ)) = (fun _ => 1) := hinj rfl
  have hz := congrFun he (0 : Fin 3)
  norm_num at hz

def family : Registration arena (type_of% @translated_sampling_classification) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@translated_sampling_classification, constantReadout 0, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual (constantReadout 0) rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@translated_sampling_classification) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient.translated_sampling_classification.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "arg",
        "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient
