import D5.S3.ObserverMemory.FeistelCells.InformationRate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observations of the information per tick as a function of the number of axes, in the mean of a
public step and in the information about one private word. -/

namespace Reg.D5.S3.ObserverMemory.FeistelCells.InformationRate

open _root_.D5.S3.Entropy.MutualInformation
open _root_.D5.S3.Entropy.Forgetting.CapacityMonotone
open _root_.D5.S3.ObserverMemory.FeistelCells.Indistinguishability
open _root_.D5.S3.ObserverMemory.FeistelCells.ReadingSpectrum
open _root_.D5.S3.ObserverMemory.FeistelCells.MaskedInformation
open _root_.D5.S3.ObserverMemory.FeistelCells.InformationRate
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

universe u v

/-- The entropy of a quarter is nonnegative, so the rate per axis `(3 + H(1/4)) / 4` is positive. -/
private theorem rate_pos : 0 < 3 + quarterEntropy := by
  have h : 0 ≤ quarterEntropy :=
    div_nonneg (Real.binEntropy_nonneg (by norm_num) (by norm_num)) (Real.log_pos one_lt_two).le
  linarith

/-- The initial law that puts all its weight on one state of two axes. -/
private def pointLaw : PUnit.{u + 1} × State 2 → ℝ := fun x => if x = (PUnit.unit, 0) then 1 else 0

private theorem pointLaw_mem : (∀ x, 0 ≤ pointLaw.{u} x) ∧ ∑ x, pointLaw.{u} x = 1 := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold pointLaw
    split_ifs <;> norm_num
  · unfold pointLaw
    rw [Finset.sum_ite_eq' Finset.univ (PUnit.unit, 0) fun _ => (1 : ℝ)]
    simp

/-- The rate as a function of the number of axes. -/
private abbrev rateSignature := signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def rateActual : Realization rateSignature :=
  realize rateSignature (fun _ _ d => (d : ℝ) * (3 + quarterEntropy) / 4) (fun e => nomatch e)

private def rateRejected : Realization rateSignature :=
  realize rateSignature (fun _ _ d => (d : ℝ) * (3 + quarterEntropy) / 4 + 5) (fun e => nomatch e)

private theorem rate_dependence : ObservationalDependence rateSignature rateActual := by
  intro i
  cases i
  refine ⟨(), 0, 1, fun h => ?_⟩
  change ((0 : ℕ) : ℝ) * (3 + quarterEntropy) / 4 = ((1 : ℕ) : ℝ) * (3 + quarterEntropy) / 4 at h
  push_cast at h
  linarith [rate_pos]

/-! ### The mean information of a public step -/

private abbrev meanArena : Arena where
  signature := rateSignature
  Law R := ∀ {d : ℕ} [NeZero d] {𝒜 : Type u} [Fintype 𝒜] {T : ℕ}, 2 ≤ d →
    ∀ (μ : 𝒜 × State d → ℝ) (σ : 𝒜 → List (Bits d) → Bits d),
    (∀ t : ℕ, 2 ≤ t → t ≤ T + 1 →
      ∑ ω : Sample 𝒜 d T, mass μ T ω * stepBits (position σ t ω) =
        (∑ x, μ x) * R.readout () () d) ∧
    ∀ t : ℕ, 1 ≤ t → t ≤ T →
      ∀ φ : (𝒜 × Bits d) × (Fin (t + 1) → Bits d) × (Fin (t + 1) → Bits d) → ℝ,
        ∑ ω : Sample 𝒜 d T,
            mass μ T ω * (φ (publicPast id σ t ω) * stepBits (position σ (t + 1) ω)) =
          (∑ ω : Sample 𝒜 d T, mass μ T ω * φ (publicPast id σ t ω)) *
            (d * (3 + quarterEntropy) / 4)

private theorem mean_rejected : ¬ meanArena.{u}.Law rateRejected := by
  intro h
  have h1 := (h (d := 2) (T := 1) le_rfl pointLaw fun _ _ => 0).1 2 le_rfl le_rfl
  have h2 := (mean_stepBits (d := 2) (T := 1) le_rfl pointLaw fun _ _ => 0).1 2 le_rfl le_rfl
  have h3 := h2.symm.trans h1
  rw [pointLaw_mem.2] at h3
  change (1 : ℝ) * (((2 : ℕ) : ℝ) * (3 + quarterEntropy) / 4) =
    1 * (((2 : ℕ) : ℝ) * (3 + quarterEntropy) / 4 + 5) at h3
  linarith

def meanSource : Registration meanArena.{u} (type_of% @mean_stepBits.{u}) where
  actual := rateActual
  bridge := Iff.rfl
  variation := ⟨mean_stepBits, rateRejected, mean_rejected⟩
  sensitivity := sensitivity meanArena.Law rateActual rateRejected mean_rejected
  dependence := rate_dependence

def meanAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mean_stepBits.{u}) (Realization rateSignature) Unit Unit where
  unitName := .str ``mean_stepBits "audit"
  realizationName := ``meanSource
  realizationSource := none
  generated := false
  arena := .source ⟨meanArena⟩
  objectArena := .source ⟨meanArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source meanArena ⟨meanSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rateSignature rateActual.readout rateActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.InformationRate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The information about one private word -/

private abbrev wordArena : Arena where
  signature := rateSignature
  Law R := ∀ {d : ℕ} [NeZero d] {𝒜 : Type u} [Fintype 𝒜] {T : ℕ} {𝒢 : Type v} [Fintype 𝒢], 2 ≤ d →
    ∀ μ : 𝒜 × State d → ℝ, ((∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1) →
    ∀ (g : 𝒜 → 𝒢) (σ : 𝒜 → List (Bits d) → Bits d),
    (∀ t t' : ℕ, 2 ≤ t → t < t' → t' ≤ T + 1 →
      mutualInformation
          (pushforward (fun ω => (publicPast g σ t' ω, privateWord t ω)) (mass μ T)) =
        R.readout () () d * Real.log 2) ∧
    (1 ≤ T →
      mutualInformation
          (pushforward (fun ω => (publicPast g σ (T + 1) ω, privateHistory ω)) (mass μ T)) =
        (∑ ω : Sample 𝒜 d T, mass μ T ω * stepBits (position σ 1 ω) +
          (T - 1) * (d * (3 + quarterEntropy) / 4)) * Real.log 2 ∧
      |mutualInformation
          (pushforward (fun ω => (publicPast g σ (T + 1) ω, privateHistory ω)) (mass μ T)) /
          (T * Real.log 2) - d * (3 + quarterEntropy) / 4| ≤
        d * (1 - quarterEntropy) / (4 * T))

private theorem word_rejected : ¬ wordArena.{u, v}.Law rateRejected := by
  intro h
  have h1 := (h (d := 2) (T := 2) le_rfl pointLaw pointLaw_mem (fun _ => PUnit.unit.{v + 1})
    fun _ _ => 0).1 2 3 le_rfl (by norm_num) le_rfl
  have h2 := (information_per_tick (d := 2) (T := 2) le_rfl pointLaw pointLaw_mem
    (fun _ => PUnit.unit.{v + 1}) fun _ _ => 0).1 2 3 le_rfl (by norm_num) le_rfl
  have h3 := mul_right_cancel₀ (Real.log_pos one_lt_two).ne' (h2.symm.trans h1)
  change ((2 : ℕ) : ℝ) * (3 + quarterEntropy) / 4 = ((2 : ℕ) : ℝ) * (3 + quarterEntropy) / 4 + 5
    at h3
  linarith

def wordSource : Registration wordArena.{u, v} (type_of% @information_per_tick.{u, v}) where
  actual := rateActual
  bridge := Iff.rfl
  variation := ⟨information_per_tick, rateRejected, word_rejected⟩
  sensitivity := sensitivity wordArena.Law rateActual rateRejected word_rejected
  dependence := rate_dependence

def wordAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@information_per_tick.{u, v}) (Realization rateSignature) Unit Unit where
  unitName := .str ``information_per_tick "audit"
  realizationName := ``wordSource
  realizationSource := none
  generated := false
  arena := .source ⟨wordArena⟩
  objectArena := .source ⟨wordArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source wordArena ⟨wordSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rateSignature rateActual.readout rateActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.InformationRate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ObserverMemory.FeistelCells.InformationRate
