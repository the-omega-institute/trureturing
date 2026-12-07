/- GID: D5/S3/Quantum/Analysis/NullConeGravity/DiscreteWeylShear
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/DiscreteWeylShear
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Discrete Weyl shear invariance forces a discontinuous vector-state coefficient. -/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter Topology Complex
open scoped InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.DiscreteWeylShear

/-- A nonzero discrete shear cannot preserve a regular normalized Weyl vector state. -/
theorem no_stationary_regular_weyl_shear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (W : ℝ → ℝ → E ≃ₗᵢ[ℂ] E) (ψ : E) (τ : ℝ)
    (hτ : τ ≠ 0) (hψ : ‖ψ‖ = 1) (hzero : W 0 0 = LinearIsometryEquiv.refl ℂ E)
    (hcomm : ∀ a b : ℝ, ∀ v : E,
      W 0 b (W a 0 v) = Complex.exp ((↑(a * b) : ℂ) * I) • W a 0 (W 0 b v))
    (hcont : ∀ b : ℝ, ContinuousAt (fun a : ℝ => ⟪ψ, W a b ψ⟫_ℂ) 0)
    (hshear : ∀ a b : ℝ, ⟪ψ, W a (b + τ * a) ψ⟫_ℂ = ⟪ψ, W a b ψ⟫_ℂ) :
    False := by
  let φ (a b : ℝ) : ℂ := ⟪ψ, W a b ψ⟫_ℂ
  have hone : φ 0 0 = 1 := by
    simp [φ, hzero, inner_self_eq_norm_sq_to_K, hψ]
  have iterate (a : ℝ) (n : ℕ) : φ a ((n : ℝ) * (τ * a)) = φ a 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (hshear a ((n : ℝ) * (τ * a))).trans ih
  have vertical (b : ℝ) : φ 0 b = 1 := by
    let seq (n : ℕ) : ℝ := (b / τ) * (1 / ((n : ℝ) + 1))
    have hseq : Tendsto seq atTop (𝓝 0) := by
      simpa [seq] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b / τ)
    have eqseq (n : ℕ) : φ (seq n) b = φ (seq n) 0 := by
      have un : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hmul : ((n : ℝ) + 1) * (τ * seq n) = b := by
        dsimp [seq]
        field_simp
      simpa only [Nat.cast_succ, hmul] using iterate (seq n) (n + 1)
    have hb : Tendsto (fun n => φ (seq n) b) atTop (𝓝 (φ 0 b)) := (hcont b).tendsto.comp hseq
    have h0 : Tendsto (fun n => φ (seq n) b) atTop (𝓝 (φ 0 0)) := by
      exact ((hcont 0).tendsto.comp hseq).congr (fun n => (eqseq n).symm)
    exact (tendsto_nhds_unique hb h0).trans hone
  have fixed (b : ℝ) : W 0 b ψ = ψ := by
    have hnorm : ‖W 0 b ψ‖ = 1 := ((W 0 b).norm_map ψ).trans hψ
    have hre : (⟪ψ, W 0 b ψ⟫_ℂ).re = 1 := by
      rw [show ⟪ψ, W 0 b ψ⟫_ℂ = 1 from vertical b]
      simp
    have sq : ‖ψ - W 0 b ψ‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), hψ, hnorm]
      change (1 : ℝ)^2 - 2 * (⟪ψ, W 0 b ψ⟫_ℂ).re + 1^2 = 0
      rw [hre]
      norm_num
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp sq))).symm
  have horizontal (a : ℝ) (ha : a ≠ 0) : φ a 0 = 0 := by
    let b := Real.pi / a
    have hab : a * b = Real.pi := by dsimp [b]; field_simp
    have phase : Complex.exp ((↑(a * b) : ℂ) * I) = -1 := by
      rw [hab, Complex.exp_pi_mul_I]
    have commute := hcomm a b ψ
    rw [fixed b, phase] at commute
    have eq : φ a 0 = -φ a 0 := by
      calc
        φ a 0 = ⟪W 0 b ψ, W 0 b (W a 0 ψ)⟫_ℂ :=
          ((W 0 b).inner_map_map ψ (W a 0 ψ)).symm
        _ = -φ a 0 := by
          rw [fixed b, commute, inner_smul_right, neg_one_mul]
    have twice : (2 : ℂ) * φ a 0 = 0 := by
      rw [two_mul]
      nth_rw 2 [eq]
      exact add_neg_cancel _
    exact (mul_eq_zero.mp twice).resolve_left (by norm_num)
  let seq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hseq : Tendsto seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun n => φ (seq n) 0) atTop (𝓝 (φ 0 0)) := (hcont 0).tendsto.comp hseq
  have hr : Tendsto (fun n => φ (seq n) 0) atTop (𝓝 (0 : ℂ)) := by
    refine tendsto_const_nhds.congr (fun n => ?_)
    have hn : seq n ≠ 0 := by dsimp [seq]; positivity
    exact (horizontal (seq n) hn).symm
  exact zero_ne_one ((tendsto_nhds_unique hr hl).trans hone)


end D5.S3.Quantum.Analysis.NullConeGravity.DiscreteWeylShear
