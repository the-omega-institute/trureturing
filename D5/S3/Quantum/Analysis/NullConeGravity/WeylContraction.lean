/- GID: D5/S3/Quantum/Analysis/NullConeGravity/WeylContraction
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/WeylContraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict scale invariance forces a discontinuous Weyl coefficient. -/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter Topology Complex
open scoped InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.WeylContraction

/-- A normalized Weyl vector state whose two axis coefficients are continuous at zero
cannot have its first coefficient invariant under a strict real contraction.
The contraction orbit gives the fixed-vector premise for the phase argument of
Hörmann, Theorem 1.11 (doi:10.1007/s11005-021-01367-4).
See also Narnhofer–Thirring, States, Case 5 (doi:10.1007/BF00750681). -/
theorem no_regular_weyl_contraction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U V : ℝ → E ≃ₗᵢ[ℂ] E) (ψ : E) (scale : ℝ)
    (hscale : |scale| < 1) (hψ : ‖ψ‖ = 1)
    (hU : U 0 = LinearIsometryEquiv.refl ℂ E)
    (hV : V 0 = LinearIsometryEquiv.refl ℂ E)
    (hcomm : ∀ a b : ℝ, ∀ v : E,
      U a (V b v) = Complex.exp ((↑(a * b) : ℂ) * I) • V b (U a v))
    (hUcont : ContinuousAt (fun a : ℝ => ⟪ψ, U a ψ⟫_ℂ) 0)
    (hVcont : ContinuousAt (fun b : ℝ => ⟪ψ, V b ψ⟫_ℂ) 0)
    (hcontract : ∀ a : ℝ, ⟪ψ, U (scale * a) ψ⟫_ℂ = ⟪ψ, U a ψ⟫_ℂ) :
    False := by
  let f (a : ℝ) : ℂ := ⟪ψ, U a ψ⟫_ℂ
  let g (b : ℝ) : ℂ := ⟪ψ, V b ψ⟫_ℂ
  have fzero : f 0 = 1 := by
    simp [f, hU, inner_self_eq_norm_sq_to_K, hψ]
  have gzero : g 0 = 1 := by
    simp [g, hV, inner_self_eq_norm_sq_to_K, hψ]
  have iterate (a : ℝ) (n : ℕ) : f (scale ^ n * a) = f a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (hcontract (scale ^ n * a)).trans ih
  have unitCoefficient (a : ℝ) : f a = 1 := by
    have horbit : Tendsto (fun n => scale ^ n * a) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hscale).mul_const a
    have hlim : Tendsto (fun n => f (scale ^ n * a)) atTop (𝓝 (f 0)) :=
      hUcont.tendsto.comp horbit
    have hconst : Tendsto (fun n : ℕ => f (scale ^ n * a)) atTop (𝓝 (f a)) :=
      tendsto_const_nhds.congr (fun n => (iterate a n).symm)
    exact (tendsto_nhds_unique hconst hlim).trans fzero
  have fixed (a : ℝ) : U a ψ = ψ := by
    have hnorm : ‖U a ψ‖ = 1 := ((U a).norm_map ψ).trans hψ
    have hre : (f a).re = 1 := by simpa using congrArg Complex.re (unitCoefficient a)
    have sq : ‖ψ - U a ψ‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), hψ, hnorm]
      change (1 : ℝ)^2 - 2 * (f a).re + 1^2 = 0
      rw [hre]
      norm_num
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp sq))).symm
  have erasedCoefficient (b : ℝ) (hb : b ≠ 0) : g b = 0 := by
    let a := Real.pi / b
    have hab : a * b = Real.pi := by dsimp [a]; field_simp
    have phase : Complex.exp ((↑(a * b) : ℂ) * I) = -1 := by
      rw [hab, Complex.exp_pi_mul_I]
    have commute := hcomm a b ψ
    rw [fixed a, phase] at commute
    have flipped : g b = -g b := by
      calc
        g b = ⟪U a ψ, U a (V b ψ)⟫_ℂ := ((U a).inner_map_map ψ (V b ψ)).symm
        _ = -g b := by rw [fixed a, commute, inner_smul_right, neg_one_mul]
    have twice : (2 : ℂ) * g b = 0 := by
      rw [two_mul]
      nth_rw 2 [flipped]
      exact add_neg_cancel _
    exact (mul_eq_zero.mp twice).resolve_left (by norm_num)
  let seq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hseq : Tendsto seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun n => g (seq n)) atTop (𝓝 (g 0)) := hVcont.tendsto.comp hseq
  have hr : Tendsto (fun n => g (seq n)) atTop (𝓝 (0 : ℂ)) := by
    refine tendsto_const_nhds.congr (fun n => ?_)
    have hn : seq n ≠ 0 := by dsimp [seq]; positivity
    exact (erasedCoefficient (seq n) hn).symm
  exact zero_ne_one ((tendsto_nhds_unique hr hl).trans gzero)

end D5.S3.Quantum.Analysis.NullConeGravity.WeylContraction
