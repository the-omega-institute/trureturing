/- GID: D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/OscillatorEnergy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite photon expectation for one-mode Schwartz position kernels. -/

import D5.S3.Quantum.Analysis.Wigner.MomentumCommutator
import D5.S3.Quantum.Analysis.PhysicalHermiteTests
import D5.S3.Quantum.Analysis.Hermite.PhysicalProductOrthonormality
import Mathlib.Analysis.PSeries
import OmegaBuild.Commands

/-! # One-mode photon expectation for Schwartz position kernels -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory InnerProductSpace NullConeGravity
open D5.S3.Quantum.Analysis.PhysicalHermiteTests
open D5.S3.Quantum.Analysis.SchwartzCutoffGraph
open D5.S3.Quantum.Analysis.Hermite.PhysicalProductTotality
open D5.S3.Quantum.Analysis.Hermite.PhysicalProductOrthonormality
open scoped ComplexConjugate ComplexOrder InnerProductSpace LineDeriv SchwartzMap

namespace D5.S3.Quantum.Analysis.Wigner

local notation "μ" => (volume : Measure ℝ)
local notation "H₁" => Lp ℂ 2 μ

private def oneMode : ℝ ≃ₗᵢ[ℝ] Space 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private theorem oneMode_apply (x : ℝ) (j : Fin 1) : oneMode x j = x :=
  OrthonormalBasis.singleton_repr _ _

private theorem oneMode_basis : oneMode 1 = (EuclideanSpace.basisFun (Fin 1) ℝ) 0 := by
  ext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  simp [oneMode_apply, EuclideanSpace.basisFun_apply]

private theorem unit_value (n : ℕ) (x : Space 1) :
    value 1 1 (fun _ => 1) (fun _ => 1) (fun _ => n) x =
      physicalHermite 1 1 (fun _ => 1) (fun _ => 1) (fun _ => n) x := by
  unfold value physicalHermite width
  simp only [mul_one, div_one, Real.sqrt_one, Fin.prod_univ_one, one_mul, pow_two,
    Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [show Int.castRingHom ℝ = algebraMap ℤ ℝ by ext; simp]
  apply Complex.ofReal_inj.mpr
  rw [mul_comm (Real.sqrt Real.pi) (n.factorial : ℝ)]

private theorem transport_oscillator (φ : 𝓢(Space 1, ℂ)) :
    oscillatorTest (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        oneMode.toContinuousLinearEquiv φ) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ oneMode.toContinuousLinearEquiv
        (differential 1 (fun _ => 1 / 2) (fun _ => 1 / 2) φ) := by
  have he : oneMode.toContinuousLinearEquiv (1 : ℝ) =
      (EuclideanSpace.basisFun (Fin 1) ℝ) 0 := oneMode_basis
  have h₁ : (fun x : ℝ => x ^ 2).HasTemperateGrowth :=
    (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth.pow 2
  have h₂ : (fun x : Space 1 => x 0 ^ 2).HasTemperateGrowth :=
    (EuclideanSpace.proj (0 : Fin 1)).hasTemperateGrowth.pow 2
  have heval (x : ℝ) : (oneMode.toContinuousLinearEquiv x).ofLp 0 = x := oneMode_apply x 0
  ext x
  unfold oscillatorTest differential
  simp only [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv, he, Fin.sum_univ_one]
  simp only [smul_apply, sub_apply, add_apply, Complex.real_smul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply h₁, SchwartzMap.smulLeftCLM_apply_apply h₂,
    heval, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_neg]
  ring

/-- The normalized physical Hermite tests in the one-mode position representation,
with oscillator eigenvalues (n + 1/2). -/
theorem one_mode_hermite_tests :
    ∃ f : ℕ → 𝓢(ℝ, ℂ),
      (∀ n x, f n x = physicalHermite 1 1 (fun _ => 1) (fun _ => 1) (fun _ => n) (oneMode x)) ∧
      (∀ n, oscillatorTest (f n) = ((n : ℝ) + 1 / 2) • f n) ∧
      Orthonormal ℂ (fun n => (f n).toLp 2 μ) := by
  choose φ hφ hosc _ using fun n : ℕ =>
    physical_hermite_tests 1 1 (fun _ => 1) (fun _ => 1) one_pos (fun _ => one_pos)
      (fun _ => one_pos) (fun _ => n)
  let f (n : ℕ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ oneMode.toContinuousLinearEquiv (φ n)
  have hf (n : ℕ) (x : ℝ) :
      f n x =
      physicalHermite 1 1 (fun _ => 1) (fun _ => 1) (fun _ => n) (oneMode x) :=
    (hφ n (oneMode x)).trans (unit_value n (oneMode x))
  refine ⟨f, hf, ?_, orthonormal_iff_ite.mpr ?_⟩
  · intro n
    dsimp only [f]
    have hh := hosc n
    norm_num only [one_pow, mul_one, one_mul, Fin.sum_univ_one] at hh
    rw [transport_oscillator, hh]
    ext x
    rfl
  · intro i j
    rw [L2.inner_def]
    have hmeasure : MeasurePreserving oneMode μ (volume : Measure (Space 1)) :=
      oneMode.measurePreserving
    let E (n : ℕ) := physicalHermite 1 1 (fun _ => 1) (fun _ => 1) (fun _ => n)
    have h := physical_product_orthonormal_integral 1 1 (fun _ => 1) (fun _ => 1) one_pos
      (fun _ => one_pos) (fun _ => one_pos) (fun _ => i) (fun _ => j)
    calc
      _ = ∫ x : ℝ, E i (oneMode x) * E j (oneMode x) := by
        apply integral_congr_ae
        filter_upwards [(f i).coeFn_toLp 2 μ, (f j).coeFn_toLp 2 μ] with x hx hy
        rw [RCLike.inner_apply', hx, hy, hf, hf]
        simp only [E, physicalHermite, map_prod, Complex.conj_ofReal]
      _ = ∫ x : Space 1, E i x * E j x :=
        hmeasure.integral_comp oneMode.toHomeomorph.measurableEmbedding
          (fun x : Space 1 => E i x * E j x)
      _ = _ := by
        rw [h]
        simp only [funext_iff, forall_const]

private theorem one_mode_hermite_orthogonalComplement (f : ℕ → 𝓢(ℝ, ℂ))
    (hf : ∀ n x, f n x =
      physicalHermite 1 1 (fun _ => 1) (fun _ => 1) (fun _ => n) (oneMode x)) :
    (Submodule.span ℂ (Set.range (fun n => (f n).toLp 2 μ)))ᗮ = ⊥ := by
  apply (Submodule.eq_bot_iff _).2
  intro u hu
  let E (n : ℕ) := physicalHermite 1 1 (fun _ => 1) (fun _ => 1) (fun _ => n)
  let U (y : Space 1) := u (oneMode.symm y)
  have hs : MeasurePreserving oneMode.symm (volume : Measure (Space 1)) μ :=
    oneMode.symm.measurePreserving
  have hp : MeasurePreserving oneMode μ (volume : Measure (Space 1)) := oneMode.measurePreserving
  have hU : MemLp U 2 volume := (Lp.memLp u).comp_measurePreserving hs
  have horth (n : ℕ) : ⟪(f n).toLp 2 μ, u⟫_ℂ = 0 :=
    hu _ (Submodule.subset_span (Set.mem_range_self n))
  have htest (alpha : Fin 1 → ℕ) :
      (∫ y : Space 1, physicalHermite 1 1 (fun _ => 1) (fun _ => 1) alpha y * U y) = 0 := by
    let n := alpha 0
    have ha : alpha = fun _ => n := by
      funext j
      rw [show j = 0 from Subsingleton.elim _ _]
    rw [ha]
    calc
      _ = ∫ x : ℝ, E n (oneMode x) * U (oneMode x) :=
        (hp.integral_comp oneMode.toHomeomorph.measurableEmbedding
          (fun y : Space 1 => E n y * U y)).symm
      _ = ⟪(f n).toLp 2 μ, u⟫_ℂ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [(f n).coeFn_toLp 2 μ] with x hx
        rw [RCLike.inner_apply', hx, hf]
        simp only [E, U, oneMode.symm_apply_apply, physicalHermite, map_prod, Complex.conj_ofReal]
      _ = 0 := horth n
  have hzero := (physical_product_totality 1 1 (fun _ => 1) (fun _ => 1) one_pos
    (fun _ => one_pos) (fun _ => one_pos)).2 U hU htest
  apply Lp.ext
  filter_upwards [hp.quasiMeasurePreserving.ae hzero, Lp.coeFn_zero ℂ 2 μ] with x hx hx'
  simpa only [U, oneMode.symm_apply_apply, Pi.zero_apply, hx'] using hx

/-- The physical normalized Hermite eigenfunctions form a Hilbert basis on position L². -/
theorem one_mode_oscillator_basis :
    ∃ (b : HilbertBasis ℕ ℂ H₁) (f : ℕ → 𝓢(ℝ, ℂ)),
      (∀ n x, f n x = physicalHermite 1 1 (fun _ => 1) (fun _ => 1) (fun _ => n) (oneMode x)) ∧
      (∀ n, oscillatorTest (f n) = ((n : ℝ) + 1 / 2) • f n) ∧
      ∀ n, b n = (f n).toLp 2 μ := by
  obtain ⟨f, hf, hosc, ho⟩ := one_mode_hermite_tests
  let b := HilbertBasis.mkOfOrthogonalEqBot ho (one_mode_hermite_orthogonalComplement f hf)
  refine ⟨b, f, hf, hosc, fun n => ?_⟩
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot ho
    (one_mode_hermite_orthogonalComplement f hf)) n

private def kernelOp (K : 𝓢(ℝ × ℝ, ℂ)) : H₁ →L[ℂ] H₁ :=
  integralKernelOp μ K (K.memLp 2 volume)

/-- Three oscillator actions on the output variable bound the weighted Hermite
diagonal by a summable reciprocal square. -/
theorem oscillator_weighted_diagonal_summable (K : 𝓢(ℝ × ℝ, ℂ))
    (f : ℕ → 𝓢(ℝ, ℂ)) (hf : ∀ n, oscillatorTest (f n) = ((n : ℝ) + 1 / 2) • f n)
    (hw : ∀ n, ‖(f n).toLp 2 μ‖ = 1) :
    Summable fun n : ℕ => (n : ℝ) *
      (⟪(f n).toLp 2 μ, kernelOp K ((f n).toLp 2 μ)⟫_ℂ).re := by
  let level (n : ℕ) := (n : ℝ) + 1 / 2
  let v (n : ℕ) := (f n).toLp 2 μ
  let K₃ := oscillatorKernel (oscillatorKernel (oscillatorKernel K))
  have hTest (n : ℕ) : (oscillatorTest (f n)).toLp 2 μ = (level n : ℂ) • v n := by
    rw [hf]
    change SchwartzMap.toLpCLM ℂ ℂ 2 μ ((level n : ℂ) • f n) = _
    rw [map_smul]
    rfl
  have hstep (L : 𝓢(ℝ × ℝ, ℂ)) (n : ℕ) :
      ⟪v n, kernelOp (oscillatorKernel L) (v n)⟫_ℂ =
        (level n : ℂ) * ⟪v n, kernelOp L (v n)⟫_ℂ := by
    have h := oscillator_kernel_pair L (f n) (f n)
    change ⟪v n, kernelOp (oscillatorKernel L) (v n)⟫_ℂ =
      ⟪(oscillatorTest (f n)).toLp 2 μ, kernelOp L (v n)⟫_ℂ at h
    simpa only [hTest, inner_smul_left, Complex.conj_ofReal] using h
  have hcube (n : ℕ) : ⟪v n, kernelOp K₃ (v n)⟫_ℂ =
      (level n : ℂ) ^ 3 * ⟪v n, kernelOp K (v n)⟫_ℂ := by
    simp only [K₃, hstep]
    ring
  have hbound (n : ℕ) :
      ‖⟪v n, kernelOp K (v n)⟫_ℂ‖ ≤ ‖kernelOp K₃‖ / (level n) ^ 3 := by
    have hlevel : 0 < level n := by dsimp [level]; positivity
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm, ← Real.norm_of_nonneg hlevel.le, ← Complex.norm_real, ← norm_pow, ← norm_mul,
      ← hcube]
    calc
      _ ≤ ‖v n‖ * ‖kernelOp K₃ (v n)‖ := norm_inner_le_norm _ _
      _ ≤ ‖v n‖ * (‖kernelOp K₃‖ * ‖v n‖) :=
        mul_le_mul_of_nonneg_left ((kernelOp K₃).le_opNorm _) (norm_nonneg _)
      _ = _ := by simp only [v, hw, one_mul, mul_one]
  have hs : Summable (fun n : ℕ => ‖kernelOp K₃‖ * 8 * (1 / ((n : ℝ) + 1) ^ 2)) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    have h' := (summable_nat_add_iff 1).2 h
    simpa only [Nat.cast_add, Nat.cast_one] using h'.mul_left (‖kernelOp K₃‖ * 8)
  refine hs.of_norm_bounded (fun n => ?_)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hlevel : 0 < level n := by dsimp [level]; positivity
  have h₁ : (n : ℝ) + 1 ≤ 2 * level n := by dsimp [level]; linarith
  have h₂ : (n : ℝ) * ((n : ℝ) + 1) ^ 2 ≤ 8 * level n ^ 3 := by
    have hc := pow_le_pow_left₀ (show 0 ≤ (n : ℝ) + 1 by positivity) h₁ 3
    calc
      _ ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) + 1)]
      _ ≤ _ := by nlinarith
  calc
    _ = (n : ℝ) * |(⟪v n, kernelOp K (v n)⟫_ℂ).re| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
    _ ≤ (n : ℝ) * ‖⟪v n, kernelOp K (v n)⟫_ℂ‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hn
    _ ≤ (n : ℝ) * (‖kernelOp K₃‖ / (level n) ^ 3) := mul_le_mul_of_nonneg_left (hbound n) hn
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left h₂ (norm_nonneg (kernelOp K₃))
      field_simp
      nlinarith

/-- A position operator has finite photon expectation when its weighted diagonal
in the normalized physical oscillator basis is summable. -/
def FinitePhotonExpectation (ρ : H₁ →L[ℂ] H₁) : Prop :=
  ∃ (b : HilbertBasis ℕ ℂ H₁) (f : ℕ → 𝓢(ℝ, ℂ)),
    (∀ n x, f n x = physicalHermite 1 1 (fun _ => 1) (fun _ => 1) (fun _ => n) (oneMode x)) ∧
    (∀ n, oscillatorTest (f n) = ((n : ℝ) + 1 / 2) • f n) ∧
    (∀ n, b n = (f n).toLp 2 μ) ∧
    Summable (fun n : ℕ => (n : ℝ) * (⟪b n, ρ (b n)⟫_ℂ).re)

/-- Every operator given by a jointly Schwartz position kernel has a summable
photon-number diagonal in the actual oscillator basis. -/
theorem schwartz_kernel_finite_photon_expectation (K : 𝓢(ℝ × ℝ, ℂ)) :
    FinitePhotonExpectation (integralKernelOp μ K (K.memLp 2 volume)) := by
  obtain ⟨b, f, hf, hosc, he⟩ := one_mode_oscillator_basis
  have hn (n : ℕ) : ‖(f n).toLp 2 μ‖ = 1 := he n ▸ b.orthonormal.1 n
  refine ⟨b, f, hf, hosc, he, ?_⟩
  simpa only [he, kernelOp] using oscillator_weighted_diagonal_summable K f hosc hn

end D5.S3.Quantum.Analysis.Wigner
