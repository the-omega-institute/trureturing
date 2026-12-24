/- GID: D5/S3/Analytic/Fourier/CauchyCornerTailSecondCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerTailSecondCorrection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quadratic relative correction for the full trace norm of a distant Cauchy tail. -/

import D5.S3.Analytic.Fourier.CauchyCornerTailCorrection
import Batteries.Tactic.OpenPrivate

/-! # The second relative correction of the distant Cauchy tail -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set NullConeGravity HilbertSchmidt
open scoped ENNReal InnerProductSpace

namespace D5.S3.Analytic.Fourier.CauchyCornerTailSecondCorrection

open CauchyCornerTail
open CauchyCornerTrace (denom denom_re)
open D5.S3.Quantum.Analysis.Hankel (rankOneTrace rankOneTrace_norm)

open private inversePower inversePower_memLp inversePower_inner real_inversePower_integral
  inversePower_toLp_star separated_memLp separated_op kernel_add shift shift_norm_le
  supported_inverse_bound from D5.S3.Analytic.Fourier.CauchyCornerTailCorrection
open CauchyCornerThin.Rows (rowConstant rowConstant_norm multiplier_norm)

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)
local notation "Line" => (Lp ℂ 2 vol)

private def radius (a m : ℝ) : ℝ := Real.sqrt (a ^ 2 + m ^ 2)

private def outputRow (a m : ℝ) (j : ℕ) : ℝ → ℂ :=
  (Ioo 0 m).indicator fun u => Complex.I * (-shift a u) ^ j

private theorem outputRow_measurable (a m : ℝ) (j : ℕ) :
    Measurable (outputRow a m j) := by
  unfold outputRow shift
  exact (by fun_prop : Measurable (fun u : ℝ => Complex.I * (-(↑u + Complex.I * ↑a)) ^ j)).indicator
    measurableSet_Ioo

private theorem outputRow_bound (a m : ℝ) (j : ℕ) (u : ℝ) :
    ‖outputRow a m j u‖ ≤ ‖radius a m ^ j • rowConstant m u‖ := by
  by_cases hu : u ∈ Ioo 0 m
  · have h := pow_le_pow_left₀ (norm_nonneg _) (shift_norm_le (a := a) hu) j
    simpa [outputRow, rowConstant, hu, norm_mul, norm_pow, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), radius] using h
  · simp [outputRow, rowConstant, hu]

private theorem outputRow_memLp {a m : ℝ} (hm : 0 ≤ m) (j : ℕ) :
    MemLp (outputRow a m j) 2 vol :=
  (((rowConstant_norm hm).choose.const_smul (radius a m ^ j)).norm).mono'
    (outputRow_measurable a m j).aestronglyMeasurable (.of_forall (outputRow_bound a m j))

private theorem outputRow_norm {a m : ℝ} (hm : 0 ≤ m) (j : ℕ) :
    ‖(outputRow_memLp (a := a) hm j).toLp _‖ ≤ radius a m ^ j * Real.sqrt m := by
  obtain ⟨hu, hnorm⟩ := rowConstant_norm hm
  calc
    _ ≤ ‖radius a m ^ j • hu.toLp (rowConstant m)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(outputRow_memLp (a := a) hm j).coeFn_toLp, hu.coeFn_toLp,
        Lp.coeFn_smul (radius a m ^ j) (hu.toLp (rowConstant m))] with u hx hy hs
      simpa only [hx, hs, Pi.smul_apply, hy] using outputRow_bound a m j u
    _ = _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unfold radius; positivity), hnorm]

private def termKernel (a m N : ℝ) (j : ℕ) (xy : ℝ × ℝ) : ℂ :=
  outputRow a m j xy.1 * inversePower N (j + 1) xy.2

private theorem term_memLp {a m N : ℝ} (hm : 0 ≤ m) (hN : 0 < N) (j : ℕ) :
    MemLp (termKernel a m N j) 2 volPair :=
  separated_memLp (outputRow_memLp hm j) (inversePower_memLp hN (Nat.succ_pos j))

private def term {a m N : ℝ} (hm : 0 ≤ m) (hN : 0 < N) (j : ℕ) : TraceClass Line :=
  rankOneTrace ((outputRow_memLp (a := a) hm j).toLp _)
    ((inversePower_memLp hN (Nat.succ_pos j)).star.toLp _)

private theorem term_op {a m N : ℝ} (hm : 0 ≤ m) (hN : 0 < N) (j : ℕ) :
    integralKernelOp vol (termKernel a m N j) (term_memLp hm hN j) =
      (term (a := a) hm hN j).1 :=
  separated_op (outputRow_memLp hm j) (inversePower_memLp hN (Nat.succ_pos j))

private theorem inversePower_norm_sq {N : ℝ} (hN : 0 < N) (j : ℕ) :
    ‖(inversePower_memLp hN (Nat.succ_pos j)).toLp _‖ ^ 2 =
      1 / ((2 * j + 1 : ℕ) * N ^ (2 * j + 1)) := by
  have hi := inversePower_inner hN (Nat.succ_pos j) (Nat.succ_pos j)
  have hk : 1 < (j + 1) + (j + 1) := by omega
  rw [real_inversePower_integral hN hk] at hi
  have he := congrArg Complex.re hi
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re] at he
  have hk' : (((j + 1) + (j + 1) : ℕ) : ℝ) - 1 = ((2 * j + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [show (1 : ℝ) - ↑((j + 1) + (j + 1)) = -((2 * j + 1 : ℕ) : ℝ) by linarith,
    neg_div_neg_eq, hk', Real.rpow_natCast] at he
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_inv, mul_comm] using he

private theorem term_norm {a m N : ℝ} (hm : 0 ≤ m) (hN : 0 < N) (j : ℕ) :
    ‖term (a := a) hm hN j‖ ≤ Real.sqrt (m / N) * (radius a m / N) ^ j := by
  have hIn : ‖(inversePower_memLp hN (Nat.succ_pos j)).toLp _‖ ≤
      (Real.sqrt N * N ^ j)⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [inversePower_norm_sq hN j, inv_pow, mul_pow, Real.sq_sqrt hN.le, ← pow_mul]
    rw [show N * N ^ (j * 2) = N ^ (2 * j + 1) by rw [Nat.mul_comm j, pow_succ']]
    rw [← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ 2 * j + 1 by omega))
  unfold term
  rw [rankOneTrace_norm, inversePower_toLp_star (inversePower_memLp hN (Nat.succ_pos j))]
  calc
    _ ≤ (radius a m ^ j * Real.sqrt m) * (Real.sqrt N * N ^ j)⁻¹ :=
      mul_le_mul (outputRow_norm hm j) hIn (norm_nonneg _) (by unfold radius; positivity)
    _ = _ := by rw [Real.sqrt_div hm, div_pow]; ring

private def approximation {a m N : ℝ} (hm : 0 ≤ m) (hN : 0 < N) : TraceClass Line :=
  term (a := a) hm hN 0 + term (a := a) hm hN 1 + term (a := a) hm hN 2

private theorem scalar_residual (v z : ℂ) (hv : v ≠ 0) (hd : v + z ≠ 0) :
    let R := Complex.I / (v + z) -
      (Complex.I * (v ^ 1)⁻¹ + Complex.I * (-z) * (v ^ 2)⁻¹ +
        Complex.I * (-z) ^ 2 * (v ^ 3)⁻¹)
    R + z * R * v⁻¹ = Complex.I * (-z) ^ 3 * (v ^ 4)⁻¹ := by
  dsimp
  field_simp
  ring

set_option maxHeartbeats 1000000 in
-- The operator congruences elaborate dependent MemLp witnesses.
private theorem approximation_remainder {a m N : ℝ}
    (ha : 0 < a) (hm : 0 < m) (hN : 0 < N)
    (hδ : radius a m / N < 1)
    (hK : MemLp (tailKernel a m (Ioi N)) 2 volPair)
    (hT : IsTraceClass (integralKernelOp vol (tailKernel a m (Ioi N)) hK)) :
    ‖TraceClass.ofOperator _ hT - approximation (a := a) hm.le hN‖ ≤
      Real.sqrt (m / N) * (radius a m / N) ^ 3 / (1 - radius a m / N) := by
  let K := tailKernel a m (Ioi N)
  let L := termKernel a m N 0 + termKernel a m N 1 + termKernel a m N 2
  let R := K - L
  have hL : MemLp L 2 volPair :=
    ((term_memLp hm.le hN 0).add (term_memLp hm.le hN 1)).add (term_memLp hm.le hN 2)
  have hR : MemLp R 2 volPair := hK.sub hL
  let D := TraceClass.ofOperator _ hT - approximation (a := a) hm.le hN
  have hD : D.1 = integralKernelOp vol R hR := by
    have hsum : K =ᵐ[volPair] R + L := .of_forall fun xy => by
      change K xy = K xy - L xy + L xy
      ring
    have hLO : integralKernelOp vol L hL = (approximation (a := a) hm.le hN).1 := by
      unfold L approximation
      have h₀ := term_memLp (a := a) hm.le hN 0
      have h₁ := term_memLp (a := a) hm.le hN 1
      have h₂ := term_memLp (a := a) hm.le hN 2
      rw [kernel_add (h₀.add h₁) h₂, kernel_add h₀ h₁, term_op, term_op, term_op]
      rfl
    change integralKernelOp vol K hK - _ = _
    rw [integralKernelOp_congr_ae vol _ (hR.add hL) hsum, kernel_add hR hL, hLO,
      add_sub_cancel_right]
  let z := (Ioo 0 m).indicator (shift a)
  let b := inversePower N 1
  have hzbd (u : ℝ) : ‖z u‖ ≤ radius a m := by
    by_cases hu : u ∈ Ioo 0 m
    · simpa [z, hu, radius] using shift_norm_le (a := a) hu
    · simp [z, hu, radius]
  have hzm : Measurable z := by
    unfold z shift
    apply Measurable.indicator _ measurableSet_Ioo
    fun_prop
  have hbm : Measurable b := by
    unfold b inversePower
    apply Measurable.indicator _ measurableSet_Ioi
    fun_prop
  have hz : MemLp z ∞ vol :=
    memLp_top_of_bound hzm.aestronglyMeasurable _ (.of_forall hzbd)
  have hb : MemLp b ∞ vol :=
    memLp_top_of_bound hbm.aestronglyMeasurable _ (.of_forall (supported_inverse_bound hN))
  let A := mulOp vol z hz
  let B := mulOp vol b hb
  have hA : ‖A‖ ≤ radius a m := multiplier_norm (Real.sqrt_nonneg _) hz hzbd
  have hB : ‖B‖ ≤ N⁻¹ := multiplier_norm (by positivity) hb (supported_inverse_bound hN)
  let WR := fun xy : ℝ × ℝ => z xy.1 * R xy * b xy.2
  obtain ⟨hWR, hARB⟩ : ∃ h : MemLp WR 2 volPair,
      A * integralKernelOp vol R hR * B = integralKernelOp vol WR h :=
    ⟨_, integralKernelOp_mulOp_both vol R hR z b hz hb⟩
  have hresolve : R + WR =ᵐ[volPair] termKernel a m N 3 := by
    refine .of_forall fun ⟨u, v⟩ => ?_
    by_cases hu : u ∈ Ioo 0 m <;> by_cases hv : v ∈ Ioi N
    · have huv : (u, v) ∈ Ioo 0 m ×ˢ Ioi N := ⟨hu, hv⟩
      have hv₀ : (v : ℂ) ≠ 0 := by exact_mod_cast (hN.trans hv).ne'
      have hdenom : denom a u v = -Complex.I * ((v : ℂ) + shift a u) := by
        unfold denom shift
        linear_combination (a : ℂ) * Complex.I_sq
      have hd : (v : ℂ) + shift a u ≠ 0 := by
        intro hh
        have h := denom_re a u v
        rw [hdenom, hh, mul_zero, Complex.zero_re] at h
        exact ha.ne' h.symm
      have hk : (denom a u v)⁻¹ = Complex.I / ((v : ℂ) + shift a u) := by
        rw [hdenom, mul_inv, div_eq_mul_inv]
        congr 1
        apply inv_eq_of_mul_eq_one_left
        linear_combination -Complex.I_sq
      simp only [Pi.add_apply, Pi.sub_apply, R, WR, K, L, z, b, tailKernel, termKernel,
        outputRow, inversePower, indicator_of_mem huv, indicator_of_mem hu, indicator_of_mem hv,
        hk, pow_one]
      simpa using scalar_residual (v : ℂ) (shift a u) hv₀ hd
    all_goals
      have huv : (u, v) ∉ Ioo 0 m ×ˢ Ioi N := by rw [mem_prod]; tauto
      simp [R, WR, K, L, z, b, tailKernel, termKernel, outputRow, inversePower, huv, hu, hv]
  let E := TraceClass.ofOperator (A * D.1 * B)
    (isTraceClass_mul_mul (TraceClass.isTraceClass_coe D))
  have hDE : D + E = term (a := a) hm.le hN 3 := by
    apply Subtype.ext
    change D.1 + A * D.1 * B = _
    rw [hD, hARB, ← kernel_add hR hWR,
      integralKernelOp_congr_ae vol _ (term_memLp hm.le hN 3) hresolve, term_op]
  have hE : ‖E‖ ≤ (radius a m / N) * ‖D‖ := by
    rw [TraceClass.norm_eq_traceNorm E]
    calc
      _ ≤ ‖A‖ * ‖D‖ * ‖B‖ := by
        rw [TraceClass.norm_eq_traceNorm D]
        exact traceNorm_mul_mul_le (TraceClass.isTraceClass_coe D) _
      _ ≤ radius a m * ‖D‖ * N⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) hB (norm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have htriangle : ‖D‖ ≤ ‖term (a := a) hm.le hN 3‖ + ‖E‖ := by
    rw [eq_sub_of_add_eq hDE]
    exact norm_sub_le _ _
  change ‖D‖ ≤ _
  apply (le_div_iff₀ (sub_pos.mpr hδ)).2
  linarith only [htriangle, hE, term_norm (a := a) hm.le hN 3]


open InnerProductSpace ContinuousLinearMap
open scoped ComplexOrder MatrixOrder Matrix
open D5.S3.Quantum.Analysis.TraceClass (isometricSandwich isometricSandwich_traceNorm)
open D5.S3.Quantum.Analysis.TraceClass.Dilation (traceNorm_star_eq)

local notation "E" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Φ" => Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)

private def outputVector {a m N : ℝ} (hm : 0 ≤ m) (j : Fin 3) : Line :=
  (Complex.ofReal ((Real.sqrt m * N ^ (j : ℕ))⁻¹) * (-1) ^ (j : ℕ)) •
    (outputRow_memLp (a := a) hm (j : ℕ)).toLp _

private def inputVector {N : ℝ} (hN : 0 < N) (j : Fin 3) : Line :=
  (Complex.ofReal (Real.sqrt N * N ^ (j : ℕ)) * (-1) ^ (j : ℕ)) •
    (inversePower_memLp hN (Nat.succ_pos (j : ℕ))).toLp _

private theorem normalized_term {a m N : ℝ} (hm : 0 < m) (hN : 0 < N) (j : Fin 3) :
    term (a := a) hm.le hN (j : ℕ) = (Complex.ofReal (Real.sqrt (m / N))) •
      rankOneTrace (outputVector (a := a) (N := N) hm.le j) (inputVector hN j) := by
  have h₀ : (Real.sqrt N : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hN).ne'
  have h₁ : (Real.sqrt m : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hm).ne'
  have h₂ : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  apply Subtype.ext
  ext1 x
  change _ = (Complex.ofReal (Real.sqrt (m / N))) •
    rankOne ℂ (outputVector (a := a) (N := N) hm.le j) (inputVector hN j) x
  unfold term outputVector inputVector
  rw [inversePower_toLp_star (inversePower_memLp hN (Nat.succ_pos (j : ℕ)))]
  change rankOne ℂ _ _ x = _
  simp only [rankOne_apply, inner_smul_left, smul_smul, Real.sqrt_div hm.le,
    ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.conj_ofReal]
  let c : ℂ := ⟪(inversePower_memLp hN (Nat.succ_pos (j : ℕ))).toLp _, x⟫_ℂ
  have hc : (Real.sqrt m / Real.sqrt N) *
      ((Real.sqrt N * N ^ (j : ℕ) * (-1) ^ (j : ℕ)) *
        ((Real.sqrt m * N ^ (j : ℕ))⁻¹ * (-1) ^ (j : ℕ))) = 1 := by
    have hs : ((-1 : ℝ) ^ (j : ℕ)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    field_simp
    nlinarith only [hs]
  have hc' := congrArg Complex.ofReal hc
  push_cast at hc'
  congr 1
  change c = _
  push_cast
  linear_combination -c * hc'

private theorem normalized_approximation {a m N : ℝ} (hm : 0 < m) (hN : 0 < N) :
    approximation (a := a) hm.le hN =
      (Complex.ofReal (Real.sqrt (m / N))) •
        ∑ j : Fin 3, rankOneTrace (outputVector (a := a) (N := N) hm.le j) (inputVector hN j) := by
  unfold approximation
  rw [Fin.sum_univ_three, smul_add, smul_add]
  rw [← normalized_term hm hN 2, ← normalized_term hm hN 1, ← normalized_term hm hN 0]
  rfl

private theorem inverse_moment {N : ℝ} (hN : 0 < N) (n : ℕ) :
    (∫ v : ℝ in Ioi N, (v ^ (n + 2))⁻¹) = 1 / ((n + 1 : ℕ) * N ^ (n + 1)) := by
  rw [real_inversePower_integral hN (by omega)]
  rw [show (↑(n + 2 : ℕ) : ℝ) - 1 = ↑(n + 1 : ℕ) by push_cast; ring,
    show (1 : ℝ) - ↑(n + 2 : ℕ) = -↑(n + 1 : ℕ) by push_cast; ring,
    Real.rpow_natCast, neg_div_neg_eq]
  simp only [div_eq_mul_inv, mul_one, mul_inv, mul_comm]

private theorem inputVector_inner {N : ℝ} (hN : 0 < N) (i j : Fin 3) :
    ⟪inputVector hN i, inputVector hN j⟫_ℂ =
      Complex.ofReal ((-1) ^ ((i : ℕ) + (j : ℕ)) / ((i : ℝ) + (j : ℝ) + 1)) := by
  rw [inputVector, inputVector, inner_smul_left, inner_smul_right,
    inversePower_inner hN (Nat.succ_pos _) (Nat.succ_pos _)]
  simp only [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.conj_ofReal]
  congr 1
  rw [show (i.val + 1) + (j.val + 1) = (i.val + j.val) + 2 by omega, inverse_moment hN]
  push_cast
  rw [pow_add, pow_add]
  have h₀ := Real.sq_sqrt hN.le
  have h₁ : N ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hN.ne'
  have h₂ : N ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hN.ne'
  field_simp
  rw [h₀, pow_add]
  ring

private theorem outputVector_ae {a m N : ℝ} (hm : 0 < m) (hN : 0 < N) (j : Fin 3) :
    ⇑(outputVector (a := a) (N := N) hm.le j) =ᵐ[vol]
      (Ioo 0 m).indicator fun u =>
        (Complex.I / (Real.sqrt m : ℂ)) * ((u : ℂ) / ↑N + Complex.I * (↑a / ↑N)) ^ (j : ℕ) := by
  have h₀ : (Real.sqrt m : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hm).ne'
  have h₁ : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold outputVector
  filter_upwards [Lp.coeFn_smul (Complex.ofReal ((Real.sqrt m * N ^ (j : ℕ))⁻¹) *
    (-1) ^ (j : ℕ)) ((outputRow_memLp (a := a) hm.le (j : ℕ)).toLp _),
    (outputRow_memLp (a := a) hm.le (j : ℕ)).coeFn_toLp] with u hu hrow
  rw [hu]
  simp only [Pi.smul_apply, hrow, smul_eq_mul]
  by_cases hus : u ∈ Ioo 0 m
  · simp only [outputRow, indicator_of_mem hus, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_pow, mul_inv, div_eq_mul_inv]
    rw [show -shift a u = (-1) * shift a u by ring, mul_pow]
    unfold shift
    have he : ((u : ℂ) * (↑N)⁻¹ + Complex.I * (↑a * (↑N)⁻¹)) ^ (j : ℕ) =
        ((u : ℂ) + Complex.I * ↑a) ^ (j : ℕ) * ((↑N : ℂ) ^ (j : ℕ))⁻¹ := by
      rw [← inv_pow, ← mul_pow]
      congr 1
      ring
    rw [he]
    have hs : ((-1 : ℂ) ^ (j : ℕ)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    linear_combination ((Real.sqrt m : ℂ)⁻¹ * Complex.I *
      ((u : ℂ) + Complex.I * ↑a) ^ (j : ℕ) * ((↑N : ℂ) ^ (j : ℕ))⁻¹) * hs
  · simp [outputRow, hus]

private def coordinate (r b t : ℝ) : ℂ := (↑r : ℂ) * ↑t + Complex.I * ↑b

private theorem outputVector_inner_integral {a m N : ℝ} (hm : 0 < m) (hN : 0 < N)
    (i j : Fin 3) :
    ⟪outputVector (a := a) (N := N) hm.le i, outputVector (a := a) (N := N) hm.le j⟫_ℂ =
      ∫ t in (0 : ℝ)..1, star (coordinate (m / N) (a / N) t ^ (i : ℕ)) *
        coordinate (m / N) (a / N) t ^ (j : ℕ) := by
  let f (t : ℝ) := star (coordinate (m / N) (a / N) t ^ (i : ℕ)) *
    coordinate (m / N) (a / N) t ^ (j : ℕ)
  have h₀ : (Real.sqrt m : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hm).ne'
  have h₁ : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h₂ : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ u : ℝ in Ioo 0 m, (m : ℂ)⁻¹ * f (u / m) := by
      rw [← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      filter_upwards [outputVector_ae (a := a) hm hN i, outputVector_ae (a := a) hm hN j]
        with u hi hj
      rw [hi, hj, RCLike.inner_apply]
      by_cases hu : u ∈ Ioo 0 m
      · have hz : coordinate (m / N) (a / N) (u / m) =
            (u : ℂ) / ↑N + Complex.I * (↑a / ↑N) := by
          unfold coordinate
          push_cast
          field_simp
        have hc : star (Complex.I / (Real.sqrt m : ℂ)) *
            (Complex.I / (Real.sqrt m : ℂ)) = (m : ℂ)⁻¹ := by
          have hs : (Real.sqrt m : ℂ) ^ 2 = (m : ℂ) := by exact_mod_cast Real.sq_sqrt hm.le
          simp only [Complex.star_def, map_div₀, Complex.conj_I, Complex.conj_ofReal]
          field_simp
          linear_combination -Complex.I_sq * (m : ℂ) - hs
        simp only [indicator_of_mem hu, f, hz, Complex.star_def, map_mul] at *
        linear_combination ((starRingEnd ℂ) (((u : ℂ) / ↑N + Complex.I * (↑a / ↑N)) ^
          (i : ℕ)) * ((u : ℂ) / ↑N + Complex.I * (↑a / ↑N)) ^ (j : ℕ)) * hc
      · simp [hu]
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm.le,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div f hm.ne']
      rw [zero_div, div_self hm.ne', RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul,
        ← mul_assoc]
      change (m : ℂ)⁻¹ * (m : ℂ) * (∫ t in (0 : ℝ)..1, f t) = _
      rw [inv_mul_cancel₀ h₁, one_mul]

private def coefficients (r b : ℝ) (i : Fin 3) : Fin 3 → ℂ :=
  ![![1, 0, 0], ![Complex.I * ↑b, ↑r, 0],
    ![-(↑b : ℂ) ^ 2, 2 * Complex.I * ↑(r * b), (↑r : ℂ) ^ 2]] i

private theorem coordinate_pow (r b t : ℝ) (i : Fin 3) :
    coordinate r b t ^ (i : ℕ) = ∑ k : Fin 3, coefficients r b i k * (t : ℂ) ^ (k : ℕ) := by
  fin_cases i <;> simp [coordinate, coefficients, Fin.sum_univ_three, pow_two]
  case «1» => ring
  case «2» =>
    have hI : Complex.I * Complex.I = -1 := by simpa only [pow_two] using Complex.I_sq
    calc
      _ = (Complex.I * Complex.I) * (b : ℂ) ^ 2 +
            2 * Complex.I * (↑r * ↑b) * ↑t + ↑r * ↑r * (↑t * ↑t) := by ring
      _ = _ := by rw [hI]; ring

private theorem unit_power_integral (k : ℕ) :
    (∫ t in (0 : ℝ)..1, (t : ℂ) ^ k) = Complex.ofReal (1 / (k + 1 : ℕ)) := by
  simp_rw [← Complex.ofReal_pow]
  rw [@intervalIntegral.integral_ofReal 0 1 vol (fun t : ℝ => t ^ k), integral_pow]
  simp [zero_pow (by omega : k + 1 ≠ 0)]

private theorem outputVector_moment {a m N : ℝ} (hm : 0 < m) (hN : 0 < N) (i j : Fin 3) :
    let r := m / N
    let b := a / N
    ⟪outputVector (a := a) (N := N) hm.le i, outputVector (a := a) (N := N) hm.le j⟫_ℂ =
      ∑ k : Fin 3, ∑ l : Fin 3,
        (star (coefficients r b i k) * coefficients r b j l) *
          Complex.ofReal (1 / ((k : ℕ) + (l : ℕ) + 1 : ℕ)) := by
  dsimp only
  rw [outputVector_inner_integral hm hN]
  simp_rw [coordinate_pow, Complex.star_def, _root_.map_sum, map_mul, map_pow, Complex.conj_ofReal,
    Finset.sum_mul, Finset.mul_sum]
  have he (t : ℝ) (k l : Fin 3) :
      (starRingEnd ℂ (coefficients (m / N) (a / N) i k) * (t : ℂ) ^ (k : ℕ)) *
        (coefficients (m / N) (a / N) j l * (t : ℂ) ^ (l : ℕ)) =
      (starRingEnd ℂ (coefficients (m / N) (a / N) i k) * coefficients (m / N) (a / N) j l) *
        (t : ℂ) ^ ((k : ℕ) + (l : ℕ)) := by rw [pow_add]; ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, unit_power_integral]
    · intro l _
      exact (by fun_prop : Continuous (fun t : ℝ =>
        (starRingEnd ℂ (coefficients (m / N) (a / N) i k) * coefficients (m / N) (a / N) j l) *
          (t : ℂ) ^ ((k : ℕ) + (l : ℕ)))).intervalIntegrable _ _
  · intro k _
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun l _ => by fun_prop


private def inputMoments : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, -1/2, 1/3; -1/2, 1/3, -1/4; 1/3, -1/4, 1/5]

private def outputMoments (r b : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let z₁ : ℂ := ⟨r / 2, b⟩
  let z₂ : ℂ := ⟨r ^ 2 / 3 - b ^ 2, r * b⟩
  let z₃ : ℂ := ⟨r ^ 3 / 4 + r * b ^ 2 / 2, r ^ 2 * b / 3 + b ^ 3⟩
  !![1, z₁, z₂;
    star z₁, (⟨r ^ 2 / 3 + b ^ 2, 0⟩ : ℂ), z₃;
    star z₂, star z₃, (⟨r ^ 4 / 5 + 2 * r ^ 2 * b ^ 2 / 3 + b ^ 4, 0⟩ : ℂ)]

private def product (r b : ℝ) := inputMoments * outputMoments r b

private theorem trace_product (r b : ℝ) :
    (product r b).trace.re = 1 - r / 2 + (r ^ 2 - b ^ 2) / 3 -
      r ^ 3 / 8 - r * b ^ 2 / 4 + r ^ 4 / 25 + 2 * r ^ 2 * b ^ 2 / 15 + b ^ 4 / 5 := by
  simp only [product, inputMoments, outputMoments, Matrix.trace, Fin.sum_univ_three]
  simp [
    Complex.add_re, Complex.mul_re, Complex.neg_re]
  norm_num [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

set_option maxHeartbeats 2000000 in
-- The trace of the squared Gram product expands all of its finite matrix entries.
private theorem secondInvariant_product (r b : ℝ) :
    ((product r b).trace.re ^ 2 - ((product r b) ^ 2).trace.re) / 2 =
      r ^ 2 / 144 * (1 - 2 * r + 179 / 150 * r ^ 2 + 59 / 15 * b ^ 2 -
        2 / 25 * r ^ 3 - 2 / 5 * r * b ^ 2 + r ^ 4 / 400 + 11 / 300 * r ^ 2 * b ^ 2 +
        b ^ 4 / 20) := by
  rw [trace_product, show product r b ^ 2 = product r b * product r b from pow_two _]
  simp only [product, inputMoments, outputMoments, Matrix.trace, Fin.sum_univ_three]
  simp [
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re]
  norm_num [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private theorem det_product (r b : ℝ) :
    (product r b).det = (⟨(r ^ 3 / 2160) ^ 2, 0⟩ : ℂ) := by
  rw [product, Matrix.det_mul, Matrix.det_fin_three, Matrix.det_fin_three]
  apply Complex.ext <;>
    simp [inputMoments, outputMoments, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;>
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring


section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def basis : OrthonormalBasis (Fin 3) ℂ E := EuclideanSpace.basisFun (Fin 3) ℂ

private def synthesis (u : Fin 3 → H) : E →L[ℂ] H :=
  (basis.toBasis.constr ℂ u).toContinuousLinearMap

omit [CompleteSpace H] in
private theorem synthesis_basis (u : Fin 3 → H) (i : Fin 3) :
    synthesis u (basis i) = u i := basis.toBasis.constr_basis ℂ u i

private theorem synthesis_gram (u : Fin 3 → H) :
    (synthesis u).adjoint ∘L synthesis u = Φ (Matrix.gram ℂ u) := by
  apply ContinuousLinearMap.coe_injective
  change ((synthesis u).adjoint ∘L synthesis u).toLinearMap =
    Matrix.toEuclideanLin (Matrix.gram ℂ u)
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  apply (LinearMap.toMatrix basis.toBasis basis.toBasis).injective
  change _ = LinearMap.toMatrix basis.toBasis basis.toBasis
    (Matrix.toLin basis.toBasis basis.toBasis (Matrix.gram ℂ u))
  rw [LinearMap.toMatrix_toLin]
  ext i j
  rw [LinearMap.toMatrix_apply]
  change basis.repr (((synthesis u).adjoint ∘L synthesis u) (basis j)) i = _
  rw [OrthonormalBasis.repr_apply_apply, comp_apply, adjoint_inner_right,
    synthesis_basis, synthesis_basis]
  rfl

private theorem synthesis_rankOne (u v : Fin 3 → H) :
    (∑ j : Fin 3, rankOneTrace (u j) (v j)).1 =
      synthesis u ∘L (synthesis v).adjoint := by
  ext1 x
  rw [Fin.sum_univ_three]
  change rankOne ℂ (u 0) (v 0) x + rankOne ℂ (u 1) (v 1) x + rankOne ℂ (u 2) (v 2) x =
    synthesis u ((synthesis v).adjoint x)
  conv_rhs => rw [← basis.sum_repr' ((synthesis v).adjoint x)]
  simp only [Fin.sum_univ_three, map_add, map_smul, synthesis_basis, adjoint_inner_right,
    rankOne_apply]

private theorem traceNorm_gram_sqrt (J : E →ₗᵢ[ℂ] H)
    (F : H →L[ℂ] H) (hF : IsTraceClass F) (G : Mat)
    (hG : G.PosSemidef) (hGram : F * star F = isometricSandwich J (Φ G)) :
    traceNorm F hF = (CFC.sqrt G).trace.re := by
  let J₀ := J.toContinuousLinearMap
  let S := Φ (CFC.sqrt G)
  let P := isometricSandwich J S
  have hS : 0 ≤ S := map_nonneg Φ (CFC.sqrt_nonneg G)
  have hP : 0 ≤ P := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    simpa only [P, isometricSandwich, J₀, comp_assoc] using
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hS).conj_adjoint J₀
  have hleft : J₀.adjoint ∘L J₀ = 1 :=
    (norm_map_iff_adjoint_comp_self _).mp J.norm_map
  have hSsq : S * S = Φ G := by
    change Φ (CFC.sqrt G) * Φ (CFC.sqrt G) = Φ G
    rw [← map_mul, CFC.sqrt_mul_sqrt_self G hG.nonneg]
  have hPsq : P * P = F * star F := by
    rw [hGram, ← hSsq]
    have hcancel (x : E) : J₀.adjoint (J₀ x) = x := DFunLike.congr_fun hleft x
    ext1 x
    change J₀ (S (J₀.adjoint (J₀ (S (J₀.adjoint x))))) = J₀ (S (S (J₀.adjoint x)))
    rw [hcancel]
  have habs : CFC.abs (star F) = P := by
    change CFC.sqrt (star (star F) * star F) = P
    rw [star_star]
    exact CFC.sqrt_unique hPsq hP
  obtain ⟨hPtc, htransport⟩ :=
    isometricSandwich_traceNorm J S (isTraceClass_of_finiteDimensional S)
  have hsame : traceNorm (star F) (isTraceClass_star hF) = traceNorm P hPtc := by
    obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
    rw [traceNorm_eq_of_hilbertBasis (isTraceClass_star hF) b,
      traceNorm_eq_of_hilbertBasis hPtc b, habs,
      CFC.abs_of_nonneg P hP]
  have hfinite :
      traceNorm S (isTraceClass_of_finiteDimensional S) = (CFC.sqrt G).trace.re := by
    obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ E
    let : Finite w := b.orthonormal.linearIndependent.finite
    let : Fintype w := Fintype.ofFinite w
    rw [traceNorm_eq_of_hilbertBasis _ b, CFC.abs_of_nonneg S hS, tsum_fintype,
      ← Complex.re_sum]
    have ht : LinearMap.trace ℂ E S.toLinearMap = (CFC.sqrt G).trace := by
      change LinearMap.trace ℂ _ (Matrix.toEuclideanLin (CFC.sqrt G)) = _
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
    rw [← ht, trace_eq_sum_inner_hilbertBasis_of_finiteDimensional _ b, tsum_fintype]
  rw [← traceNorm_star_eq hF, hsame, htransport, hfinite]

private theorem gram_sqrt_factorization (u : Fin 3 → H) (hdet : (Matrix.gram ℂ u).det ≠ 0) :
    ∃ J : E →ₗᵢ[ℂ] H, synthesis u = J.toContinuousLinearMap ∘L
      Φ (CFC.sqrt (Matrix.gram ℂ u)) := by
  let S := CFC.sqrt (Matrix.gram ℂ u)
  have hgram := Matrix.posSemidef_gram ℂ u
  have hs : S * S = Matrix.gram ℂ u := CFC.sqrt_mul_sqrt_self _ hgram.nonneg
  have hsdet : S.det ≠ 0 := by
    intro h
    apply hdet
    rw [← hs, Matrix.det_mul, h, mul_zero]
  let : Invertible S := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hsdet)
  let W : E →L[ℂ] H := synthesis u ∘L Φ (⅟ S)
  have hself : star S = S := (CFC.sqrt_nonneg (Matrix.gram ℂ u)).isSelfAdjoint.star_eq
  have hstar : star (⅟ S) = ⅟ S := by
    symm
    apply invOf_eq_right_inv
    simpa only [star_mul, star_one, hself] using congrArg star (invOf_mul_self S)
  have hW : W.adjoint ∘L W = 1 := by
    simp only [W, adjoint_comp, comp_assoc, ← star_eq_adjoint, ← map_star, hstar]
    rw [← comp_assoc ( (synthesis u).adjoint), synthesis_gram u, ← hs]
    simp only [← mul_def, ← map_mul, ← mul_assoc, invOf_mul_self, one_mul, mul_invOf_self,
      map_one]
  let J : E →ₗᵢ[ℂ] H := W.toLinearMap.isometryOfInner
    ((inner_map_map_iff_adjoint_comp_self W).mpr hW)
  refine ⟨J, ?_⟩
  change synthesis u = W ∘L Φ S
  simp [W, comp_assoc, ← mul_def, ← map_mul, one_def]

private theorem sqrt_trace_invariants (G : Mat) (hG : G.PosSemidef) (d : ℝ) (hd : 0 ≤ d)
    (hdet : G.det = (d ^ 2 : ℝ)) :
    let p := (CFC.sqrt G).trace.re
    let U := G.trace.re
    let V := (U ^ 2 - (G ^ 2).trace.re) / 2
    ∃ q : ℝ, 0 ≤ q ∧ p ^ 2 = U + 2 * q ∧ q ^ 2 = V + 2 * d * p := by
  let A := CFC.sqrt G
  let hA := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  let s := hA.isHermitian.eigenvalues
  let L : Fin 3 → ℂ := fun i => (s i : ℂ)
  have hs (i : Fin 3) : 0 ≤ s i := hA.eigenvalues_nonneg i
  have hAsq : A * A = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  have hspec (n : ℕ) : (A ^ n).trace.re = ∑ i, s i ^ n := by
    have he : A = Unitary.conjStarAlgAut ℂ _ hA.isHermitian.eigenvectorUnitary
        (Matrix.diagonal L) := hA.isHermitian.spectral_theorem
    rw [he, ← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul]
    have hpow (k : ℕ) : (Matrix.diagonal L) ^ k = Matrix.diagonal (fun i => L i ^ k) := by
      induction k with
      | zero => simp [Matrix.diagonal_one]
      | succ k ih => rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]; simp [pow_succ]
    rw [hpow, Matrix.trace_diagonal, Complex.re_sum]
    simp [L, ← Complex.ofReal_pow]
  have hdA : A.det.re = d := by
    change (CFC.sqrt G).det.re = d
    rw [hG.det_sqrt, RCLike.sqrt_of_nonneg hG.det_nonneg]
    rw [hdet]
    change Real.sqrt (d ^ 2) = d
    exact Real.sqrt_sq hd
  have hprod : s 0 * s 1 * s 2 = d := by
    rw [← hdA, hA.isHermitian.det_eq_prod_eigenvalues, Fin.prod_univ_three]
    change s 0 * s 1 * s 2 = ((s 0 : ℂ) * (s 1 : ℂ) * (s 2 : ℂ)).re
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  have htrace : A.trace.re = s 0 + s 1 + s 2 := by
    simpa [Fin.sum_univ_three] using hspec 1
  have hU : G.trace.re = s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 := by
    simpa [pow_two, hAsq, Fin.sum_univ_three] using hspec 2
  have hV : (G ^ 2).trace.re = s 0 ^ 4 + s 1 ^ 4 + s 2 ^ 4 := by
    simpa [show A ^ 4 = G ^ 2 by rw [show 4 = 2 * 2 by decide, pow_mul, pow_two A, hAsq],
      Fin.sum_univ_three] using hspec 4
  dsimp only
  refine ⟨s 0 * s 1 + s 0 * s 2 + s 1 * s 2,
    add_nonneg (add_nonneg (mul_nonneg (hs 0) (hs 1)) (mul_nonneg (hs 0) (hs 2)))
      (mul_nonneg (hs 1) (hs 2)), ?_, ?_⟩
  · change A.trace.re ^ 2 = _
    rw [htrace, hU]
    ring
  · change _ = _ + 2 * d * A.trace.re
    rw [htrace, hU, hV, ← hprod]
    ring

private theorem rankThree_invariants (u v : Fin 3 → H)
    (hdet : (Matrix.gram ℂ u).det ≠ 0) (d : ℝ) (hd : 0 ≤ d)
    (he : (Matrix.gram ℂ v * Matrix.gram ℂ u).det = (d ^ 2 : ℝ)) :
    let T : TraceClass H := ∑ j : Fin 3, rankOneTrace (u j) (v j)
    let B := Matrix.gram ℂ v * Matrix.gram ℂ u
    let U := B.trace.re
    let V := (U ^ 2 - (B ^ 2).trace.re) / 2
    ∃ q : ℝ, 0 ≤ q ∧ ‖T‖ ^ 2 = U + 2 * q ∧ q ^ 2 = V + 2 * d * ‖T‖ := by
  let S := CFC.sqrt (Matrix.gram ℂ u)
  let C := Matrix.gram ℂ v
  let G := S * C * S
  have hS : S * S = Matrix.gram ℂ u :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_gram ℂ u).nonneg
  have hstar : S.conjTranspose = S :=
    (CFC.sqrt_nonneg (Matrix.gram ℂ u)).isSelfAdjoint.star_eq
  have hG : G.PosSemidef := by
    simpa only [G, hstar, Matrix.mul_assoc] using
      (Matrix.posSemidef_gram ℂ v).conjTranspose_mul_mul_same S
  obtain ⟨J, hJ⟩ := gram_sqrt_factorization u hdet
  let T : TraceClass H := ∑ j : Fin 3, rankOneTrace (u j) (v j)
  have hSad : (Φ S).adjoint = Φ S := by
    rw [← star_eq_adjoint, ← map_star]
    exact congrArg Φ hstar
  have hGram : T.1 * star T.1 = isometricSandwich J (Φ G) := by
    have hT : T.1 = synthesis u ∘L (synthesis v).adjoint := synthesis_rankOne u v
    rw [hT, hJ, star_eq_adjoint, adjoint_comp, adjoint_adjoint, adjoint_comp, hSad]
    change _ = isometricSandwich J (Φ (S * C * S))
    simp only [mul_def, isometricSandwich, map_mul, comp_assoc]
    rw [← comp_assoc (synthesis v).adjoint, synthesis_gram v]
  have hNorm : ‖T‖ = (CFC.sqrt G).trace.re :=
    (TraceClass.norm_eq_traceNorm T).trans (traceNorm_gram_sqrt J T.1 _ G hG hGram)
  have ht : G.trace = (C * Matrix.gram ℂ u).trace := by
    change (S * C * S).trace = _
    rw [Matrix.trace_mul_cycle, hS, Matrix.trace_mul_comm]
  have ht₂ : (G ^ 2).trace = ((C * Matrix.gram ℂ u) ^ 2).trace := by
    change ((S * C * S) ^ 2).trace = _
    rw [pow_two, pow_two,
      show S * C * S * (S * C * S) = S * (C * (S * S) * C) * S by simp [Matrix.mul_assoc],
      Matrix.trace_mul_cycle, Matrix.trace_mul_comm (S * S), hS]
    simp [Matrix.mul_assoc]
  have hgd : G.det = (d ^ 2 : ℝ) := by
    change (S * C * S).det = _
    rw [← he, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, ← hS, Matrix.det_mul]
    ring
  change ∃ q : ℝ, 0 ≤ q ∧ ‖T‖ ^ 2 = _ ∧ q ^ 2 = _ + 2 * d * ‖T‖
  rw [hNorm]
  simpa only [ht, ht₂] using sqrt_trace_invariants G hG d hd hgd

end

set_option maxHeartbeats 1600000 in
-- The scalar bounds compare all polynomial terms through degree four.
private theorem second_order_scalar {r b δ p q U V : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) (hδ : δ ≤ 1 / 8) (hδ₀ : 0 ≤ δ)
    (hδSq : r ^ 2 + b ^ 2 = δ ^ 2)
    (hp : |p - 1| ≤ δ + δ ^ 2) (hq : 0 ≤ q)
    (hpSq : p ^ 2 = U + 2 * q)
    (hqSq : q ^ 2 = V + 2 * (r ^ 3 / 2160) * p)
    (hU : U = 1 - r / 2 + (r ^ 2 - b ^ 2) / 3 -
      r ^ 3 / 8 - r * b ^ 2 / 4 + r ^ 4 / 25 + 2 * r ^ 2 * b ^ 2 / 15 + b ^ 4 / 5)
    (hV : V = r ^ 2 / 144 * (1 - 2 * r + 179 / 150 * r ^ 2 + 59 / 15 * b ^ 2 -
      2 / 25 * r ^ 3 - 2 / 5 * r * b ^ 2 + r ^ 4 / 400 + 11 / 300 * r ^ 2 * b ^ 2 +
      b ^ 4 / 20)) :
    |p - (1 - r / 6 + 3 * r ^ 2 / 40 - b ^ 2 / 6)| ≤ 3 * δ ^ 3 := by
  have hrδ : r ≤ δ := le_of_sq_le_sq (by nlinarith [sq_nonneg b]) hδ₀
  have hbδ : b ≤ δ := le_of_sq_le_sq (by nlinarith [sq_nonneg r]) hδ₀
  have hp' := abs_le.mp hp
  have hδ2 : δ ^ 2 ≤ δ / 8 := by nlinarith [mul_nonneg hδ₀ (sub_nonneg.mpr hδ)]
  have hδ3 : δ ^ 3 ≤ δ ^ 2 / 8 := by nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hδ)]
  have hδ4 : δ ^ 4 ≤ δ ^ 3 / 8 := by
    nlinarith [mul_nonneg (pow_nonneg hδ₀ 3) (sub_nonneg.mpr hδ)]
  have hr3 : r ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ hr.le hrδ _
  have hr4 : r ^ 4 ≤ δ ^ 4 := pow_le_pow_left₀ hr.le hrδ _
  have hb4 : b ^ 4 ≤ δ ^ 4 := pow_le_pow_left₀ hb hbδ _
  have hrb2 : r * b ^ 2 ≤ δ ^ 3 := by
    calc
      _ ≤ δ * b ^ 2 := mul_le_mul_of_nonneg_right hrδ (sq_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg hδ₀ (sub_nonneg.mpr (pow_le_pow_left₀ hb hbδ 2))]
  have hr2b2 : r ^ 2 * b ^ 2 ≤ δ ^ 4 := by
    calc
      _ ≤ δ ^ 2 * δ ^ 2 := mul_le_mul (pow_le_pow_left₀ hr.le hrδ 2)
        (pow_le_pow_left₀ hb hbδ 2) (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hUerr : |U - (1 - r / 2 + (r ^ 2 - b ^ 2) / 3)| ≤ δ ^ 3 / 2 := by
    rw [hU, abs_le]
    constructor <;> nlinarith [pow_nonneg hr.le 4, pow_nonneg hb 4,
      mul_nonneg (sq_nonneg r) (sq_nonneg b), pow_nonneg hr.le 3, mul_nonneg hr.le (sq_nonneg b)]
  let w := 12 * q / r
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hwq : w * r = 12 * q := by dsimp [w]; field_simp
  have hwSq : w ^ 2 = 1 - 2 * r + 179 / 150 * r ^ 2 + 59 / 15 * b ^ 2 -
      2 / 25 * r ^ 3 - 2 / 5 * r * b ^ 2 + r ^ 4 / 400 + 11 / 300 * r ^ 2 * b ^ 2 +
      b ^ 4 / 20 + 2 / 15 * r * p := by
    rw [hV] at hqSq
    dsimp only [w]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hr.ne'), mul_pow, hqSq]
    ring
  have hrp₁ : -(9 / 8 * δ ^ 2) ≤ r * (p - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hp'.1 hr.le,
      mul_le_mul_of_nonneg_left hδ2 hr.le,
      mul_le_mul_of_nonneg_right hrδ hδ₀]
  have hrp₂ : r * (p - 1) ≤ 9 / 8 * δ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hp'.2 hr.le,
      mul_le_mul_of_nonneg_left hδ2 hr.le,
      mul_le_mul_of_nonneg_right hrδ hδ₀]
  have hwerr : |w ^ 2 - (1 - 28 / 15 * r)| ≤ 5 * δ ^ 2 := by
    rw [hwSq, abs_le]
    have hh : δ ^ 4 ≤ δ ^ 2 / 64 := by linarith
    constructor <;> nlinarith [pow_nonneg hr.le 4, pow_nonneg hb 4,
      sq_nonneg r, sq_nonneg b, mul_nonneg (sq_nonneg r) (sq_nonneg b),
      pow_nonneg hr.le 3, mul_nonneg hr.le (sq_nonneg b)]
  have hw1 : |w - 1| ≤ 5 / 2 * δ := by
    calc
      _ ≤ |w ^ 2 - 1| := by
        rw [show w ^ 2 - 1 = (w - 1) * (w + 1) by ring, abs_mul,
          abs_of_nonneg (by linarith : 0 ≤ w + 1)]
        exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      _ ≤ 5 / 2 * δ := by
        rw [abs_le] at hwerr ⊢
        exact ⟨by linarith [hwerr.1], by linarith [hwerr.2]⟩
  have hw1sq : (w - 1) ^ 2 ≤ (5 / 2 * δ) ^ 2 := sq_le_sq'
    (abs_le.mp hw1).1 (abs_le.mp hw1).2
  have hwfinal : |w - (1 - 14 / 15 * r)| ≤ 45 / 8 * δ ^ 2 := by
    rw [abs_le] at hwerr ⊢
    constructor <;> nlinarith [hwerr.1, hwerr.2, sq_nonneg (w - 1)]
  have hqfinal : |q - (r / 12 - 7 * r ^ 2 / 90)| ≤ 15 / 32 * δ ^ 3 := by
    rw [show q - (r / 12 - 7 * r ^ 2 / 90) = r / 12 * (w - (1 - 14 / 15 * r)) by
      linear_combination -hwq / 12,
      abs_mul, abs_of_pos (by positivity : 0 < r / 12)]
    calc
      _ ≤ r / 12 * (45 / 8 * δ ^ 2) := mul_le_mul_of_nonneg_left hwfinal (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hrδ (sq_nonneg δ)]
  let c := 3 * r ^ 2 / 40 - b ^ 2 / 6
  let L := 1 - r / 6 + c
  let P := 1 - r / 3 + 8 * r ^ 2 / 45 - b ^ 2 / 3
  have hpc : |p ^ 2 - P| ≤ 23 / 16 * δ ^ 3 := by
    rw [hpSq, abs_le]
    rw [abs_le] at hUerr hqfinal
    dsimp only [P]
    constructor <;> linarith [hUerr.1, hUerr.2, hqfinal.1, hqfinal.2]
  have hc : |c| ≤ δ ^ 2 / 6 := by
    dsimp [c]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg r, sq_nonneg b]
  have hc₂ : c ^ 2 ≤ δ ^ 4 / 36 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hc 2
    nlinarith [sq_abs c]
  have hLc : |L ^ 2 - P| ≤ δ ^ 3 / 16 := by
    have h : L ^ 2 - P = -(r / 3) * c + c ^ 2 := by dsimp [L, P, c]; ring
    rw [h]
    calc
      _ ≤ |-(r / 3) * c| + |c ^ 2| := abs_add_le _ _
      _ ≤ δ ^ 3 / 16 := by
        rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < r / 3), abs_of_nonneg (sq_nonneg c)]
        nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ r / 3),
          mul_le_mul_of_nonneg_right hrδ (sq_nonneg δ)]
  have hpos : 1 ≤ p + L := by
    dsimp only [L]
    have hc' := (abs_le.mp hc).1
    linarith
  rw [show 1 - r / 6 + 3 * r ^ 2 / 40 - b ^ 2 / 6 = L by dsimp [L, c]; ring]
  calc
    _ ≤ |p ^ 2 - L ^ 2| := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ p + L)]
      exact le_mul_of_one_le_left (abs_nonneg _) hpos
    _ ≤ |p ^ 2 - P| + |L ^ 2 - P| := by
      rw [show p ^ 2 - L ^ 2 = (p ^ 2 - P) - (L ^ 2 - P) by ring]
      exact abs_sub _ _
    _ ≤ _ := by linarith [pow_nonneg hδ₀ 3]


private theorem input_gram {N : ℝ} (hN : 0 < N) :
    Matrix.gram ℂ (inputVector hN) = inputMoments := by
  ext i j
  rw [Matrix.gram_apply, inputVector_inner]
  fin_cases i <;> fin_cases j <;> norm_num [inputMoments]

private theorem output_gram {a m N : ℝ} (hm : 0 < m) (hN : 0 < N) :
    Matrix.gram ℂ (outputVector (a := a) (N := N) hm.le) = outputMoments (m / N) (a / N) := by
  ext i j
  rw [Matrix.gram_apply, outputVector_moment hm hN]
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [coefficients, outputMoments, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, pow_two] <;> ring

private theorem approximation_near_one {a m N : ℝ} (hm : 0 < m) (hN : 0 < N) :
    |‖approximation (a := a) hm.le hN‖ / Real.sqrt (m / N) - 1| ≤
      radius a m / N + (radius a m / N) ^ 2 := by
  let c := Real.sqrt (m / N)
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos hm hN)
  let u := outputVector (a := a) (N := N) hm.le
  let v := inputVector hN
  have hu : ‖u 0‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    have h := congrArg (fun M : Mat => (M 0 0).re) (output_gram (a := a) hm hN)
    simpa [Matrix.gram_apply, u, outputMoments, inner_self_eq_norm_sq_to_K,
      ← Complex.ofReal_pow] using h
  have hv : ‖v 0‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    have h := congrArg (fun M : Mat => (M 0 0).re) (input_gram hN)
    simpa [Matrix.gram_apply, v, inputMoments, inner_self_eq_norm_sq_to_K,
      ← Complex.ofReal_pow] using h
  have h0 : ‖term (a := a) hm.le hN 0‖ = c := by
    change ‖term (a := a) hm.le hN ((0 : Fin 3) : ℕ)‖ = c
    rw [normalized_term (a := a) hm hN 0, norm_smul, rankOneTrace_norm]
    change ‖(c : ℂ)‖ * (‖u 0‖ * ‖v 0‖) = c
    simp [hu, hv, Complex.norm_real, abs_of_pos hc]
  rw [show Real.sqrt (m / N) = c from rfl, ← div_self hc.ne', ← sub_div, abs_div, abs_of_pos hc]
  apply (div_le_iff₀ hc).2
  rw [← h0]
  calc
    _ ≤ ‖approximation (a := a) hm.le hN - term (a := a) hm.le hN 0‖ :=
      abs_norm_sub_norm_le _ _
    _ = ‖term (a := a) hm.le hN 1 + term (a := a) hm.le hN 2‖ := by
      unfold approximation
      rw [add_assoc, add_sub_cancel_left]
    _ ≤ ‖term (a := a) hm.le hN 1‖ + ‖term (a := a) hm.le hN 2‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [h0]
      linarith only [term_norm (a := a) hm.le hN 1, term_norm (a := a) hm.le hN 2,
        show c * (radius a m / N + (radius a m / N) ^ 2) =
          c * (radius a m / N) ^ 1 + c * (radius a m / N) ^ 2 by ring]

/-- The full trace norm of the zero-extended distant Cauchy tail through the second
relative correction, with a uniform cubic error in the regularizer and short-width ratios. -/
theorem cauchy_corner_far_tail_second_correction (a m N : ℝ) (ha : 0 < a) (hm : 0 < m)
    (hN : 0 < N) (hδ : Real.sqrt (a ^ 2 + m ^ 2) / N ≤ 1 / 8) :
    ∃ (hK : MemLp (tailKernel a m (Ioi N)) 2 volPair)
      (hT : IsTraceClass (integralKernelOp vol (tailKernel a m (Ioi N)) hK)),
      |traceNorm (integralKernelOp vol (tailKernel a m (Ioi N)) hK) hT / Real.sqrt (m / N) -
        (1 - m / (6 * N) + (3 * m ^ 2 / 40 - a ^ 2 / 6) / N ^ 2)| ≤
          5 * (Real.sqrt (a ^ 2 + m ^ 2) / N) ^ 3 := by
  obtain ⟨hK, hT, _⟩ := cauchy_corner_tail_trace a m N (Ioi N) ha hm.le hN.le
    measurableSet_Ioi Subset.rfl
  let r := m / N
  let b := a / N
  let δ := radius a m / N
  let c := Real.sqrt r
  let F := approximation (a := a) hm.le hN
  let u := outputVector (a := a) (N := N) hm.le
  let v := inputVector hN
  let A : TraceClass Line := ∑ j : Fin 3, rankOneTrace (u j) (v j)
  let d := r ^ 3 / 2160
  let B := product r b
  have hr : 0 < r := div_pos hm hN
  have hb : 0 ≤ b := (div_pos ha hN).le
  have hδ₀ : 0 ≤ δ := div_nonneg (Real.sqrt_nonneg _) hN.le
  have hδ₁ : δ ≤ 1 / 8 := hδ
  have hc : 0 < c := Real.sqrt_pos.2 hr
  have hδsq : r ^ 2 + b ^ 2 = δ ^ 2 := by
    dsimp [r, b, δ, radius]
    simp only [div_pow, Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + m ^ 2)]
    ring
  have hF : F = (c : ℂ) • A := normalized_approximation hm hN
  have hp : ‖F‖ / c = ‖A‖ := by
    rw [hF, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      mul_div_cancel_left₀ _ hc.ne']
  have hB : Matrix.gram ℂ v * Matrix.gram ℂ u = B := by
    rw [input_gram hN, output_gram hm hN]
    rfl
  have hd : 0 < d := by dsimp [d]; positivity
  have hdet : (Matrix.gram ℂ v * Matrix.gram ℂ u).det = ((d ^ 2 : ℝ) : ℂ) := by
    rw [hB]
    exact det_product r b
  have hu : (Matrix.gram ℂ u).det ≠ 0 := by
    intro hz
    rw [Matrix.det_mul, hz, mul_zero] at hdet
    exact (by exact_mod_cast (pow_ne_zero 2 hd.ne') : ((d ^ 2 : ℝ) : ℂ) ≠ 0) hdet.symm
  obtain ⟨q, hq, hpEq, hqEq⟩ := rankThree_invariants u v hu d hd.le hdet
  have hp1 : |‖A‖ - 1| ≤ δ + δ ^ 2 := by
    rw [← hp]
    exact approximation_near_one (a := a) hm hN
  have hFinite : |‖A‖ - (1 - r / 6 + 3 * r ^ 2 / 40 - b ^ 2 / 6)| ≤ 3 * δ ^ 3 :=
    second_order_scalar hr hb hδ₁ hδ₀ hδsq hp1 hq
      (by simpa only [hB] using hpEq) (by simpa only [hB] using hqEq)
      (trace_product r b) (secondInvariant_product r b)
  let W := TraceClass.ofOperator _ hT
  have hApprox : |‖W‖ / c - ‖A‖| ≤ (8 / 7) * δ ^ 3 := by
    rw [← hp, ← sub_div, abs_div, abs_of_pos hc]
    have hsmall : δ < 1 := by linarith
    apply (div_le_iff₀ hc).2
    calc
      _ ≤ ‖W - F‖ := abs_norm_sub_norm_le _ _
      _ ≤ c * δ ^ 3 / (1 - δ) := approximation_remainder ha hm hN hsmall hK hT
      _ ≤ _ := by
        apply (div_le_iff₀ (sub_pos.mpr hsmall)).2
        nlinarith only [mul_nonneg (mul_nonneg hc.le (pow_nonneg hδ₀ 3))
          (show 0 ≤ (8 / 7) * (1 - δ) - 1 by linarith)]
  refine ⟨hK, hT, ?_⟩
  have hL : 1 - m / (6 * N) + (3 * m ^ 2 / 40 - a ^ 2 / 6) / N ^ 2 =
      1 - r / 6 + 3 * r ^ 2 / 40 - b ^ 2 / 6 := by dsimp [r, b]; ring
  rw [hL]
  change |traceNorm W.1 (TraceClass.isTraceClass_coe W) / c -
    (1 - r / 6 + 3 * r ^ 2 / 40 - b ^ 2 / 6)| ≤ 5 * δ ^ 3
  rw [← TraceClass.norm_eq_traceNorm W]
  calc
    _ ≤ |‖W‖ / c - ‖A‖| + |‖A‖ - (1 - r / 6 + 3 * r ^ 2 / 40 - b ^ 2 / 6)| :=
      abs_sub_le _ _ _
    _ ≤ _ := by linarith only [hApprox, hFinite, pow_nonneg hδ₀ 3]


end D5.S3.Analytic.Fourier.CauchyCornerTailSecondCorrection
