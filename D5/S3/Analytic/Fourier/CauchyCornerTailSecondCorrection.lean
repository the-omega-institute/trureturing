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
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unfold radius; positivity), hnorm]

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

end D5.S3.Analytic.Fourier.CauchyCornerTailSecondCorrection
