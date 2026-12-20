/- GID: D5/S3/Analytic/Asymptotics/DirichletLengthMeanSquare
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/DirichletLengthMeanSquare
   mirror-E: none(waiver:noncomputational-mean-square-bound)
   anchors: []
   utility: none
   digest: A Fejer majorant controls the mean square by length-weighted Dirichlet coefficient energy. -/

import D5.S3.Analytic.Fourier.AngularFejerKernel
import D5.S3.Analytic.Asymptotics.DirichletPolynomialMeanSquare

/-! The triangular Fourier transform of the Fejer kernel localizes pairs of logarithmic frequencies. -/

set_option autoImplicit false

namespace D5.S3.Analytic.Asymptotics.DirichletLengthMeanSquare

noncomputable section

open Finset MeasureTheory Complex
open scoped ComplexConjugate
open D5.S3.Analytic.Fourier.AngularFejerKernel
open D5.S3.Weil.DirichletPolynomialMeanSquare

private theorem log_window_displacement {b : ℝ} {m n : ℕ}
    (hb : 0 ≤ b) (hbhalf : b ≤ 1 / 2)
    (hm : 0 < m) (hn : 0 < n)
    (hclose : |Real.log (m : ℝ) - Real.log (n : ℝ)| ≤ b) :
    |(m : ℝ) - (n : ℝ)| ≤ 2 * b * n := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hleft, hright⟩ := abs_le.mp hclose
  have hmn := Real.one_sub_inv_le_log_of_pos (div_pos hmR hnR)
  have hnm := Real.one_sub_inv_le_log_of_pos (div_pos hnR hmR)
  rw [Real.log_div hmR.ne' hnR.ne', inv_div] at hmn
  rw [Real.log_div hnR.ne' hmR.ne', inv_div] at hnm
  have hg₁ : (m : ℝ) - n ≤ b * m := by
    have h : 1 - (n : ℝ) / m ≤ b := hmn.trans hright
    have heq : 1 - (n : ℝ) / m = ((m : ℝ) - n) / m := by
      field_simp [hmR.ne']
    rw [heq, div_le_iff₀ hmR] at h
    exact h
  have hg₂ : (n : ℝ) - m ≤ b * n := by
    have h : 1 - (m : ℝ) / n ≤ b := hnm.trans (by linarith)
    have heq : 1 - (m : ℝ) / n = ((n : ℝ) - m) / n := by
      field_simp [hnR.ne']
    rw [heq, div_le_iff₀ hnR] at h
    exact h
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg hb hnR.le]
  · by_cases h : (m : ℝ) ≤ n
    · nlinarith [mul_nonneg hb hnR.le]
    · have hprod := mul_nonneg (sub_nonneg.mpr hbhalf) (sub_nonneg.mpr (le_of_not_ge h))
      nlinarith

private theorem int_window_card (s : Finset ℕ) (a c : ℝ)
    (h : ∀ m ∈ s, a ≤ (m : ℝ) ∧ (m : ℝ) ≤ c) (hac : a ≤ c) :
    (s.card : ℝ) ≤ c - a + 1 := by
  classical
  by_cases hs : s.Nonempty
  · let first := s.min' hs
    let last := s.max' hs
    have hf := h first (s.min'_mem hs)
    have hl := h last (s.max'_mem hs)
    have hfl : first ≤ last := s.min'_le last (s.max'_mem hs)
    have hsub : s ⊆ Finset.Icc first last := fun m hm =>
      Finset.mem_Icc.mpr ⟨s.min'_le m hm, s.le_max' m hm⟩
    have hcard : s.card ≤ last + 1 - first := by
      simpa only [Nat.card_Icc] using Finset.card_le_card hsub
    have hcast : (s.card : ℝ) ≤ (last + 1 - first : ℕ) := by exact_mod_cast hcard
    rw [Nat.cast_sub (hfl.trans (Nat.le_succ last)), Nat.cast_succ] at hcast
    linarith [hf.1, hl.2]
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty, Nat.cast_zero]
    linarith

private theorem row_card (N n : ℕ) (b : ℝ)
    (hn : 0 < n) (hb : 0 ≤ b) (hbhalf : b ≤ 1 / 2) :
    (((Finset.Icc 1 N).filter
      (fun (m : ℕ) => |Real.log (m : ℝ) - Real.log (n : ℝ)| ≤ b)).card : ℝ) ≤ 1 + 4 * b * n := by
  classical
  let s := (Finset.Icc 1 N).filter (fun (m : ℕ) => |Real.log (m : ℝ) - Real.log (n : ℝ)| ≤ b)
  have hrad : 0 ≤ 2 * b * (n : ℝ) := by positivity
  have hwindow (m : ℕ) (hm : m ∈ s) :
      (n : ℝ) - 2 * b * n ≤ m ∧ (m : ℝ) ≤ n + 2 * b * n := by
    obtain ⟨hcut, hlog⟩ := Finset.mem_filter.mp hm
    have hmpos : 0 < m := (Finset.mem_Icc.mp hcut).1
    obtain ⟨hl, hu⟩ := abs_le.mp (log_window_displacement hb hbhalf hmpos hn hlog)
    exact ⟨by linarith, by linarith⟩
  have hcard := int_window_card s _ _ hwindow (by linarith)
  change (s.card : ℝ) ≤ _
  linarith

private def logGap (m n : ℕ) : ℝ := Real.log (m : ℝ) - Real.log (n : ℝ)

private def logNeighbor (b : ℝ) (m n : ℕ) : ℝ :=
  if |logGap m n| ≤ b then 1 else 0

private theorem logNeighbor_swap (b : ℝ) (m n : ℕ) : logNeighbor b m n = logNeighbor b n m := by
  unfold logNeighbor logGap
  rw [abs_sub_comm (Real.log (m : ℝ)) (Real.log (n : ℝ))]

private theorem tent_le_neighbor {b : ℝ} (hb : 0 < b) (m n : ℕ) :
    phi b (logGap m n) ≤ logNeighbor b m n := by
  by_cases h : |logGap m n| ≤ b
  · simp only [logNeighbor, ite_eq_left h, phi, max_le_iff]
    exact ⟨zero_le_one, sub_le_self _ (div_nonneg (abs_nonneg _) hb.le)⟩
  · rw [phi_eq_zero hb (le_of_not_ge h), logNeighbor, ite_eq_right h]

private theorem sum_neighbors (N n : ℕ) (b : ℝ)
    (hn : 0 < n) (hb : 0 ≤ b) (hbhalf : b ≤ 1 / 2) :
    (∑ m ∈ Icc 1 N, logNeighbor b n m) ≤ 1 + 4 * b * n := by
  classical
  simp_rw [logNeighbor_swap b n]
  have h : (∑ m ∈ Icc 1 N, logNeighbor b m n) =
      (((Icc 1 N).filter (fun m => |logGap m n| ≤ b)).card : ℝ) := by
    rw [← Finset.sum_boole]
    rfl
  rw [h]
  exact row_card N n b hn hb hbhalf

private theorem weighted_pair_bound (N : ℕ) (a : ℕ → ℂ) {b : ℝ}
    (hb : 0 < b) (hbhalf : b ≤ 1/2) :
    (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
      (a m * conj (a n) * (phi b (logGap m n) : ℂ)).re) ≤
      ∑ n ∈ Icc 1 N, (1 + 4 * b * n) * ‖a n‖ ^ 2 := by
  classical
  let S := Icc 1 N
  have hn (m n : ℕ) : 0 ≤ logNeighbor b m n := by
    unfold logNeighbor
    split <;> positivity
  have hpair (m n : ℕ) :
      (a m * conj (a n) * (phi b (logGap m n) : ℂ)).re ≤
        logNeighbor b m n * (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2 := by
    have hp : 0 ≤ phi b (logGap m n) := le_max_left _ _
    calc
      _ ≤ ‖a m * conj (a n) * (phi b (logGap m n) : ℂ)‖ := Complex.re_le_norm _
      _ = ‖a m‖ * ‖a n‖ * phi b (logGap m n) := by
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hp]
      _ ≤ ‖a m‖ * ‖a n‖ * logNeighbor b m n :=
        mul_le_mul_of_nonneg_left (tent_le_neighbor hb m n) (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left
          (show ‖a m‖ * ‖a n‖ ≤ (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2 by
            nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]) (hn m n)
        convert h using 1 <;> ring
  have hswap :
      (∑ m ∈ S, ∑ n ∈ S, logNeighbor b m n * ‖a n‖ ^ 2) =
        ∑ m ∈ S, ∑ n ∈ S, logNeighbor b m n * ‖a m‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [logNeighbor_swap b]
  change (∑ m ∈ S, ∑ n ∈ S, _) ≤ ∑ n ∈ S, _
  calc
    _ ≤ ∑ m ∈ S, ∑ n ∈ S, logNeighbor b m n * (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2 :=
      Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => hpair m n
    _ = ∑ m ∈ S, (∑ n ∈ S, logNeighbor b m n) * ‖a m‖ ^ 2 := by
      have hs :
          (∑ m ∈ S, ∑ n ∈ S, logNeighbor b m n * (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) =
            ((∑ m ∈ S, ∑ n ∈ S, logNeighbor b m n * ‖a m‖ ^ 2) +
             (∑ m ∈ S, ∑ n ∈ S, logNeighbor b m n * ‖a n‖ ^ 2)) / 2 := by
        simp only [mul_add, div_eq_mul_inv]
        simp_rw [← Finset.sum_mul]
        congr 1
        simp only [Finset.sum_add_distrib, Finset.sum_mul]
      rw [hs, hswap]
      simp only [Finset.sum_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum fun n hn =>
      mul_le_mul_of_nonneg_right
        (sum_neighbors N n b (Finset.mem_Icc.mp hn).1 hb.le hbhalf) (sq_nonneg _)

private def kernelTerm (b : ℝ) (a : ℕ → ℂ) (m n : ℕ) (t : ℝ) : ℂ :=
  (a m * conj (a n)) * ((K b t : ℂ) * phase (-logGap m n) t)

private theorem integrable_kernelTerm (b : ℝ) (a : ℕ → ℂ) (m n : ℕ) (hb : 0 < b) :
    Integrable (kernelTerm b a m n) := by
  have hi : Integrable (fun t => (K b t : ℂ)) := (fejer_law hb).2.1.ofReal
  have hcont : Continuous (phase (-logGap m n)) := by unfold phase; fun_prop
  have hphase : Integrable (fun t => (K b t : ℂ) * phase (-logGap m n) t) := by
    exact hi.mul_bdd (c := 1) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => le_of_eq (norm_phase _ t)))
  exact hphase.const_mul _

private theorem integral_kernelTerm (b : ℝ) (a : ℕ → ℂ) (m n : ℕ) (hb : 0 < b) :
    (∫ t, kernelTerm b a m n t) =
      a m * conj (a n) * (phi b (logGap m n) : ℂ) := by
  unfold kernelTerm
  rw [integral_const_mul]
  have hp (t : ℝ) :
      phase (-logGap m n) t = Complex.exp (-Complex.I * (logGap m n : ℂ) * (t : ℂ)) := by
    unfold phase
    push_cast
    congr 1
    ring
  simp_rw [hp]
  exact congrArg (fun z : ℂ => (a m * conj (a n)) * z)
    ((fejer_law hb).2.2.2.1 (logGap m n))

private theorem weighted_integrand (b : ℝ) (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    K b t * ‖polynomial N a t‖ ^ 2 =
      (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, kernelTerm b a m n t).re := by
  let S := Icc 1 N
  have hprod :
      (K b t : ℂ) * (polynomial N a t * conj (polynomial N a t)) =
        ∑ m ∈ S, ∑ n ∈ S, kernelTerm b a m n t := by
    unfold polynomial
    change (K b t : ℂ) * ((∑ m ∈ S, a m * phase (-Real.log (m : ℝ)) t) *
      conj (∑ n ∈ S, a n * phase (-Real.log (n : ℝ)) t)) = _
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp only [map_mul]
    unfold kernelTerm
    calc
      _ = (a m * conj (a n)) * ((K b t : ℂ) *
            (phase (-Real.log (m : ℝ)) t * conj (phase (-Real.log (n : ℝ)) t))) := by ring
      _ = _ := by
        have hphase := phase_mul_conj (-Real.log (m : ℝ)) (-Real.log (n : ℝ)) t
        change phase _ _ * conj (phase _ _) = _ at hphase
        rw [hphase]
        have hgap : -Real.log (m : ℝ) - -Real.log (n : ℝ) = -logGap m n := by
          unfold logGap
          ring
        rw [hgap]
  rw [← hprod, Complex.mul_conj']
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem weighted_integral (b : ℝ) (N : ℕ) (a : ℕ → ℂ) (hb : 0 < b) :
    Integrable (fun t => K b t * ‖polynomial N a t‖ ^ 2) ∧
      (∫ t, K b t * ‖polynomial N a t‖ ^ 2) =
        ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
          (a m * conj (a n) * (phi b (logGap m n) : ℂ)).re := by
  let S := Icc 1 N
  have hi (m : ℕ) : Integrable (fun t => ∑ n ∈ S, kernelTerm b a m n t) :=
    integrable_finsetSum S fun n _ => integrable_kernelTerm b a m n hb
  have hsum : Integrable (fun t => ∑ m ∈ S, ∑ n ∈ S, kernelTerm b a m n t) :=
    integrable_finsetSum S fun m _ => hi m
  simp_rw [weighted_integrand]
  refine ⟨hsum.re, ?_⟩
  change _ = ∑ m ∈ S, ∑ n ∈ S, _
  rw [show (∫ t : ℝ, (∑ m ∈ S, ∑ n ∈ S, kernelTerm b a m n t).re) =
    (∫ t : ℝ, ∑ m ∈ S, ∑ n ∈ S, kernelTerm b a m n t).re from integral_re hsum,
    integral_finsetSum S (fun m _ => hi m)]
  simp_rw [integral_finsetSum S (fun n _ => integrable_kernelTerm b a _ n hb), integral_kernelTerm _ _ _ _ hb]
  simp only [← Complex.reCLM_apply, map_sum]

private theorem kernel_interval_lower {b T t : ℝ} (hb : 0 < b) (hbt : b * T = 1)
    (ht : t ∈ Set.Icc 0 T) : b / (8 * Real.pi) ≤ K b t := by
  have h₀ : 0 ≤ b * t / 2 := div_nonneg (mul_nonneg hb.le ht.1) (by norm_num)
  have h₁ : b * t / 2 ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hb.le) (by norm_num)).trans_eq
      (by rw [hbt])
  have hcos := Real.one_sub_sq_div_two_le_cos (x := b * t / 2)
  have hsinc := Real.cos_le_sinc (x := b * t / 2) (by rw [abs_of_nonneg h₀]; linarith [Real.one_le_pi_div_two])
  have hs : (1 : ℝ) / 2 ≤ Real.sinc (b * t / 2) := by
    have hsq : (b * t / 2)^2 ≤ (1/2 : ℝ)^2 :=
      pow_le_pow_left₀ h₀ h₁ 2
    linarith
  unfold K
  calc
    _ = b / (2 * Real.pi) * (1/2 : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hs 2) (by positivity)

/-- The finite Dirichlet mean square on a window of length at least two. -/
theorem length_weighted_mean_square (N : ℕ) (a : ℕ → ℂ) {T : ℝ} (hT : 2 ≤ T) :
    (∫ t in (0 : ℝ)..T, ‖polynomial N a t‖ ^ 2) ≤
      32 * Real.pi * ∑ n ∈ Icc 1 N, (T + n) * ‖a n‖ ^ 2 := by
  let b := 1 / T
  have hTpos : 0 < T := by linarith
  have hb : 0 < b := one_div_pos.mpr hTpos
  have hbhalf : b ≤ 1/2 := by
    apply (div_le_iff₀ hTpos).mpr
    linarith
  have hbt : b * T = 1 := by dsimp [b]; field_simp
  let f (t : ℝ) := ‖polynomial N a t‖ ^ 2
  have hf : Continuous f := by
    unfold f polynomial phase
    fun_prop
  have hfi : IntegrableOn f (Set.Ioc 0 T) :=
    (hf.intervalIntegrable 0 T).1
  obtain ⟨hki, hformula⟩ := weighted_integral b N a hb
  have hcomp : (b / (8 * Real.pi)) * (∫ t in (0 : ℝ)..T, f t) ≤ ∫ t, K b t * f t := by
    rw [intervalIntegral.integral_of_le hTpos.le, ← integral_const_mul]
    calc
      _ ≤ ∫ t in Set.Ioc (0 : ℝ) T, K b t * f t := by
        apply setIntegral_mono_on (hfi.const_mul _) hki.integrableOn measurableSet_Ioc
        intro t ht
        exact mul_le_mul_of_nonneg_right (kernel_interval_lower hb hbt ⟨ht.1.le, ht.2⟩)
          (sq_nonneg _)
      _ ≤ _ := setIntegral_le_integral hki (Filter.Eventually.of_forall fun t =>
        mul_nonneg ((fejer_law hb).1 t) (sq_nonneg _))
  rw [hformula] at hcomp
  have h := hcomp.trans (weighted_pair_bound N a hb hbhalf)
  have hscale : 0 < b / (8 * Real.pi) := by positivity
  change (∫ t in (0 : ℝ)..T, f t) ≤ _
  have hrhs :
      (b / (8 * Real.pi)) *
          (32 * Real.pi * ∑ n ∈ Icc 1 N, (T + n) * ‖a n‖ ^ 2) =
        ∑ n ∈ Icc 1 N, (4 + 4 * b * n) * ‖a n‖ ^ 2 := by
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    calc
      _ = (4 * b) * ∑ n ∈ Icc 1 N, (T + n) * ‖a n‖ ^ 2 := by field_simp [hπ]; ring
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        calc
          _ = (4 * (b * T) + 4 * b * n) * ‖a n‖ ^ 2 := by ring
          _ = _ := by rw [hbt, mul_one]
  apply (mul_le_mul_iff_right₀ hscale).mp
  rw [← mul_comm _ (b / (8 * Real.pi)), hrhs]
  rw [mul_comm _ (b / (8 * Real.pi))]
  exact h.trans (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
    (by linarith : 1 + 4 * b * n ≤ 4 + 4 * b * n) (sq_nonneg _))

end

end D5.S3.Analytic.Asymptotics.DirichletLengthMeanSquare
