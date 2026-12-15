import NativeDyadic
import D5.S3.Weil.Probability.AnalyticLogarithmicContinuation
import D5.S3.Weil.ZetaBridge.RightHalfStripRiemannReduction
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.MellinTransform
import D5.S3.Weil.Mertens.Cryptids.Schoenfeld
import D5.S3.Weil.Mertens.WeightedPrimeLimit

namespace NativeWords
open Filter Finset
open scoped Topology
noncomputable section

def omitted (S : Finset ℕ) : ℝ :=
  ∑ k ∈ S.erase 0, ArithmeticFunction.vonMangoldt k / (k:ℝ)

def primeCenter (S : Finset ℕ) := -Real.eulerMascheroniConstant - omitted S

theorem square_identity (S : Finset ℕ) (n : ℕ) (hn : S.sup id ≤ n^2) :
    centered (squareMass S) (primeCenter S) n =
      Mertens.E₁Λ ((n:ℝ)^2) - (-Real.eulerMascheroniConstant) := by
  have eq : (Ioc 0 (n^2)).filter (fun k => k ∈ S) = S.erase 0 := by
    ext k
    rw [mem_filter, mem_Ioc, mem_erase]
    constructor
    · exact fun h => ⟨h.1.1.ne', h.2⟩
    · rintro ⟨hk,hs⟩
      exact ⟨⟨Nat.pos_of_ne_zero hk, (le_sup (f := id) hs).trans hn⟩,hs⟩
  have term (k : ℕ) : primeMass S k = ArithmeticFunction.vonMangoldt k / (k:ℝ) -
      (if k ∈ S then ArithmeticFunction.vonMangoldt k / (k:ℝ) else 0) := by
    unfold primeMass
    split <;> simp
  unfold centered squareMass primeCenter omitted Mertens.E₁Λ
  have hf : ⌊(n:ℝ)^2⌋₊ = n^2 := by rw [← Nat.cast_pow, Nat.floor_natCast]
  simp only [term, sum_sub_distrib, ← sum_filter, eq, hf, Real.log_pow, Nat.cast_ofNat]
  ring

theorem square_converges (S : Finset ℕ) :
    Tendsto (centered (squareMass S) (primeCenter S)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have ht := (D5.S3.Weil.Mertens.WeightedPrimeLimit.E1Lambda_tendsto.comp h).sub_const
    (-Real.eulerMascheroniConstant)
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (S.sup id)] with n hn
  exact (square_identity S n (hn.trans (by nlinarith [Nat.zero_le n]))).symm

theorem prime_criterion (S : Finset ℕ) (X : ℕ → ℕ) (k : ℕ → ℤ)
    (hw : ∀ᶠ n in atTop, 0 < X n ∧ X n ≤ n ∧ n < 2*X n) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      circular (threeScale (fun j => observed S X j+256*(k j:ℝ)) n) ≤ C*windowRate n) ↔
      controlled (primeAverage S X (primeCenter S)) :=
  prime_modular S X _ k hw (square_converges S)

def blockBase (n : ℕ) := 2 ^ Nat.log 2 n

theorem block_valid :
    ∀ᶠ n in atTop, 0 < blockBase n ∧ blockBase n ≤ n ∧ n < 2*blockBase n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  unfold blockBase
  refine ⟨by positivity, Nat.pow_log_le_self _ (by omega), ?_⟩
  rw [mul_comm, ← pow_succ]
  exact Nat.lt_pow_succ_log_self (by decide) n

def squareError (j : ℕ) := Mertens.E₁Λ ((j:ℝ)^2) + Real.eulerMascheroniConstant

def errorWindow (n : ℕ) := symmetricMean squareError n (Nat.sqrt (blockBase n))

theorem omit_cancel (S : Finset ℕ) :
    primeAverage S blockBase (primeCenter S) =ᶠ[atTop] errorWindow := by
  filter_upwards [block_valid, eventually_ge_atTop (2*S.sup id+2)] with n hn hN
  have hs := (Nat.sqrt_le' _).trans hn.2.1
  have hd : 2 * Nat.sqrt (blockBase n) ≤ n+1 := by nlinarith
  unfold primeAverage errorWindow symmetricMean
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have ha : S.sup id ≤ n+i-j := by omega
  have hb : S.sup id ≤ (n+i-j)^2 := ha.trans (by nlinarith [Nat.zero_le (n+i-j)])
  rw [square_identity S _ hb, sub_neg_eq_add]
  rfl

theorem dyadic_criterion (S : Finset ℕ) (k : ℕ → ℤ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      circular (threeScale (fun j => observed S blockBase j+256*(k j:ℝ)) n) ≤
        C*windowRate n) ↔ controlled errorWindow := by
  rw [prime_criterion S blockBase k block_valid]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h,omit_cancel S] with n hn he
    exact he ▸ hn
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h,omit_cancel S] with n hn he
    exact he.symm ▸ hn

open D5.S3.Weil.Mertens MeasureTheory

def psiKernel (u : ℝ) := (Chebyshev.psi u - u) / u^2

theorem square_tail (n : ℕ) (hn : 2 ≤ (n:ℝ)^2) :
    squareError n = (Chebyshev.psi ((n:ℝ)^2) - (n:ℝ)^2) / (n:ℝ)^2 -
      ∫ u in Set.Ioi ((n:ℝ)^2), psiKernel u := by
  unfold squareError Mertens.E₁Λ psiKernel
  rw [CompleteChebyshevTailIdentity.complete_chebyshev_tail_identity
    WeightedPrimeLimit.chebyshev_error_kernel_integrable hn, sub_div,
    div_self (by linarith : (n:ℝ)^2 ≠ 0)]
  ring

theorem psi_local (rh : RiemannHypothesis) (n u : ℝ) (hn : 100 ≤ n)
    (ha : n^2 ≤ u) (hb : u ≤ (2*n)^2) :
    |(Chebyshev.psi u - u) / u| ≤ 16 * (Real.log n ^ 2 / n) := by
  have hp : 0 < n := by linarith
  have hu : 5000 ≤ u := by nlinarith
  have up : 0 < u := by linarith
  have h := ConjectureMachines.Semantics.Riemann.abs_psi_sub_self_le_seven_eighths_of_five_thousand_le rh hu
  unfold ConjectureMachines.Semantics.Riemann.SchoenfeldPsiBound at h
  have hl := Real.log_le_log up (hb.trans (show (2*n)^2 ≤ n^4 by
    rw [show n^4 = (n^2)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2))
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have hl2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ u)) hl 2
  have hs : n ≤ Real.sqrt u := by
    simpa [Real.sqrt_sq hp.le] using Real.sqrt_le_sqrt ha
  have hm : Real.sqrt u * n ≤ u :=
    (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg u)).trans_eq (Real.mul_self_sqrt up.le)
  rw [abs_div, abs_of_pos up, ← mul_div_assoc, div_le_div_iff₀ up hp]
  apply (mul_le_mul_of_nonneg_right h hp.le).trans
  have ht := mul_le_mul hm hl2 (sq_nonneg _) up.le
  nlinarith [mul_nonneg (sq_nonneg (Real.log n)) up.le]

#print axioms square_tail
#print axioms psi_local
theorem psi_interval (rh : RiemannHypothesis) (n : ℝ) (hn : 100 ≤ n) :
    |∫ u in n^2..(2*n)^2, psiKernel u| ≤ 48 * (Real.log n ^ 2 / n) := by
  have hp : 0 < n := by linarith
  have hab : n^2 ≤ (2*n)^2 := by nlinarith
  have h : ∀ u ∈ Set.uIoc (n^2) ((2*n)^2), ‖psiKernel u‖ ≤
      16 * (Real.log n ^ 2 / n) / n^2 := by
    rw [Set.uIoc_of_le hab]
    intro u hu
    have up : 0 < u := lt_trans (by positivity) hu.1
    rw [Real.norm_eq_abs, psiKernel, pow_two u, ← div_div, abs_div, abs_of_pos up]
    exact (div_le_div_of_nonneg_right (psi_local rh n u hn hu.1.le hu.2) up.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hu.1.le)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hi
  apply hi.trans_eq
  field_simp
  ring

theorem square_delta (rh : RiemannHypothesis) : controlled (delta2 squareError) := by
  refine ⟨80, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 100] with n hn
  have h : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have ha : 2 ≤ (n:ℝ)^2 := by nlinarith
  have hab : (n:ℝ)^2 ≤ (2*(n:ℝ))^2 := by nlinarith
  have hi (x : ℝ) (hx : 2 ≤ x) : IntegrableOn psiKernel (Set.Ioi x) :=
    WeightedPrimeLimit.chebyshev_error_kernel_integrable.mono_set
      (Set.Ioi_subset_Ioi (by linarith))
  have hs := intervalIntegral.integral_interval_add_Ioi (hi _ ha) (hi _ (ha.trans hab))
  have a := abs_le.mp (psi_local rh n _ h le_rfl hab)
  have b := abs_le.mp (psi_local rh n _ h hab le_rfl)
  have d := abs_le.mp (psi_interval rh n h)
  rw [delta2, square_tail n ha, square_tail (2*n) (by push_cast; exact ha.trans hab),
    windowRate, abs_le]
  push_cast
  constructor <;> linarith

#print axioms psi_interval
#print axioms square_delta
theorem square_rate (rh : RiemannHypothesis) : controlled squareError := by
  apply recover _ _ (square_delta rh)
  have h : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  unfold squareError
  simpa [Function.comp_def] using
    (WeightedPrimeLimit.E1Lambda_tendsto.comp h).add_const Real.eulerMascheroniConstant

theorem window_rate_of_square (hs : controlled squareError) : controlled errorWindow := by
  obtain ⟨C,hC,h⟩ := hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨8*C, by positivity, ?_⟩
  filter_upwards [block_valid, eventually_ge_atTop (2*N+2)] with n hn hn'
  have hs := (Nat.sqrt_le' _).trans hn.2.1
  have hd : 2 * Nat.sqrt (blockBase n) ≤ n+1 := by nlinarith
  apply mean_bound _ _ _ _ (Nat.sqrt_pos.mpr hn.1)
  intro i hi j hj
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  let m := n+i-j
  have hm : N ≤ m := by unfold m; omega
  have mp : 1 ≤ m := by unfold m; omega
  have np : 2 ≤ n := by omega
  have a : (n:ℝ) ≤ 2*m := by exact_mod_cast (show n ≤ 2*m by unfold m; omega)
  have b : (m:ℝ) ≤ (n:ℝ)^2 := by
    have u : m ≤ 2*n := by unfold m; omega
    exact_mod_cast (show m ≤ n^2 by nlinarith)
  have l := Real.log_le_log (by positivity) b
  rw [Real.log_pow, Nat.cast_ofNat] at l
  have l2 := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast mp : 1 ≤ (m:ℝ))) l 2
  apply (hN m hm).trans
  rw [mul_comm 8 C, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  unfold windowRate
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right l2 (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right a (sq_nonneg (Real.log n))]

theorem rh_implies_readout (rh : RiemannHypothesis) (S : Finset ℕ) (k : ℕ → ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      circular (threeScale (fun j => observed S blockBase j+256*(k j:ℝ)) n) ≤
        C*windowRate n :=
  (dyadic_criterion S k).mpr (window_rate_of_square (square_rate rh))

#print axioms square_rate
#print axioms window_rate_of_square
#print axioms rh_implies_readout
theorem square_step (j : ℕ) (hj : 0 < j) :
    |diff squareError j| ≤ (6*Real.log ((j:ℝ)+1)+2)/j := by
  have he (n : ℕ) : squareError n = centered (squareMass ∅) (primeCenter ∅) n := by
    rw [square_identity ∅ n (by simp), sub_neg_eq_add]
    rfl
  have hm : squareMass ∅ j +
      (∑ k ∈ Ioc (j^2) ((j+1)^2), primeMass ∅ k) = squareMass ∅ (j+1) :=
    sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.pow_le_pow_left (Nat.le_succ j) 2)
  have hu := interval_mass ∅ j hj
  have hl : 0 ≤ ∑ k ∈ Ioc (j^2) ((j+1)^2), primeMass ∅ k :=
    sum_nonneg fun k _ => (mass_bounds _ k).1
  have jp : 0 < (j:ℝ) := by positivity
  have l := Real.log_le_log jp (show (j:ℝ) ≤ j+1 by linarith)
  have u := Real.log_le_sub_one_of_pos (div_pos (show 0 < (j:ℝ)+1 by positivity) jp)
  rw [Real.log_div (by positivity) jp.ne', add_div, div_self jp.ne'] at u
  have v : 0 ≤ 6*Real.log ((j:ℝ)+1)/j := by
    have := Real.log_nonneg (show 1 ≤ (j:ℝ)+1 by linarith)
    positivity
  rw [diff, he, he, centered, centered, Nat.cast_add, Nat.cast_one, abs_le, add_div]
  constructor <;> linarith [show (0:ℝ) ≤ 2/j by positivity,
    show (2:ℝ)/j = 2*(1/j) by ring]

#print axioms square_step
theorem square_unsmooth (X a m : ℕ) (hx : 4 ≤ X) (ha : X ≤ a) (hm : a+m ≤ 2*X) :
    |segment (fun n => symmetricMean squareError n (Nat.sqrt X)) a m -
      segment squareError a m| ≤ 24*Real.log X + 4 := by
  have hp : 0 < X := by omega
  have hs := Nat.sqrt_le' X
  have hh : 2*Nat.sqrt X ≤ X := by
    by_cases h : 2 ≤ Nat.sqrt X
    · nlinarith [Nat.mul_le_mul_right (Nat.sqrt X) h]
    · omega
  have hl : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hp)
  let B := 24*Real.log X + 4
  have hb : 0 ≤ B := by unfold B; positivity
  apply (unsmooth squareError a m (Nat.sqrt X) (Nat.sqrt_pos.mpr hp)
    (by omega) (B/X) (by positivity) ?_).trans
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm B]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hb
  intro k hk hk'
  have kp : 0 < k := by omega
  have lo : (X:ℝ) ≤ 2*k := by exact_mod_cast (show X ≤ 2*k by omega)
  have hi : (k:ℝ)+1 ≤ (X:ℝ)^2 := by
    have h : k+1 ≤ 3*X := by omega
    exact_mod_cast (show k+1 ≤ X^2 by nlinarith)
  have hlog := Real.log_le_log (by positivity) hi
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  apply (square_step k kp).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have t := mul_le_mul_of_nonneg_right lo hb
  unfold B at *
  nlinarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) X)]

#print axioms square_unsmooth
theorem block_partial (C : ℝ) (hc : 0 ≤ C) (k m N : ℕ)
    (hx : 4 ≤ 2^k) (hm : m ≤ 2^k) (hn : 2^k+m ≤ N+1)
    (hl : 1 ≤ Real.log N)
    (hw : ∀ n : ℕ, 2^k ≤ n → |errorWindow n| ≤ C * windowRate n) :
    |segment squareError (2^k) m| ≤ (C+28)*Real.log N^2 := by
  let X : ℕ := 2^k
  have xp : 0 < X := by unfold X; positivity
  have xn : X ≤ N+1 := by unfold X; omega
  by_cases z : m = 0
  · simp only [z, segment, range_zero, sum_empty, abs_zero]
    positivity
  have xN : X ≤ N := by unfold X; omega
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < X)
    (by exact_mod_cast xN : (X:ℝ) ≤ N)
  have h := square_unsmooth X X m hx le_rfl (by unfold X; omega)
  let g := fun n => symmetricMean squareError n (Nat.sqrt X)
  have term (t : ℕ) (ht : t ∈ range m) :
      |g (X+t)| ≤ C * Real.log N^2 / X := by
    have ht' := mem_range.mp ht
    have he : blockBase (X+t) = X := by
      unfold blockBase X
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := k) (by omega) (by rw [pow_succ]; omega)]
    have h0 := hw (X+t) (Nat.le_add_right _ _)
    unfold errorWindow windowRate at h0
    rw [he, ← mul_div_assoc] at h0
    apply h0.trans
    have a : (X:ℝ) ≤ ↑(X+t) := by exact_mod_cast Nat.le_add_right X t
    have b : ((X+t:ℕ):ℝ) ≤ N := by exact_mod_cast (show X+t ≤ N by unfold X; omega)
    have l := Real.log_le_log (by positivity) b
    have l0 := Real.log_nonneg (show (1:ℝ) ≤ ↑(X+t) by exact_mod_cast (show 1 ≤ X+t by omega))
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ l0 l 2) hc) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) a)
  have b : |segment g X m| ≤ C * Real.log N^2 := by
    apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum term)).trans
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity),
      mul_comm (m:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show m ≤ X from hm)) (by positivity)
  change |segment g X m - segment squareError X m| ≤ _ at h
  change |segment squareError X m| ≤ _
  rw [abs_le] at h b ⊢
  constructor <;> nlinarith

#print axioms block_partial
theorem prefix_layers (C : ℝ) (hc : 0 ≤ C) (M N : ℕ) (hm : 4 ≤ M)
    (hl : 1 ≤ Real.log N)
    (hw : ∀ n : ℕ, M ≤ n → |errorWindow n| ≤ C * windowRate n)
    (k p : ℕ) (hp : p < 2^k) (hn : p ≤ N) :
    |segment squareError 1 p| ≤ (∑ t ∈ range (2*M), |squareError (1+t)|) +
      (k:ℝ)*((C+28)*Real.log N^2) := by
  induction k generalizing p with
  | zero =>
    have : p = 0 := by simp at hp; omega
    rw [this, segment, range_zero, sum_empty, abs_zero]
    positivity
  | succ k ih =>
    rw [pow_succ] at hp
    by_cases h : p < 2^k
    · apply (ih p h hn).trans
      push_cast
      gcongr
      linarith
    by_cases he : 2^k < M
    · apply (abs_sum_le_sum_abs _ _).trans
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
    have x : 0 < 2^k := by positivity
    let m := p+1-2^k
    have ha := ih (2^k-1) (by omega) (by omega)
    have hb := block_partial C hc k m N (by omega) (by unfold m; omega)
      (by unfold m; omega) hl (fun n h => hw n (by omega))
    have eq : segment squareError 1 p = segment squareError 1 (2^k-1) +
        segment squareError (2^k) m := by
      unfold segment
      conv_lhs => rw [show p = (2^k-1)+m by unfold m; omega, sum_range_add]
      simp only [← Nat.add_assoc, show 1+(2^k-1) = 2^k by omega]
    rw [eq, Nat.cast_succ]
    apply (abs_add_le _ _).trans
    linarith

#print axioms prefix_layers
theorem square_prefix (hw : controlled errorWindow) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ N : ℕ in atTop,
      |segment squareError 1 N| ≤ A * Real.log N ^ 3 := by
  obtain ⟨C,hc,h⟩ := hw
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  let D := ∑ t ∈ range (2*(M+4)), |squareError (1+t)|
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D + 3*(C+28), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop 1)] with N hn hl
  change 1 ≤ Real.log N at hl
  have ht := prefix_layers C hc (M+4) N (by omega) hl
    (fun n ha => hM n (by omega)) (Nat.log 2 N + 1) N
    (Nat.lt_pow_succ_log_self (by decide) N) le_rfl
  apply ht.trans
  have hp : (2:ℝ) ^ Nat.log 2 N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hg := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hg
  have hb : (1:ℝ)/2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  have hk : ((Nat.log 2 N + 1 : ℕ):ℝ) ≤ 3*Real.log N := by
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))]
  rw [add_mul D]
  apply add_le_add
  · exact le_mul_of_one_le_right hd (one_le_pow₀ hl)
  · apply (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (C+28)*Real.log N^2)).trans_eq
    ring

theorem readout_prefix (S : Finset ℕ) (k : ℕ → ℤ)
    (hr : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      circular (threeScale (fun j => observed S blockBase j+256*(k j:ℝ)) n) ≤
        C*windowRate n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ N : ℕ in atTop,
      |segment squareError 1 N| ≤ A * Real.log N ^ 3 :=
  square_prefix ((dyadic_criterion S k).mp hr)

#print axioms square_prefix
#print axioms readout_prefix
open Asymptotics
def sampleCoeff (j : ℕ) : ℂ := squareError j
def staircase (x : ℝ) := ∑ j ∈ Icc 1 ⌊x⌋₊, sampleCoeff j

theorem staircase_eq (x : ℝ) : staircase x = (segment squareError 1 ⌊x⌋₊ : ℂ) := by
  have h : Icc 1 ⌊x⌋₊ = Ico 1 (⌊x⌋₊+1) := by ext; simp
  rw [staircase, h, sum_Ico_eq_sum_range, Nat.add_sub_cancel, segment, Complex.ofReal_sum]
  rfl

theorem staircase_small {x : ℝ} (hx : x < 1) : staircase x = 0 := by
  rw [staircase_eq, Nat.floor_eq_zero.mpr hx]
  simp [segment]

theorem staircase_growth (hw : controlled errorWindow) {r : ℝ} (hr : 0 < r) :
    staircase =O[atTop] fun x : ℝ => x ^ r := by
  obtain ⟨A,ha,h⟩ := square_prefix hw
  obtain ⟨M,hm⟩ := eventually_atTop.1 h
  apply IsBigO.trans _ (isLittleO_log_rpow_rpow_atTop (3:ℝ) hr).isBigO
  refine isBigO_iff.mpr ⟨A, ?_⟩
  filter_upwards [eventually_ge_atTop (M+1:ℝ)] with x hx
  have hM : M+1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; exact hx)
  have hp : 1 ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast (show 1 ≤ ⌊x⌋₊ by omega)
  have hl := Real.log_le_log (by linarith : 0 < (⌊x⌋₊:ℝ))
    (Nat.floor_le (by linarith : 0 ≤ x))
  rw [staircase_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  apply (hm _ (by omega)).trans
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Real.log_nonneg hp) hl 3).trans
    (le_abs_self _)) ha

theorem staircase_mellin (hw : controlled errorWindow) {s : ℂ} (hs : s.re < 0) :
    DifferentiableAt ℂ (mellin staircase) s := by
  apply mellin_differentiableAt_of_isBigO_rpow (a := s.re/2) (b := s.re-1)
  · have h : LocallyIntegrableOn staircase (Set.Ici 0) := by
      unfold staircase
      simpa using locallyIntegrableOn_mul_sum_Icc sampleCoeff (m := 1)
        (le_refl (0:ℝ)) (locallyIntegrableOn_const (1:ℂ))
    exact h.mono_set Set.Ioi_subset_Ici_self
  · exact staircase_growth hw (by linarith)
  · linarith
  · refine isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx
    simp [staircase_small hx]
  · linarith

#print axioms staircase_mellin
def sampleExtension (z : ℂ) := z * mellin staircase (-z)

theorem sample_holomorphic (hw : controlled errorWindow) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ sampleExtension z := by
  have h := staircase_mellin hw (s := -z) (by simp [hz])
  exact differentiableAt_id.mul (h.comp z differentiableAt_id.neg)

theorem sample_agrees (hw : controlled errorWindow) {z : ℂ} (hz : 1 < z.re) :
    LSeries sampleCoeff z = sampleExtension z := by
  have hc : Tendsto sampleCoeff atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    have h := (WeightedPrimeLimit.E1Lambda_tendsto.comp ht).add_const Real.eulerMascheroniConstant
    unfold sampleCoeff squareError
    simpa [Function.comp_def] using h.ofReal
  have hs : LSeriesSummable sampleCoeff z := by
    apply LSeriesSummable_of_isBigO_rpow hz
    simpa using hc.isBigO_one ℝ
  have hO := (staircase_growth hw (r := 1) one_pos).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Function.comp_def, staircase, Nat.floor_natCast] at hO
  rw [LSeries_eq_mul_integral _ zero_le_one hz hs hO, sampleExtension, mellin]
  congr 1
  symm
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ici_subset_Ioi.mpr (show (0:ℝ) < 1 by norm_num)) ?_,
    integral_Ici_eq_integral_Ioi]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    simp only [smul_eq_mul, show -z-1 = -(z+1) by ring, staircase]
    exact mul_comm _ _
  · intro x hx
    rw [staircase_small (lt_of_not_ge hx.2), smul_zero]

#print axioms sample_agrees
#print axioms sample_holomorphic
def weightedSum (u : ℝ) :=
  ∑ k ∈ Ioc 0 ⌊u⌋₊, ArithmeticFunction.vonMangoldt k / (k:ℝ)

theorem weighted_mono : Monotone weightedSum := by
  intro a b hab
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1, (mem_Ioc.mp hk).2.trans (Nat.floor_mono hab)⟩
  · intros
    positivity

def gapSample (x : ℝ) : ℂ :=
  if 1 ≤ x then ↑(Mertens.E₁Λ (x^2) + Real.eulerMascheroniConstant - squareError ⌊x⌋₊)
  else 0

theorem gap_cell (x : ℝ) (hx : 1 ≤ x) :
    ‖gapSample x‖ ≤ (6*Real.log ((⌊x⌋₊:ℝ)+1)+4)/⌊x⌋₊ := by
  let j := ⌊x⌋₊
  have hj : 0 < j := Nat.floor_pos.mpr hx
  have jp : 0 < (j:ℝ) := by positivity
  have a : (j:ℝ) ≤ x := Nat.floor_le (by linarith)
  have b : x ≤ (j:ℝ)+1 := (Nat.lt_floor_add_one x).le
  have lo := weighted_mono (pow_le_pow_left₀ jp.le a 2)
  have hi := weighted_mono (pow_le_pow_left₀ (by linarith : 0 ≤ x) b 2)
  have dl := Real.log_le_log jp a
  have dh := Real.log_le_log (by linarith : 0 < x) b
  have u := Real.log_le_sub_one_of_pos (div_pos (show 0 < (j:ℝ)+1 by positivity) jp)
  rw [Real.log_div (by positivity) jp.ne', add_div, div_self jp.ne'] at u
  have h := (abs_le.mp (square_step j hj)).2
  rw [gapSample, ite_eq_left hx, Complex.norm_real, Real.norm_eq_abs, abs_le]
  change weightedSum ((j:ℝ)^2) ≤ weightedSum (x^2) at lo
  unfold weightedSum at lo hi
  unfold diff squareError Mertens.E₁Λ at h
  unfold squareError Mertens.E₁Λ
  simp only [div_eq_mul_inv] at lo hi
  simp only [Nat.cast_add, Nat.cast_one, Real.log_pow, Nat.cast_ofNat,
    div_eq_mul_inv] at h ⊢
  have p := Real.log_nonneg (show 1 ≤ (j:ℝ)+1 by linarith)
  rw [div_eq_mul_inv] at u
  constructor <;> linarith [mul_nonneg p (inv_nonneg.mpr jp.le), inv_pos.mpr jp]

#print axioms gap_cell
theorem gap_bounded (x : ℝ) : ‖gapSample x‖ ≤ 10 := by
  by_cases hx : 1 ≤ x
  · apply (gap_cell x hx).trans
    have hp : 1 ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast (show 1 ≤ ⌊x⌋₊ from Nat.floor_pos.mpr hx)
    rw [div_le_iff₀ (by linarith : 0 < (⌊x⌋₊:ℝ))]
    linarith [Real.log_le_sub_one_of_pos (show 0 < (⌊x⌋₊:ℝ)+1 by positivity)]
  simp [gapSample,hx]

theorem gap_measurable : Measurable gapSample := by
  have hm : Measurable weightedSum := weighted_mono.measurable
  have he : Measurable Mertens.E₁Λ := hm.sub Real.measurable_log
  have hs : Measurable squareError := measurable_of_countable _
  unfold gapSample
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  fun_prop

theorem gap_local : LocallyIntegrableOn gapSample (Set.Ioi 0) := by
  apply LocallyIntegrable.locallyIntegrableOn
  intro x
  refine ⟨Set.Ioo (x-1) (x+1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  apply (integrableOn_const (μ := volume) (C := (10:ℝ)) (measure_Ioo_lt_top.ne)).mono'
    gap_measurable.aestronglyMeasurable
  exact Eventually.of_forall gap_bounded

#print axioms gap_local
theorem gap_decay : ∀ᶠ x : ℝ in atTop, ‖gapSample x‖ ≤ 32*(Real.log x / x) := by
  filter_upwards [eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with x hx hl
  have j : 1 ≤ (⌊x⌋₊:ℝ) := by
    exact_mod_cast (show 1 ≤ ⌊x⌋₊ from Nat.floor_pos.mpr (by linarith))
  have a := Nat.floor_le (by linarith : 0 ≤ x)
  have b := Nat.lt_floor_add_one x
  have h := Real.log_le_log (by positivity : 0 < (⌊x⌋₊:ℝ)+1)
    (by nlinarith : (⌊x⌋₊:ℝ)+1 ≤ x^2)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  apply (gap_cell x (by linarith)).trans
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ x),
    mul_le_mul_of_nonneg_right (show x ≤ 2*(⌊x⌋₊:ℝ) by linarith)
      (by linarith : 0 ≤ Real.log x)]

theorem gap_growth {a : ℝ} (ha : a < 1) :
    gapSample =O[atTop] fun x : ℝ => x ^ (-a) := by
  have h := (isLittleO_log_rpow_atTop (show 0 < 1-a by linarith)).bound
    (show (0:ℝ) < 1 by norm_num)
  refine isBigO_iff.mpr ⟨32, ?_⟩
  filter_upwards [gap_decay,h,eventually_gt_atTop 0] with x hd hl hx
  simp only [Real.norm_eq_abs, one_mul, abs_of_pos (Real.rpow_pos_of_pos hx _)] at hl ⊢
  apply hd.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [div_le_iff₀ hx, ← Real.rpow_add_one hx.ne', show -a+1 = 1-a by ring]
  exact (le_abs_self _).trans hl

theorem gap_mellin {w : ℂ} (hw : w.re < 1) :
    DifferentiableAt ℂ (mellin gapSample) w := by
  apply mellin_differentiableAt_of_isBigO_rpow (a := (1+w.re)/2) (b := w.re-1)
    gap_local (gap_growth (by linarith)) (by linarith) _ (by linarith)
  refine isBigO_iff.mpr ⟨0, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx
  simp [gapSample, not_le.mpr (show x < 1 from hx)]

theorem correction_holomorphic {s : ℂ} (hs : 1/2 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => 2 * mellin gapSample (2-2*z)) s := by
  have hw : (2-2*s).re < 1 := by simp; linarith
  exact ((gap_mellin hw).comp s (differentiableAt_const _
    |>.sub (differentiableAt_const _ |>.mul differentiableAt_id))).const_mul 2

#print axioms gap_growth
#print axioms correction_holomorphic
def sampleStep (x : ℝ) : ℂ := if 1 ≤ x then sampleCoeff ⌊x⌋₊ else 0
def samplePrimitive (x : ℝ) := ∫ t in (1:ℝ)..x, sampleStep t

theorem step_cell (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (ha : k ≤ x) (hb : x ≤ (k:ℝ)+1) :
    (∫ t in (k:ℝ)..x, sampleStep t) = (x-k) • sampleCoeff k := by
  rw [intervalIntegral.integral_of_le ha, ← integral_Ico_eq_integral_Ioc]
  have h : ∀ t ∈ Set.Ico (k:ℝ) x, sampleStep t = sampleCoeff k := by
    intro t ht
    have ht1 := (show (1:ℝ) ≤ k by exact_mod_cast hk).trans ht.1
    have he : ⌊t⌋₊ = k := (Nat.floor_eq_iff (by linarith : 0 ≤ t)).mpr
      ⟨ht.1,ht.2.trans_le hb⟩
    rw [sampleStep, ite_eq_left ht1, he]
  rw [setIntegral_congr_fun measurableSet_Ico h, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_const]

theorem coeff_bound : ∃ C : ℝ, ∀ n, ‖sampleCoeff n‖ ≤ C := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have h := (WeightedPrimeLimit.E1Lambda_tendsto.comp ht).add_const Real.eulerMascheroniConstant
  obtain ⟨C,hC⟩ := h.ofReal.norm.bddAbove_range
  exact ⟨C, fun n => hC (Set.mem_range_self n)⟩

theorem step_integrable (a b : ℝ) : IntervalIntegrable sampleStep volume a b := by
  obtain ⟨C,hC⟩ := coeff_bound
  have h : Measurable sampleStep :=
    Measurable.ite measurableSet_Ici ((measurable_of_countable sampleCoeff).comp
      (by fun_prop : Measurable (fun x : ℝ => ⌊x⌋₊))) measurable_const
  rw [intervalIntegrable_iff]
  apply IntegrableOn.of_bound measure_Ioc_lt_top h.aestronglyMeasurable C
  apply Eventually.of_forall
  intro x
  unfold sampleStep
  split
  · exact hC _
  · rw [norm_zero]
    exact (norm_nonneg _).trans (hC 0)

theorem primitive_exact (x : ℝ) (hx : 1 ≤ x) :
    samplePrimitive x + ((⌊x⌋₊:ℝ)+1-x) • sampleCoeff ⌊x⌋₊ = staircase x := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.floor_pos.mpr hx
  have h (k : ℕ) (hk : k ∈ Ico 1 (n+1)) :
      (∫ t in (k:ℝ)..↑(k+1:ℕ), sampleStep t) = sampleCoeff k := by
    rw [step_cell k (mem_Ico.mp hk).1 _ (by push_cast; linarith) (by push_cast; exact le_rfl)]
    simp
  have ht := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun i => (i:ℝ))
    (show 1 ≤ n+1 by omega) (fun k _ => step_integrable _ _)
  rw [sum_congr rfl h, Nat.cast_one, Nat.cast_add, Nat.cast_one,
    show Ico 1 (n+1) = Icc 1 n by ext; simp] at ht
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (step_integrable 1 x) (step_integrable x ((n:ℝ)+1))
  have he := intervalIntegral.integral_add_adjacent_intervals
    (step_integrable n x) (step_integrable x ((n:ℝ)+1))
  rw [step_cell n hn x (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one x).le,
    step_cell n hn _ (by linarith) le_rfl] at he
  rw [staircase, ht, ← ha, samplePrimitive]
  congr 1
  rw [eq_sub_of_add_eq' he, ← sub_smul]
  congr 1
  unfold n
  ring

#print axioms primitive_exact
#print axioms step_cell
theorem primitive_growth (hw : controlled errorWindow) {r : ℝ} (hr : 0 < r) :
    samplePrimitive =O[atTop] fun x : ℝ => x ^ r := by
  obtain ⟨C,hC⟩ := coeff_bound
  obtain ⟨D,hD⟩ := isBigO_iff.mp (staircase_growth hw hr)
  refine isBigO_iff.mpr ⟨D+C, ?_⟩
  filter_upwards [hD,eventually_ge_atTop 1] with x hd hx
  have h0 := (norm_nonneg _).trans (hC 0)
  have a : 0 ≤ (⌊x⌋₊:ℝ)+1-x := sub_nonneg.mpr (Nat.lt_floor_add_one x).le
  have b : (⌊x⌋₊:ℝ)+1-x ≤ 1 := by linarith [Nat.floor_le (by linarith : 0 ≤ x)]
  rw [eq_sub_of_add_eq (primitive_exact x hx), add_mul]
  apply (norm_sub_le _ _).trans
  apply add_le_add hd
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg a]
  apply (mul_le_of_le_one_left (norm_nonneg _) b).trans
  exact (hC _).trans (le_mul_of_one_le_right h0
    ((Real.one_le_rpow hx hr.le).trans (le_abs_self _)))

theorem primitive_zero {x : ℝ} (hx : x < 1) : samplePrimitive x = 0 := by
  rw [samplePrimitive, intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx.le,
    ← integral_Ico_eq_integral_Ioc]
  have h : ∀ t ∈ Set.Ico x 1, sampleStep t = 0 := fun t ht => by
    simp [sampleStep, not_le.mpr ht.2]
  rw [setIntegral_congr_fun measurableSet_Ico h]
  simp

theorem primitive_mellin (hw : controlled errorWindow) {w : ℂ} (h : w.re < 0) :
    DifferentiableAt ℂ (mellin samplePrimitive) w := by
  have hc : Continuous samplePrimitive := intervalIntegral.continuous_primitive step_integrable 1
  apply mellin_differentiableAt_of_isBigO_rpow (a := w.re/2) (b := w.re-1)
    (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (primitive_growth hw (by linarith)) (by linarith) _ (by linarith)
  refine isBigO_iff.mpr ⟨0, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx
  simp [primitive_zero hx]

#print axioms primitive_mellin
def continuousCandidate (z : ℂ) :=
  2 * (2*z-1) * mellin samplePrimitive (1-2*z) + 2 * mellin gapSample (2-2*z)

theorem candidate_holomorphic (hw : controlled errorWindow) :
    DifferentiableOn ℂ continuousCandidate {s : ℂ | 1/2 < s.re} := by
  intro s hs
  change 1/2 < s.re at hs
  have hp := primitive_mellin hw (w := 1-2*s) (by simp; linarith)
  have h : DifferentiableAt ℂ (fun z : ℂ => mellin samplePrimitive (1-2*z)) s :=
    hp.comp (f := fun z : ℂ => 1-2*z) (g := mellin samplePrimitive) s (by fun_prop)
  have hm : DifferentiableAt ℂ (fun z : ℂ => 2*(2*z-1)) s := by fun_prop
  exact ((hm.mul h).add (correction_holomorphic hs)).differentiableWithinAt

#print axioms candidate_holomorphic
open Set in
theorem step_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖sampleStep t‖ ≤ C := by
  obtain ⟨C,hC⟩ := coeff_bound
  have hp := (norm_nonneg _).trans (hC 0)
  refine ⟨C,hp,fun t => ?_⟩
  unfold sampleStep
  split
  · exact hC _
  · simpa using hp

def tri (w : ℂ) (t x : ℝ) := if t < x then (x:ℂ)^(w-2) * sampleStep t else 0

abbrev ray := volume.restrict (Set.Ioi (1:ℝ))

theorem tri_right (w : ℂ) (hw : w.re < 0) (t : ℝ) (ht : 1 < t) :
    (∫ x, tri w t x ∂ray) = (-(t:ℂ)^(w-1)/(w-1)) * sampleStep t := by
  have h : tri w t = (Set.Ioi t).indicator (fun x : ℝ => (x:ℂ)^(w-2) * sampleStep t) := rfl
  rw [h, integral_indicator measurableSet_Ioi, ray, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi ht.le), integral_mul_const,
    integral_Ioi_cpow_of_lt (by simp; linarith) (by linarith : 0 < t),
    show w-2+1 = w-1 by ring]

theorem tri_left (w : ℂ) (x : ℝ) (hx : 1 < x) :
    (∫ t, tri w t x ∂ray) = (x:ℂ)^(w-2) * samplePrimitive x := by
  have h : (fun t => tri w t x) = (Set.Iio x).indicator
      (fun t => (x:ℂ)^(w-2) * sampleStep t) := rfl
  rw [h, integral_indicator measurableSet_Iio, ray, Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm, Set.Ioi_inter_Iio, integral_const_mul, samplePrimitive,
    intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]

theorem tri_integrable (w : ℂ) (hw : w.re < 0) :
    Integrable (Function.uncurry (tri w)) (ray.prod ray) := by
  have hs : Measurable sampleStep :=
    Measurable.ite measurableSet_Ici ((measurable_of_countable sampleCoeff).comp
      (by fun_prop : Measurable (fun x : ℝ => ⌊x⌋₊))) measurable_const
  have hm : Measurable (Function.uncurry (tri w)) := by
    unfold Function.uncurry tri
    apply Measurable.ite (measurableSet_lt measurable_fst measurable_snd) _ measurable_const
    fun_prop
  have ha : (w-2).re < -1 := by simp; linarith
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    change 1 < t at ht
    have hi := (integrableOn_Ioi_cpow_of_lt ha (by linarith : 0 < t)).mul_const (sampleStep t)
    exact (IntegrableOn.integrable_indicator hi measurableSet_Ioi).integrableOn
  obtain ⟨C,hc,hC⟩ := step_bound
  have hi := (integrableOn_Ioi_rpow_of_lt (show w.re-1 < -1 by linarith)
    (show (0:ℝ) < 1 by norm_num)).mul_const (C / (1-w.re))
  apply hi.mono' hm.aestronglyMeasurable.norm.integral_prod_right'
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  change 1 < t at ht
  have tp : 0 < t := by linarith
  have h : (fun x => ‖Function.uncurry (tri w) (t,x)‖) = (Set.Ioi t).indicator
      (fun x : ℝ => ‖(x:ℂ)^(w-2)‖ * ‖sampleStep t‖) := by
    ext x
    simp [Function.uncurry, tri, Set.indicator]
    split <;> simp
  rw [h, integral_indicator measurableSet_Ioi, ray, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi ht.le), integral_mul_const]
  have he : (∫ x : ℝ in Set.Ioi t, ‖(x:ℂ)^(w-2)‖) = t^(w.re-1)/(1-w.re) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (f := fun x : ℝ => ‖(x:ℂ)^(w-2)‖)
      (g := fun x => x^(w-2).re) (fun x hx => Complex.norm_cpow_eq_rpow_re_of_pos
        (tp.trans hx) _), integral_Ioi_rpow_of_lt ha tp, show (w-2).re+1 = -(1-w.re) by simp; ring]
    rw [neg_div_neg_eq, neg_sub]
  have hp : 0 < 1-w.re := by linarith
  rw [he, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hC t) (by positivity)).trans_eq (by ring)

#print axioms tri_integrable
theorem ray_mellin (f : ℝ → ℂ) (hf : ∀ x, x < 1 → f x = 0) (w : ℂ) :
    mellin f w = ∫ x, (x:ℂ)^(w-1) * f x ∂ray := by
  unfold mellin
  simp only [smul_eq_mul]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ici_subset_Ioi.mpr (show (0:ℝ) < 1 by norm_num)) ?_, integral_Ici_eq_integral_Ioi]
  intro x hx
  rw [hf x (lt_of_not_ge hx.2), mul_zero]

theorem step_primitive (w : ℂ) (hw : w.re < 0) :
    mellin sampleStep w = (1-w) * mellin samplePrimitive (w-1) := by
  have hn : w-1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, Complex.one_re] at hw
    linarith
  rw [ray_mellin sampleStep (fun x hx => by simp [sampleStep,not_le.mpr hx]),
    ray_mellin samplePrimitive (fun _ hx => primitive_zero hx), sub_sub,
    show (1:ℂ)+1 = 2 by norm_num]
  have e : (∫ x, (x:ℂ)^(w-2) * samplePrimitive x ∂ray) =
      ∫ t, ∫ x, tri w t x ∂ray ∂ray := by
    rw [integral_integral_swap (tri_integrable w hw)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact (tri_left w x hx).symm
  rw [e, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  rw [tri_right w hw t ht]
  field_simp
  ring

#print axioms step_primitive
theorem ray_converges (f : ℝ → ℂ) (hm : Measurable f)
    (hf : ∀ x, x < 1 → f x = 0) (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C)
    (w : ℂ) (hw : w.re < 0) : MellinConvergent f w := by
  apply mellinConvergent_of_isBigO_rpow (a := 0) (b := w.re-1) _ _ hw _ (by linarith)
  · apply LocallyIntegrable.locallyIntegrableOn
    intro x
    exact ⟨Set.Ioo (x-1) (x+1), Ioo_mem_nhds (by linarith) (by linarith),
      IntegrableOn.of_bound measure_Ioo_lt_top hm.aestronglyMeasurable C
        (Eventually.of_forall hb)⟩
  · refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun x => ?_⟩
    simpa using hb x
  · refine isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx
    simp [hf x hx]

def fullError (x : ℝ) : ℂ :=
  if 1 ≤ x then ↑(Mertens.E₁Λ x + Real.eulerMascheroniConstant) else 0

theorem full_split (w : ℂ) (hw : w.re < 0) :
    mellin (fun x : ℝ => fullError (x ^ (2:ℝ))) w =
      mellin sampleStep w + mellin gapSample w := by
  obtain ⟨C,_,hc⟩ := step_bound
  have hm : Measurable sampleStep :=
    Measurable.ite measurableSet_Ici ((measurable_of_countable sampleCoeff).comp
      (by fun_prop : Measurable (fun x : ℝ => ⌊x⌋₊))) measurable_const
  have ha := ray_converges sampleStep hm
    (fun x hx => by simp [sampleStep,not_le.mpr hx]) C hc w hw
  have hb := ray_converges gapSample gap_measurable
    (fun x hx => by simp [gapSample,not_le.mpr hx]) 10 gap_bounded w hw
  rw [← (hasMellin_add ha hb).2]
  unfold mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  have e : x ^ (2:ℝ) = x^2 := by norm_cast
  simp only [e]
  by_cases h : 1 ≤ x
  · simp [fullError, sampleStep, gapSample, sampleCoeff, h, one_le_pow₀ h]
  · have l : ¬ 1 ≤ x^2 := by nlinarith
    simp [fullError, sampleStep, gapSample, h, l]

#print axioms full_split
theorem candidate_agrees {s : ℂ} (hs : 1 < s.re) :
    continuousCandidate s = mellin fullError (1-s) := by
  have hw : (2-2*s).re < 0 := by simp; linarith
  have h := full_split _ hw
  rw [mellin_comp_rpow, step_primitive _ hw, Complex.ofReal_ofNat,
    show (2-2*s)/2 = 1-s by ring, show 2-2*s-1 = 1-2*s by ring,
    show 1-(2-2*s) = 2*s-1 by ring, abs_of_pos (by norm_num : (0:ℝ) < 2),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat] at h
  unfold continuousCandidate
  linear_combination -2*h

#print axioms candidate_agrees
def unitRay (t : ℝ) : ℂ := if 1 ≤ t then 1 else 0

theorem unit_value (w : ℂ) (hw : w.re < 0) : mellin unitRay w = -1/w := by
  rw [ray_mellin unitRay (fun x hx => by simp [unitRay,not_le.mpr hx])]
  have h : (∫ x, (x:ℂ)^(w-1) * unitRay x ∂ray) = ∫ x, (x:ℂ)^(w-1) ∂ray := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    simp [unitRay, (show 1 < x from hx).le]
  rw [h, ray, integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
  simp

theorem log_value (w : ℂ) (hw : w.re < 0) :
    HasMellin (fun t => Real.log t • unitRay t) w (1/w^2) := by
  have hm : Measurable unitRay := Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hl : LocallyIntegrableOn unitRay (Set.Ioi 0) := by
    apply LocallyIntegrable.locallyIntegrableOn
    intro x
    refine ⟨Set.Ioo (x-1) (x+1), Ioo_mem_nhds (by linarith) (by linarith),
      IntegrableOn.of_bound measure_Ioo_lt_top hm.aestronglyMeasurable 1 ?_⟩
    apply Eventually.of_forall
    intro t
    unfold unitRay
    split <;> simp
  have ht : unitRay =O[atTop] fun x : ℝ => x ^ (-(0:ℝ)) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with x hx
    simp [unitRay,hx]
  have hb : unitRay =O[𝓝[>] 0] fun x : ℝ => x ^ (-(w.re-1)) := by
    refine isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx
    simp [unitRay,not_le.mpr (show x < 1 from hx)]
  obtain ⟨hc,hd⟩ := mellin_hasDerivAt_of_isBigO_rpow hl ht hw hb (by linarith)
  have hn : w ≠ 0 := by rintro rfl; simp at hw
  have he : (fun z : ℂ => -1/z) =ᶠ[𝓝 w] mellin unitRay := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hw)] with z hz
    exact (unit_value z hz).symm
  have d := (hasDerivAt_const w (-1:ℂ)).div (hasDerivAt_id' w) hn
  exact ⟨hc, by simpa using hd.unique (d.congr_of_eventuallyEq he.symm)⟩

#print axioms log_value
def weightedCoeff (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n / (n:ℝ)

theorem weighted_series (s : ℂ) (hs : 2 < s.re) :
    -deriv riemannZeta s / riemannZeta s =
      (s-1) * ∫ t, (t:ℂ)^(-s) * (weightedSum t : ℂ) ∂ray := by
  have hz : 1 < s.re := by linarith
  have hO : (fun n => ∑ k ∈ Icc 1 n, weightedCoeff k) =O[atTop]
      (fun n : ℕ => (n:ℝ) ^ (1:ℝ)) := by
    refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun n => ?_⟩
    have ha (k : ℕ) (hk : k ∈ Icc 1 n) : weightedCoeff k ≤ 1 := by
      have hp : (0:ℝ) < k := by exact_mod_cast (mem_Icc.mp hk).1
      rw [weightedCoeff, div_le_iff₀ hp, one_mul]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_sub_one_of_pos hp).trans (by linarith))
    have hb : 0 ≤ ∑ k ∈ Icc 1 n, weightedCoeff k := by
      unfold weightedCoeff
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hb, Real.rpow_one, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg n)]
    simpa [Nat.card_Icc] using sum_le_sum ha
  have h := LSeries_eq_mul_integral_of_nonneg weightedCoeff zero_le_one
    (show 1 < (s-1).re by simp; linarith) hO (by intro n; unfold weightedCoeff; positivity)
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz]
  refine Eq.trans ?_ (h.trans ?_)
  · unfold LSeries
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [hn]
    have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    simp [hn, weightedCoeff, Complex.cpow_sub _ _ hp]
    field_simp
  · congr 1
    apply integral_congr_ae
    filter_upwards with t
    rw [sub_add_cancel, mul_comm, weightedSum, Complex.ofReal_sum,
      show Ioc 0 ⌊t⌋₊ = Icc 1 ⌊t⌋₊ by ext; simp; omega]
    rfl

#print axioms weighted_series
theorem full_converges (w : ℂ) (hw : w.re < 0) : MellinConvergent fullError w := by
  obtain ⟨C,hc,h⟩ := step_bound
  have hm : Measurable Mertens.E₁Λ := weighted_mono.measurable.sub Real.measurable_log
  apply ray_converges _ _ _ (C+10) _ w hw
  · unfold fullError
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    fun_prop
  · intro x hx
    simp [fullError,not_le.mpr hx]
  · intro x
    by_cases hx : 1 ≤ x
    · have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
      have he : fullError x = sampleStep (Real.sqrt x) + gapSample (Real.sqrt x) := by
        simp [fullError, sampleStep, gapSample, sampleCoeff, hx, hs,
          Real.sq_sqrt (by linarith : 0 ≤ x)]
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (h _) (gap_bounded _))
    · simp [fullError,hx]
      linarith

theorem unit_converges (w : ℂ) (hw : w.re < 0) : MellinConvergent unitRay w := by
  apply ray_converges _ (Measurable.ite measurableSet_Ici measurable_const measurable_const)
    (fun x hx => by simp [not_le.mpr hx]) 1 _ w hw
  intro x
  split <;> simp

#print axioms full_converges
def regularPart (s : ℂ) := (s-1)*continuousCandidate s - Real.eulerMascheroniConstant

theorem log_deriv_identity (s : ℂ) (hs : 2 < s.re) :
    -deriv riemannZeta s / riemannZeta s = regularPart s + 1/(s-1) := by
  have hw : (1-s).re < 0 := by simp; linarith
  have hn : s-1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, Complex.one_re] at hs
    linarith
  have ha := hasMellin_add (full_converges _ hw) (log_value _ hw).1
  have hb := hasMellin_const_smul (unit_converges _ hw) (Real.eulerMascheroniConstant:ℂ)
  have he := (hasMellin_sub ha.1 hb.1).2
  rw [ha.2, hb.2, (log_value _ hw).2, unit_value _ hw, smul_eq_mul] at he
  let f := fun t => fullError t + Real.log t • unitRay t -
    (Real.eulerMascheroniConstant:ℂ) • unitRay t
  have h : (∫ t, (t:ℂ)^(-s) * (weightedSum t : ℂ) ∂ray) = mellin f (1-s) := by
    rw [ray_mellin f (by intro x hx; simp [f,fullError,unitRay,not_le.mpr hx]),
      show 1-s-1 = -s by ring]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    simp [f,fullError,unitRay,(show 1 < t from ht).le, Mertens.E₁Λ,weightedSum,Complex.real_smul]
    left
    ring
  rw [weighted_series s hs,h,regularPart,candidate_agrees (by linarith)]
  unfold f
  rw [he, show 1-s = -(s-1) by ring]
  field_simp
  ring

#print axioms log_deriv_identity
open D5.S3.Weil.Probability.AnalyticLogarithmicContinuation
open D5.S3.Weil.ZetaBridge.RightHalfStripRiemannReduction

-- Use the regularized zeta equation as in SignedPrimePrimitiveCriterion.
theorem strip_product {s : ℂ} (hs : s ≠ 1) :
    riemannZeta₁ s = (s-1)*riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]

theorem strip_equation (s : ℂ) (hs : 2 < s.re) :
    deriv riemannZeta₁ s = -regularPart s * riemannZeta₁ s := by
  have hn : s ≠ 1 := by intro h; simp [h] at hs
  have he : riemannZeta₁ =ᶠ[𝓝 s] (fun z => (z-1)*riemannZeta z) := by
    filter_upwards [compl_singleton_mem_nhds hn] with z hz
    exact strip_product hz
  have hd := ((hasDerivAt_id' s).sub_const (1:ℂ)).mul
    ((analyticAt_riemannZeta hn).differentiableAt.hasDerivAt)
  have hζ := riemannZeta_ne_zero_of_one_lt_re (show 1 < s.re by linarith)
  have h := log_deriv_identity s hs
  field_simp [hζ, sub_ne_zero.mpr hn] at h
  rw [he.deriv_eq, strip_product hn]
  change deriv ((fun z : ℂ => z-1) * riemannZeta) s = _
  rw [hd.deriv]
  linear_combination -h

theorem strip_nonzero (hw : controlled errorWindow) (ρ : ℂ) (hr : 1/2 < ρ.re) :
    riemannZeta₁ ρ ≠ 0 := by
  let H := {z : ℂ | 1/2 < z.re}
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hc : IsPreconnected H := (convex_halfSpace_re_gt (1/2)).isPreconnected
  have hz : AnalyticOnNhd ℂ riemannZeta₁ H :=
    fun s _ => differentiable_riemannZeta₁.analyticAt s
  have hg : AnalyticOnNhd ℂ (fun z => -regularPart z) H := by
    apply DifferentiableOn.analyticOnNhd _ ho
    exact (((differentiableOn_id.sub_const (1:ℂ)).mul (candidate_holomorphic hw)).sub_const
      (Real.eulerMascheroniConstant:ℂ)).neg
  have hb : riemannZeta₁ 3 ≠ 0 := by
    rw [strip_product (by norm_num : (3:ℂ) ≠ 1)]
    exact mul_ne_zero (by norm_num) (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have he : deriv riemannZeta₁ =ᶠ[𝓝 (3:ℂ)] (fun z => -regularPart z * riemannZeta₁ z) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (by norm_num : 2 < (3:ℂ).re))] with z hz'
    exact strip_equation z hz'
  exact (local_logarithmic_equation_zero_free ho hc hz hg
    (show (3:ℂ) ∈ H by unfold H; simp; norm_num) hb he).2 ρ hr

theorem readout_iff_rh (S : Finset ℕ) (k : ℕ → ℤ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      circular (threeScale (fun j => observed S blockBase j+256*(k j:ℝ)) n) ≤
        C*windowRate n) ↔ RiemannHypothesis := by
  refine ⟨fun h => ?_, fun rh => rh_implies_readout rh S k⟩
  have hw := (dyadic_criterion S k).mp h
  refine golden_right_half_strip_implies_rh (fun ρ hz hr hu => ?_)
  have hn : ρ ≠ 1 := by intro he; simp [he] at hu
  exact strip_nonzero hw ρ hr (by rw [strip_product hn,hz,mul_zero])

#print axioms strip_nonzero
#print axioms readout_iff_rh
#print axioms block_valid
#print axioms omit_cancel
#print axioms dyadic_criterion
#print axioms prime_criterion
#print axioms square_identity
#print axioms square_converges
end
end NativeWords
