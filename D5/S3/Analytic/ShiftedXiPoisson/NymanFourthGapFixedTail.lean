/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapFixedTail
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanFourthGapFixedTail
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Algebra.Ring.GeomSum]
   utility: none
   digest: Preserve weighted fourth-gap errors under finite subcritical tails and order shifts. -/

import Mathlib.Algebra.Ring.GeomSum
import D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralTransfer

/-! # Fixed subcritical tails at the inverse cutoff scale -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTail

open NymanFiniteGapMovingDepth
open NymanCriticalPairing (positiveRemainder_perm)
open NymanThreeGapSplitting (homogeneous_cons homogeneous_pair_le homogeneous_triple_le envelope rate)
open NymanTwoGapFixedTail (remainder_cons_sum)
open NymanFiniteScaleTail (tetrahedronAverage)
open NymanFourthGapSpectralTransfer (fourthGap_uniform_spectral_error)
open scoped BigOperators

local notation "P" => positiveRemainder
local notation "A" => tetrahedronAverage

private theorem rate_displacement (a : ℝ) {k : ℕ} (hk : 0 < k) :
    |rate a k - 1| ≤ (|a| * Real.exp |a|) / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : |a / (k : ℝ)| ≤ |a| := by
    rw [abs_div, abs_of_pos hkR]
    exact div_le_self (abs_nonneg _) hkOne
  let x : ℝ := a / k
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 1
  have h' : ‖(Real.exp x : ℂ) - 1‖ ≤ |x| * Real.exp |x| := by
    simpa [Finset.sum_range_succ, ← Complex.ofReal_exp] using h
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h'
  calc
    _ ≤ |a / (k : ℝ)| * Real.exp |a / (k : ℝ)| := h'
    _ ≤ |a / (k : ℝ)| * Real.exp |a| :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (abs_nonneg _)
    _ = _ := by rw [abs_div, abs_of_pos hkR]; ring

private theorem rate_spectral_bound (a : ℝ) {k : ℕ} (hk : 0 < k) (xs : List ℝ)
    (hx : ∀ t ∈ xs, 0 ≤ t) (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (1 + s) * P (rate a k :: xs) n s ≤ Real.exp |a| * P (rate a k :: xs) n 0 := by
  let x := rate a k
  let E := Real.exp |a|
  have hpos : ∀ t ∈ x :: xs, 0 ≤ t := by
    simpa [x, rate, Real.exp_nonneg] using hx
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hEx : 1 ≤ E * x := by
    change 1 ≤ Real.exp |a| * Real.exp (a / (k : ℝ))
    rw [← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have h := neg_abs_le (a / (k : ℝ))
    have hdiv : |a / (k : ℝ)| ≤ |a| := by
      rw [abs_div, abs_of_pos hkR]
      exact div_le_self (abs_nonneg _) hkOne
    linarith
  have hE : 1 ≤ E := by simp [E]
  have hden : 1 + s ≤ E * (1 + s * x) := by
    nlinarith [mul_le_mul_of_nonneg_left hEx hs]
  have heq := positiveRemainder_difference (x :: xs) hpos s hs n
  rw [positiveRemainder.eq_3] at heq
  have hle : (1 + s * x) * P (x :: xs) n s ≤ P (x :: xs) n 0 := by
    nlinarith [mul_nonneg hs (positiveRemainder_nonneg xs hx s hs (n + 1))]
  calc
    _ ≤ (E * (1 + s * x)) * P (x :: xs) n s :=
      mul_le_mul_of_nonneg_right hden (positiveRemainder_nonneg _ hpos s hs n)
    _ = E * ((1 + s * x) * P (x :: xs) n s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)

private theorem cutoff_homogeneous_cons {k n : ℕ} (hk : 0 < k) (hn : n ≤ k)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (xs : List ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hxs : ∀ m ≤ k, P xs m 0 ≤ M) :
    (1 + (k : ℝ) * (1 - r)) * P (r :: xs) n 0 ≤ 3 * (k : ℝ) * M := by
  let G : ℝ := ∑ j ∈ Finset.range (n + 1), r ^ j
  let W := 1 + (k : ℝ) * (1 - r)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hG : G ≤ (n : ℝ) + 1 := by
    calc
      G ≤ ∑ _j ∈ Finset.range (n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => pow_le_one₀ hr hr'
      _ = (n : ℝ) + 1 := by simp
  have hgeom : G * (1 - r) = 1 - r ^ (n + 1) := geom_sum_mul_neg r (n + 1)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (n : ℝ) ≤ k := by exact_mod_cast hn
  have hweight : W * G ≤ 3 * (k : ℝ) := by
    calc
      W * G = G + (k : ℝ) * (G * (1 - r)) := by dsimp [W]; ring
      _ ≤ ((n : ℝ) + 1) + (k : ℝ) * 1 :=
        add_le_add hG (mul_le_mul_of_nonneg_left
          (hgeom.trans_le (sub_le_self _ (pow_nonneg hr _))) (Nat.cast_nonneg k))
      _ ≤ _ := by linarith
  have hsum : P (r :: xs) n 0 ≤ G * M := by
    rw [homogeneous_cons]
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1), r ^ j * M :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hxs _ ((Nat.sub_le _ _).trans hn)) (pow_nonneg hr _)
      _ = G * M := by rw [Finset.sum_mul]
  calc
    _ ≤ W * (G * M) := mul_le_mul_of_nonneg_left hsum hW
    _ = (W * G) * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hweight hM

private theorem weighted_order_increment (α β γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k j : ℕ) (r s : ℝ), 0 < k → j < k →
      0 ≤ r → r ≤ 1 → 0 ≤ s →
      let B := [r, rate α k, rate β k, rate γ k]
      (1 + (k : ℝ) * (1 - r)) * (1 + s) *
        |P B (j + 1) s - P B j s| ≤ C * (k : ℝ) ^ 2 := by
  let M := envelope α β γ
  let Ea := Real.exp |α|
  let Eb := Real.exp |β|
  let D := |α| * Ea
  refine ⟨D * (Ea * (12 * M)) + Eb * (6 * M), by dsimp [D, Ea, Eb, M, envelope]; positivity, ?_⟩
  intro k j r s hk hj hr hr' hs
  let x := rate α k
  let y := rate β k
  let z := rate γ k
  let W := 1 + (k : ℝ) * (1 - r)
  let Q := W * (1 + s)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hM : 0 ≤ M := Real.exp_nonneg _
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hfour : ∀ t ∈ [r, x, y, z], 0 ≤ t := by simp [x, y, z, rate, hr, Real.exp_nonneg]
  have hthree : ∀ t ∈ [r, y, z], 0 ≤ t := by simp [y, z, rate, hr, Real.exp_nonneg]
  have hperm₄ (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      P [r, x, y, z] n t = P [x, r, y, z] n t :=
    positiveRemainder_perm (List.Perm.swap x r [y, z]) hfour t ht n
  have hperm₃ (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      P [r, y, z] n t = P [y, r, z] n t :=
    positiveRemainder_perm (List.Perm.swap y r [z]) hthree t ht n
  have hH₄ : W * P [r, x, y, z] j 0 ≤ 12 * M * (k : ℝ) ^ 3 := by
    calc
      _ ≤ 3 * (k : ℝ) * ((2 * (k : ℝ)) ^ 2 * M) := by
        refine cutoff_homogeneous_cons hk hj.le hr hr' [x, y, z] (by positivity) ?_
        intro n hn
        have hnR : (n : ℝ) ≤ k := by exact_mod_cast hn
        refine (homogeneous_triple_le α β γ hn).trans ?_
        gcongr
        linarith
      _ = _ := by ring
  have hH₃ : W * P [r, y, z] (j + 1) 0 ≤ 6 * M * (k : ℝ) ^ 2 := by
    calc
      _ ≤ 3 * (k : ℝ) * ((2 * (k : ℝ)) * M) := by
        refine cutoff_homogeneous_cons hk (Nat.succ_le_of_lt hj) hr hr' [y, z] (by positivity) ?_
        intro n hn
        have hnR : (n : ℝ) ≤ k := by exact_mod_cast hn
        have h := homogeneous_pair_le β γ α hn
        have he : envelope β γ α = M := by simp [M, envelope, max_comm, max_left_comm]
        rw [he] at h
        exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hM)
      _ = _ := by ring
  have hS₄ : (1 + s) * P [r, x, y, z] j s ≤ Ea * P [r, x, y, z] j 0 := by
    rw [hperm₄ j s hs, hperm₄ j 0 le_rfl]
    exact rate_spectral_bound α hk _ hthree j s hs
  have hS₃ : (1 + s) * P [r, y, z] (j + 1) s ≤ Eb * P [r, y, z] (j + 1) 0 := by
    rw [hperm₃ (j + 1) s hs, hperm₃ (j + 1) 0 le_rfl]
    exact rate_spectral_bound β hk _ (by simp [z, rate, hr, Real.exp_nonneg]) _ s hs
  have h₄ : Q * P [r, x, y, z] j s ≤ (Ea * (12 * M)) * (k : ℝ) ^ 3 := by
    calc
      _ ≤ W * (Ea * P [r, x, y, z] j 0) := by
        rw [show Q * P [r, x, y, z] j s = W * ((1 + s) * P [r, x, y, z] j s) by
          dsimp [Q]; ring]
        exact mul_le_mul_of_nonneg_left hS₄ hW
      _ = Ea * (W * P [r, x, y, z] j 0) := by ring
      _ ≤ Ea * (12 * M * (k : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hH₄ (by positivity)
      _ = _ := by ring
  have h₃ : Q * P [r, y, z] (j + 1) s ≤ (Eb * (6 * M)) * (k : ℝ) ^ 2 := by
    calc
      _ ≤ W * (Eb * P [r, y, z] (j + 1) 0) := by
        rw [show Q * P [r, y, z] (j + 1) s = W * ((1 + s) * P [r, y, z] (j + 1) s) by
          dsimp [Q]; ring]
        exact mul_le_mul_of_nonneg_left hS₃ hW
      _ = Eb * (W * P [r, y, z] (j + 1) 0) := by ring
      _ ≤ Eb * (6 * M * (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hH₃ (by positivity)
      _ = _ := by ring
  have hid : P [r, x, y, z] (j + 1) s - P [r, x, y, z] j s =
      (x - 1) * P [r, x, y, z] j s + P [r, y, z] (j + 1) s := by
    rw [hperm₄ (j + 1) s hs, positiveRemainder.eq_3, ← hperm₄ j s hs]
    ring
  have hp₄ := positiveRemainder_nonneg _ hfour s hs j
  have hp₃ := positiveRemainder_nonneg _ hthree s hs (j + 1)
  change Q * |P [r, x, y, z] (j + 1) s - P [r, x, y, z] j s| ≤ _
  rw [hid]
  calc
    _ ≤ Q * (|(x - 1) * P [r, x, y, z] j s| + |P [r, y, z] (j + 1) s|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hQ
    _ = |x - 1| * (Q * P [r, x, y, z] j s) + Q * P [r, y, z] (j + 1) s := by
      rw [abs_mul, abs_of_nonneg hp₄, abs_of_nonneg hp₃]
      ring
    _ ≤ (D / k) * ((Ea * (12 * M)) * (k : ℝ) ^ 3) + (Eb * (6 * M)) * (k : ℝ) ^ 2 :=
      add_le_add (mul_le_mul (rate_displacement α hk) h₄ (mul_nonneg hQ hp₄) (by positivity)) h₃
    _ = _ := by field_simp

/-- Propagate the order-zero boundary error with an affine bound in the shift. -/
private theorem affine_convolution {t E S K T : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hE : 0 ≤ E) (hS : 0 ≤ S) (hK : 0 ≤ K) {k : ℕ} {f g : ℕ → ℝ}
    (hg₀ : 0 ≤ g 0) (hgf : g 0 ≤ f 0) (hf₀ : f 0 ≤ S * K)
    (hrec : ∀ n, g (n + 1) = f (n + 1) + t * g n)
    (hf : ∀ n ≤ k, |f n - T| ≤ E * (1 + ((k - n : ℕ) : ℝ)) * K) :
    ∀ n ≤ k, |g n - T / (1 - t)| ≤
      ((E + S) / (1 - t) ^ 2) * (1 + ((k - n : ℕ) : ℝ)) * K := by
  let d := 1 - t
  let C := (E + S) / d ^ 2
  have hd : 0 < d := sub_pos.mpr ht'
  have hd₁ : d ≤ 1 := sub_le_self _ ht
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCd : C * d ^ 2 = E + S := by dsimp [C]; field_simp
  have hCd' : C * d = (E + S) / d := by
    apply (eq_div_iff hd.ne').2
    linear_combination hCd
  have hf₀' : 0 ≤ f 0 := hg₀.trans hgf
  have hterm : |g 0 - f 0 / d| ≤ S * K / d := by
    have hle : f 0 ≤ f 0 / d := (le_div_iff₀ hd).2 (by nlinarith)
    rw [abs_of_nonpos (sub_nonpos.mpr (hgf.trans hle))]
    linarith [(div_le_div_of_nonneg_right hf₀ hd.le)]
  have hbounds (n : ℕ) (hn : n ≤ k) :
      |g n - T / d| ≤ C * (1 + d * ((k - n : ℕ) : ℝ)) * K := by
    induction n with
    | zero =>
      have hbase := hf 0 (Nat.zero_le k)
      simp only [Nat.sub_zero] at hbase ⊢
      have hidentity : g 0 - T / d = (g 0 - f 0 / d) + (f 0 - T) / d := by ring
      rw [hidentity]
      calc
        _ ≤ |g 0 - f 0 / d| + |(f 0 - T) / d| := abs_add_le _ _
        _ ≤ S * K / d + (E * (1 + (k : ℝ)) * K) / d := by
          rw [abs_div, abs_of_pos hd]
          exact add_le_add hterm (div_le_div_of_nonneg_right hbase hd.le)
        _ ≤ ((E + S) / d) * (1 + (k : ℝ)) * K := by
          rw [← add_div, show ((E + S) / d) * (1 + (k : ℝ)) * K =
            ((E + S) * (1 + (k : ℝ)) * K) / d by ring]
          apply div_le_div_of_nonneg_right _ hd.le
          nlinarith [mul_nonneg (mul_nonneg hS (Nat.cast_nonneg k)) hK]
        _ ≤ _ := by
          rw [← hCd']
          have hmul : C * d ≤ C := mul_le_of_le_one_right hC hd₁
          apply mul_le_mul_of_nonneg_right _ hK
          nlinarith
    | succ n ih =>
      have hsub : ((k - n : ℕ) : ℝ) = ((k - (n + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show k - n = k - (n + 1) + 1 by omega)
      let l : ℝ := (k - (n + 1) : ℕ)
      have hl : 0 ≤ l := Nat.cast_nonneg _
      have hrec' : g (n + 1) - T / d = (f (n + 1) - T) + t * (g n - T / d) := by
        rw [hrec]
        dsimp [d]
        field_simp
        ring
      have hEq : C * (1 + d * l) - t * (C * (1 + d * (l + 1))) =
          (E + S) * (1 + l) := by
        rw [← hCd]
        dsimp [d]
        ring
      have hbudget : E * (1 + l) + t * (C * (1 + d * (l + 1))) ≤ C * (1 + d * l) := by
        linarith [mul_nonneg hS (show 0 ≤ 1 + l by positivity)]
      rw [hrec']
      calc
        _ ≤ |f (n + 1) - T| + t * |g n - T / d| := by
          simpa only [abs_mul, abs_of_nonneg ht] using
            abs_add_le (f (n + 1) - T) (t * (g n - T / d))
        _ ≤ E * (1 + l) * K + t * (C * (1 + d * (l + 1)) * K) := by
          apply add_le_add (hf _ hn)
          apply mul_le_mul_of_nonneg_left _ ht
          rw [← hsub]
          exact ih (by omega)
        _ = (E * (1 + l) + t * (C * (1 + d * (l + 1)))) * K := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbudget hK
  intro n hn
  refine (hbounds n hn).trans ?_
  have hcast : 0 ≤ ((k - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hdle : d * ((k - n : ℕ) : ℝ) ≤ ((k - n : ℕ) : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right hd₁ hcast
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hdle 1) hC) hK

private theorem zero_tail_bound (a b c : ℝ) (L : List ℝ)
    (hL : ∀ t ∈ L, 0 ≤ t) {k : ℕ} (hk : 0 < k) {r s : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) :
    (1 + (k : ℝ) * (1 - r)) * (1 + s) *
      P (L ++ [r, rate a k, rate b k, rate c k]) 0 s ≤
      (2 * Real.exp |a|) * (k : ℝ) ^ 2 := by
  let W := 1 + (k : ℝ) * (1 - r)
  let B := [r, rate a k, rate b k, rate c k]
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hWB : W ≤ 2 * (k : ℝ) ^ 2 := by
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h := mul_nonneg (show 0 ≤ (k : ℝ) by positivity) hr
    dsimp [W]
    nlinarith
  have hB : ∀ t ∈ B, 0 ≤ t := by simp [B, rate, hr, Real.exp_nonneg]
  have hbase : (1 + s) * P B 0 s ≤ Real.exp |a| := by
    rw [show P B 0 s = P [rate a k, r, rate b k, rate c k] 0 s from
      positiveRemainder_perm (List.Perm.swap (rate a k) r [rate b k, rate c k]) hB s hs 0]
    have h := rate_spectral_bound a hk [r, rate b k, rate c k]
      (by simp [rate, hr, Real.exp_nonneg]) 0 s hs
    simpa [positiveRemainder.eq_1, reciprocalProduct] using h
  have htail : P (L ++ B) 0 s ≤ P B 0 s := by
    induction L with
    | nil => simp
    | cons t L ih =>
      have ht := hL t (List.mem_cons_self ..)
      have hrest : ∀ u ∈ L, 0 ≤ u := fun u hu => hL u (List.mem_cons_of_mem _ hu)
      simp only [List.cons_append]
      have hEq : P (t :: (L ++ B)) 0 s = (1 + s * t)⁻¹ * P (L ++ B) 0 s := by
        rw [positiveRemainder.eq_1, positiveRemainder.eq_1]
        rfl
      rw [hEq]
      have hInv : (1 + s * t)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        linarith [mul_nonneg hs ht]
      have hp := positiveRemainder_nonneg (L ++ B)
        (by simpa [List.mem_append, or_imp, forall_and] using And.intro hrest hB) s hs 0
      exact (mul_le_of_le_one_left hp hInv).trans (ih hrest)
  change W * (1 + s) * P (L ++ B) 0 s ≤ _
  calc
    _ ≤ W * (1 + s) * P B 0 s :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = W * ((1 + s) * P B 0 s) := by ring
    _ ≤ W * Real.exp |a| := mul_le_mul_of_nonneg_left hbase hW
    _ ≤ (2 * (k : ℝ) ^ 2) * Real.exp |a| := mul_le_mul_of_nonneg_right hWB (Real.exp_nonneg _)
    _ = _ := by ring

private theorem backwards_error {k : ℕ} {f : ℕ → ℝ} {T C D : ℝ}
    (hbase : |f k - T| ≤ C) (hstep : ∀ j < k, |f (j + 1) - f j| ≤ D) :
    ∀ n ≤ k, |f n - T| ≤ C + ((k - n : ℕ) : ℝ) * D := by
  have hshift (i : ℕ) (hi : i ≤ k) :
      |f (k - i) - T| ≤ C + (i : ℝ) * D := by
    induction i with
    | zero => simpa using hbase
    | succ i ih =>
      have hj : k - (i + 1) < k := by omega
      have heq : k - (i + 1) + 1 = k - i := by omega
      have hs := hstep (k - (i + 1)) hj
      rw [heq, abs_sub_comm] at hs
      calc
        _ ≤ |f (k - (i + 1)) - f (k - i)| + |f (k - i) - T| := abs_sub_le _ _ _
        _ ≤ D + (C + (i : ℝ) * D) := add_le_add hs (ih (by omega))
        _ = _ := by push_cast; ring
  intro n hn
  simpa [Nat.sub_sub_self hn] using hshift (k - n) (Nat.sub_le _ _)

private theorem scaled_approximation (a b c : ℝ) (L : List ℝ)
    (hL : ∀ t ∈ L, 0 ≤ t ∧ t < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ) (r s : ℝ), 0 < k → n ≤ k →
      0 ≤ r → r ≤ 1 → 0 ≤ s →
      let W := 1 + (k : ℝ) * (1 - r)
      let B := [r, rate a k, rate b k, rate c k]
      let V := A a b c (-((k : ℝ) * (1 - r))) / 6
      |W * (1 + s) * P (L ++ B) n s -
        W * (k : ℝ)^3 * (V * (L.map fun t => (1 - t)⁻¹).prod)| ≤
          C * (1 + ((k - n : ℕ) : ℝ)) * (k : ℝ)^2 := by
  induction L with
  | nil =>
    obtain ⟨C, hC, hbase⟩ := fourthGap_uniform_spectral_error a b c
    obtain ⟨D, hD, hstep⟩ := weighted_order_increment a b c
    refine ⟨C + D, add_nonneg hC hD, ?_⟩
    intro k n r s hk hn hr hr' hs
    simp only [List.nil_append, List.map_nil, List.prod_nil, mul_one]
    let B := [r, rate a k, rate b k, rate c k]
    let W := 1 + (k : ℝ) * (1 - r)
    let K := (k : ℝ)
    let V := A a b c (-(K * (1 - r))) / 6
    let f : ℕ → ℝ := fun m => W * (1 + s) * P B m s
    let T := W * K^3 * V
    have hK : 0 < K := by
      change (0 : ℝ) < (k : ℝ)
      exact_mod_cast hk
    have hW : 0 ≤ W := by dsimp [W]; positivity
    have hf : |f k - T| ≤ C * K^2 := by
      have h := hbase k r s hk hr hr' hs
      change W * |(1 + s) * (P B k s / K^3) - V| ≤ C / K at h
      have he : f k - T = (W * K^3) * ((1 + s) * (P B k s / K^3) - V) := by
        dsimp [f, T]
        field_simp
      rw [he, abs_mul, abs_of_nonneg (mul_nonneg hW (by positivity))]
      calc
        _ = (W * |(1 + s) * (P B k s / K^3) - V|) * K^3 := by ring
        _ ≤ (C / K) * K^3 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = C * K^2 := by field_simp
    have hd (j : ℕ) (hj : j < k) : |f (j + 1) - f j| ≤ D * K^2 := by
      have h := hstep k j r s hk hj hr hr' hs
      simpa only [f, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hW (by positivity : 0 ≤ 1 + s))]
        using h
    change |f n - T| ≤ _
    have he : 0 ≤ ((k - n : ℕ) : ℝ) := Nat.cast_nonneg _
    refine (backwards_error hf hd n hn).trans ?_
    nlinarith [mul_nonneg hD (sq_nonneg K), mul_nonneg (mul_nonneg hC he) (sq_nonneg K)]
  | cons t L ih =>
    have ht := hL t (List.mem_cons_self ..)
    have ht₀ : 0 ≤ t := ht.1
    have hrest : ∀ u ∈ L, 0 ≤ u ∧ u < 1 := fun u hu => hL u (List.mem_cons_of_mem _ hu)
    obtain ⟨C, hC, hbound⟩ := ih hrest
    let S := 2 * Real.exp |a|
    have hS : 0 ≤ S := by dsimp [S]; positivity
    refine ⟨(C + S) / (1 - t)^2, by positivity, ?_⟩
    intro k n r s hk hn hr hr' hs
    let B := [r, rate a k, rate b k, rate c k]
    let W := 1 + (k : ℝ) * (1 - r)
    let Q := W * (1 + s)
    let T := W * (k : ℝ)^3 * (A a b c (-((k : ℝ) * (1 - r))) / 6 *
      (L.map fun u => (1 - u)⁻¹).prod)
    let f := fun m => Q * P (L ++ B) m s
    let g := fun m => Q * P (t :: (L ++ B)) m s
    have hQ : 0 ≤ Q := by dsimp [Q, W]; positivity
    have hLB : ∀ u ∈ L ++ B, 0 ≤ u := by
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hrest u hu).1
      · have hB : ∀ v ∈ B, 0 ≤ v := by simp [B, rate, hr, Real.exp_nonneg]
        exact hB u hu
    have hg₀ : 0 ≤ g 0 := mul_nonneg hQ
      (positiveRemainder_nonneg _ (by simpa using And.intro ht.1 hLB) s hs 0)
    have hgf : g 0 ≤ f 0 := by
      have hEq : P (t :: (L ++ B)) 0 s = (1 + s * t)⁻¹ * P (L ++ B) 0 s := by
        rw [positiveRemainder.eq_1, positiveRemainder.eq_1]
        rfl
      have hInv : (1 + s * t)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        linarith [mul_nonneg hs ht.1]
      exact mul_le_mul_of_nonneg_left
        (hEq ▸ mul_le_of_le_one_left (positiveRemainder_nonneg _ hLB s hs 0) hInv) hQ
    have hrec (m : ℕ) : g (m + 1) = f (m + 1) + t * g m := by
      dsimp [g, f]
      rw [positiveRemainder.eq_3]
      ring
    have hj := affine_convolution ht.1 ht.2 hC hS (sq_nonneg (k : ℝ)) hg₀ hgf
      (zero_tail_bound a b c L (fun u hu => (hrest u hu).1) hk hr hr' hs) hrec
      (fun m hm => hbound k m r s hk hm hr hr' hs) n hn
    have hT : T / (1 - t) =
      W * (k : ℝ)^3 * (A a b c (-((k : ℝ) * (1 - r))) / 6 *
        ((t :: L).map fun u => (1 - u)⁻¹).prod) := by
      simp only [T, List.map_cons, List.prod_cons, div_eq_mul_inv]
      ring
    change |g n - T / (1 - t)| ≤ _ at hj
    rw [hT] at hj
    simpa only [g, Q, W, B, S, List.cons_append] using hj

/-- The spectral and fourth-gap weights persist after adding a fixed tail below one. -/
theorem fourthGap_uniform_fixedTail_error (a b c : ℝ) (L : List ℝ)
    (hL : ∀ t ∈ L, 0 ≤ t ∧ t < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k i : ℕ) (r s : ℝ), 0 < k → i ≤ k →
      0 ≤ r → r ≤ 1 → 0 ≤ s →
      let lam := (k : ℝ) * (1 - r)
      (1 + lam) * |(1 + s) * P (L ++ [r, rate a k, rate b k, rate c k]) (k - i) s / (k : ℝ) ^ 3 -
        A a b c (-lam) * (L.map fun t => (1 - t)⁻¹).prod / 6| ≤ C * (1 + (i : ℝ)) / k := by
  obtain ⟨C, hC, h⟩ := scaled_approximation a b c L hL
  refine ⟨C, hC, ?_⟩
  intro k i r s hk hi hr hr' hs
  let W := 1 + (k : ℝ) * (1 - r)
  let B := [r, rate a k, rate b k, rate c k]
  let K := (k : ℝ)
  let T := A a b c (-(K * (1 - r))) * (L.map fun t => (1 - t)⁻¹).prod / 6
  let F := (1 + s) * P (L ++ B) (k - i) s
  have hK : 0 < K := by
    change (0 : ℝ) < (k : ℝ)
    exact_mod_cast hk
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hbound := h k (k - i) r s hk (Nat.sub_le _ _) hr hr' hs
  dsimp only at hbound
  rw [Nat.sub_sub_self hi] at hbound
  have hcoeff : A a b c (-(K * (1 - r))) / 6 * (L.map fun t => (1 - t)⁻¹).prod = T := by
    dsimp [T]; ring
  change |W * (1 + s) * P (L ++ B) (k - i) s -
    W * K^3 * (A a b c (-(K * (1 - r))) / 6 * (L.map fun t => (1 - t)⁻¹).prod)| ≤
      C * (1 + (i : ℝ)) * K^2 at hbound
  rw [hcoeff] at hbound
  change W * |F / K^3 - T| ≤ C * (1 + (i : ℝ)) / K
  have he : W * (1 + s) * P (L ++ B) (k - i) s - W * K^3 * T =
    (W * K^3) * (F / K^3 - T) := by
    dsimp [F]
    field_simp
  rw [he, abs_mul, abs_of_nonneg (mul_nonneg hW (by positivity))] at hbound
  apply (le_div_iff₀ hK).2
  have hEq : (W * K^3) * |F / K^3 - T| = (W * |F / K^3 - T| * K) * K^2 := by ring
  rw [hEq] at hbound
  exact le_of_mul_le_mul_right hbound (by positivity)

end D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTail
