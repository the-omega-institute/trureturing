/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Paper/Fan
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Paper/Fan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Paper.Fan. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Fan.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import D5.S3.Combinatorics.AlgebraicComplexity.Paper.FanEstimates

set_option autoImplicit false

namespace Paper

open Finset Filter Topology Nc.Price Cat FanPts

variable {K : Type} [Field K] {Y : Type} {w : Y → Y → ℝ}

/-! ### The sequence of fans and its seminorm

Above, fanDist, fanLen and fanPot belong to one fan, for one n. From here on d n is a fan for every n, and fanW (fanWs on one
sheet), fanL and fanP are the corresponding sequences: the paper's W = (W_n), L = (L_i), and the distances from x and v. -/

section Claims

variable {x : Bool → Y} {m z : Y} {D : ℝ} {T : ℕ} {d : ℕ → FanPts Y → FanPts Y → ℝ}

/-- The sequence W = (W_n) of the fans d n. (The window for n = 0 is empty; there the fan for n = 1 is used.) -/
def fanW (d : ℕ → FanPts Y → FanPts Y → ℝ) (T n : ℕ) : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ :=
  fanDist (d n) T (max n 1)

/-- W on each sheet. -/
def fanWs (d : ℕ → FanPts Y → FanPts Y → ℝ) (T n : ℕ) (b : Bool) (P P' : ℤ × ℤ) : ℝ := fanW d T n (b, P) (b, P')

/-- The sequence L = (L_i). -/
def fanL (d : ℕ → FanPts Y → FanPts Y → ℝ) (z : Y) (n : ℕ) (b : Bool) (i : ℤ) : ℝ := fanLen (d n) z (max n 1) b i

/-- The distances from x, respectively v. -/
def fanP (d : ℕ → FanPts Y → FanPts Y → ℝ) (x : Bool → Y) (T n : ℕ) (b : Bool) (P : ℤ × ℤ) : ℝ :=
  fanPot (d n) x T (max n 1) b P

/-- "Let Λ₂ = E L², over both sheets". -/
noncomputable def fanΛ₂ (d : ℕ → FanPts Y → FanPts Y → ℝ) (z : Y) : ℝ :=
  mean ((fun n b i _ => fanL d z n b i : Fn) * (fun n b i _ => fanL d z n b i : Fn))

theorem fanW_price (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (n : ℕ) : IsPrice K (fanW d T n) :=
  (hd n).fanDist_price

/-- "As L_i ≤ D + |zm|, we may take Λ = 2D + |zm|." -/
theorem thm_cn_lipschitz (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 0 < T) (n : ℕ) (b : Bool)
    (P g : ℤ × ℤ) : fanW d T n (b, P) (b, P + g) ≤ (2 * D + w z m) * (|(g.1 : ℝ)| + |(g.2 : ℝ)|) :=
  (hd n).lipschitz hT (max_one_pos n) b P g

theorem fanWs_lip (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 0 < T) :
    Lip (fanWs d T) (2 * D + w z m) :=
  lem_means_lip (fanW_price hd) (thm_cn_lipschitz hd hT)

theorem fan_w_nonneg (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (a b : Y) : 0 ≤ w a b := by
  rw [← (hd 0).old]
  exact (hd 0).price.nonneg _ _

theorem fan_D_nonneg (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) : 0 ≤ D := (hd 0).D_nonneg (max_one_pos 0)

theorem fanP_sub_le (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (n : ℕ) (b : Bool) (P P' : ℤ × ℤ) :
    (n : ℝ) ^ 2 * (fanP d x T n b P - fanP d x T n b P') ≤ fanWs d T n b P P' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : 0 ≤ fanWs d T 0 b P P' := (fanW_price hd 0).nonneg (b, P) (b, P')
    simpa using h0
  · have : ((max n 1 : ℕ) : ℝ) ^ 2 * (fanP d x T n b P - fanP d x T n b P') ≤ fanWs d T n b P P' :=
      (hd n).fanPot_sub_le b P P'
    rwa [max_eq_left hn] at this

theorem fanL_step (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (n : ℕ) (b : Bool) (i : ℤ) :
    |(n : ℝ) ^ 2 * (fanL d z n b (i + 1) - fanL d z n b i)| ≤ D := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using fan_D_nonneg hd
  · have : |((max n 1 : ℕ) : ℝ) ^ 2 * (fanL d z n b (i + 1) - fanL d z n b i)| ≤ D :=
      (hd n).fanLen_step (max_one_pos n) b i
    rwa [max_eq_left hn] at this

theorem fanL_nonneg (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (n : ℕ) (b : Bool) (i : ℤ) :
    0 ≤ fanL d z n b i := (hd n).fanLen_nonneg b i

theorem fanL_le (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (n : ℕ) (b : Bool) (i : ℤ) :
    fanL d z n b i ≤ D + w z m := (hd n).fanLen_le (max_one_pos n) b i

theorem fanL_bd (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) : Bd fun n b i _ => fanL d z n b i := by
  refine ⟨D + w z m, fun n b i k => ?_⟩
  rw [abs_of_nonneg (fanL_nonneg hd n b i)]
  exact fanL_le hd n b i

/-- "… so Λ₂ ≤ (D + |zm|)²". -/
theorem thm_cn_Λ₂_le (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) : fanΛ₂ d z ≤ (D + w z m) ^ 2 := by
  have h1 := mean_le ((fanL_bd hd).mul (fanL_bd hd)) (Bd.const ((D + w z m) ^ 2)) (fun n b i k => by
    simp only [Pi.mul_apply]
    rw [sq]
    exact mul_self_le_mul_self (fanL_nonneg hd n b i) (fanL_le hd n b i))
  rwa [mean_const] at h1

/-- **Claim (i)** of the proof of Theorem thm:cn: "N(1,0) ≥ D". -/
theorem thm_cn_i (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 2 ≤ T)
    (hxx : w (x true) (x false) = 2 * D) : D ≤ meanNorm (fanW d T) (1, 0) := by
  have hT0 : 0 < T := by omega
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT0
  have H := fanWs_lip hd hT0
  have hX : Bd fun n b i k => (n : ℝ) ^ 2 * (fanP d x T n b (i + 1, k) - fanP d x T n b (i, k)) := by
    refine ⟨2 * D + w z m, fun n b i k => ?_⟩
    have h1 := H.lip n b (i, k) (1, 0)
    rw [prod_add_mk] at h1
    simp only [Int.cast_one, abs_one, Int.cast_zero, abs_zero, add_zero, mul_one] at h1
    have h2 := fanP_sub_le hd n b (i + 1, k) (i, k)
    have h3 := fanP_sub_le hd n b (i, k) (i + 1, k)
    rw [H.symm] at h2
    rw [abs_le]
    constructor <;> linarith
  have h1 : Tendsto (fun n : ℕ => 2 * D - 2 * (w z (x true) + w z (x false)) / T * (1 / (n : ℝ)))
      atTop (𝓝 (2 * D - 2 * (w z (x true) + w z (x false)) / T * 0)) :=
    (tendsto_one_div_atTop_nhds_zero_nat.const_mul _).const_sub _
  rw [mul_zero, sub_zero] at h1
  have h2 := le_mean_tele (F := fun n b i k => fanP d x T n b (i, k)) hX h1 (by
    filter_upwards [eventually_large hT 0] with n hnn k hk
    obtain ⟨e, hn1, -, hn2, -⟩ := hnn
    have g1 : w (x true) (x false) ≤ fanP d x T n true (((max n 1 : ℕ) : ℤ) ^ 2, k)
        + fanP d x T n false (((max n 1 : ℕ) : ℤ) ^ 2, k) := (hd n).fanPot_last (k : ℤ)
    have g2 : _ → _ → fanP d x T n true (0, k) ≤ _ := (hd n).fanPot_zero true (k : ℤ)
    have g3 : _ → _ → fanP d x T n false (0, k) ≤ _ := (hd n).fanPot_zero false (k : ℤ)
    rw [e] at g1 g2 g3
    have k2 : (k : ℤ) + n ≤ n ^ 2 * T := by
      have : k + n ≤ n ^ 2 * T := by omega
      exact_mod_cast this
    have g2 := g2 (by positivity) k2
    have g3 := g3 (by positivity) k2
    rw [Fintype.sum_bool]
    push_cast at g1 g2 g3 ⊢
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    have g4 : ((k : ℝ) + n) / (n ^ 2 * T) ≤ 2 / T * (1 / n) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ T by positivity) (show (0 : ℝ) ≤ n by positivity)]
    have w1 := mul_le_mul_of_nonneg_right g4 (fan_w_nonneg hd z (x true))
    have w2 := mul_le_mul_of_nonneg_right g4 (fan_w_nonneg hd z (x false))
    have e2 : 2 * (w z (x true) + w z (x false)) / T * (1 / (n : ℝ)) =
        2 / T * (1 / n) * w z (x true) + 2 / T * (1 / n) * w z (x false) := by ring
    rw [e2]
    linarith)
  apply le_meanNorm
  intro S hS
  obtain ⟨h3, h4⟩ := mean_steps (F := fun n b i k => fanP d x T n b (i, k)) hX S
  have h5 : mean (fun n b i k => (n : ℝ) ^ 2 * (fanP d x T n b (i + S, k) - fanP d x T n b (i, k))) ≤
      mean (df (fanWs d T) 0 (S • (1, 0))) := by
    apply mean_le h3 (H.bd _ _)
    intro n b i k
    have h6 := fanP_sub_le hd n b (i + S, k) (i, k)
    rw [H.symm] at h6
    simpa [df, prod_add_mk] using h6
  have h6 := mean_le_nm (H.bd 0 (S • (1, 0)))
  have h7 : (S : ℝ) * D ≤
      S * mean (fun n b i k => (n : ℝ) ^ 2 * (fanP d x T n b (i + 1, k) - fanP d x T n b (i, k))) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg S)
    linarith
  rw [mul_comm]
  exact (h7.trans (h4.symm.le.trans h5)).trans h6

/-- **Claim (ii)** of the proof of Theorem thm:cn: "N(1,−1)² ≤ D²(1 − θ + θ²)". -/
theorem thm_cn_ii (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 2 ≤ T) :
    meanNorm (fanW d T) (1, -1) ^ 2 ≤ D ^ 2 * (1 - 1 / T + (1 / T : ℝ) ^ 2) := by
  have hT0 : 0 < T := by omega
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT0
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hD0 := fan_D_nonneg hd
  have H := fanWs_lip hd hT0
  set θ : ℝ := 1 / T with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hT']
    linarith
  have hpos : ∀ n b i k, 0 ≤ 1 - θ * place n b i k := by
    intro n b i k
    have h1 := place_nonneg n b i k
    have h2 := place_le_one n b i k
    nlinarith
  have hg : Bd fun n b i k => D * (1 - θ * place n b i k) := by
    refine ⟨D, fun n b i k => ?_⟩
    rw [abs_of_nonneg (mul_nonneg hD0 (hpos n b i k))]
    have := mul_nonneg hθ0.le (place_nonneg n b i k)
    nlinarith
  have h1 : meanLength (fanW d T) (1, -1) ≤ nm fun n b i k => D * (1 - θ * place n b i k) := by
    apply nm_mono (H.bd _ _) hg (fun n b i k => H.nonneg _ _ _ _)
    filter_upwards [eventually_large hT 0] with n hnn b i hi k hk
    obtain ⟨e, hn1, -, hn2, -⟩ := hnn
    have g : _ → _ → fanWs d T n b (i, k) (i + 1, k - 1) ≤ _ := (hd n).step_ii hT0 (max_one_pos n) b i k
    rw [e] at g
    have k1 : (i : ℤ) + k + n ≤ n ^ 2 * T := by
      have : i + k + n ≤ n ^ 2 * T := by omega
      exact_mod_cast this
    have g := g (by positivity) k1
    push_cast at g
    have h2 : df (fanWs d T) 0 (1, -1) n b i k = fanWs d T n b (i, k) (i + 1, k - 1) := by
      simp [df, sub_eq_add_neg]
    rw [h2]
    refine g.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hD0
    have h3 : place n b i k = (i : ℝ) / n ^ 2 := by
      rw [place, cl_cast (Int.natCast_nonneg i) (by exact_mod_cast hi.le)]
      push_cast
      rfl
    have h4 : θ * ((i : ℝ) / n ^ 2) = i / (n ^ 2 * T) := by rw [hθ]; field_simp
    rw [h3, h4]
    have h5 : (i : ℝ) / (n ^ 2 * T) ≤ (i + k + n) / (n ^ 2 * T) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    linarith
  have h2 : nm (fun n b i k => D * (1 - θ * place n b i k)) ^ 2 ≤ D ^ 2 * (1 - θ + θ ^ 2) := by
    rw [nm_sq hg]
    have h3 : mean ((fun n b i k => D * (1 - θ * place n b i k)) *
        fun n b i k => D * (1 - θ * place n b i k)) ≤
        mean ((fun _ _ _ _ => D ^ 2 * (1 + θ ^ 2)) + (-(2 * θ * D ^ 2)) • place) := by
      apply mean_le (hg.mul hg) ((Bd.const _).add (bd_place.smul _))
      intro n b i k
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := place_nonneg n b i k
      have h2 := place_le_one n b i k
      have h4 : θ ^ 2 * D ^ 2 * place n b i k ^ 2 ≤ θ ^ 2 * D ^ 2 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      nlinarith
    rw [mean_add (Bd.const _) (bd_place.smul _), mean_const, mean_smul bd_place, mean_place] at h3
    linarith
  have h3 := (meanNorm_le_meanLength (fanW d T) (1, -1)).trans h1
  exact (pow_le_pow_left₀ (meanNorm_nonneg _ _) h3 2).trans h2

/-- **Claim (iii)** of the proof of Theorem thm:cn: "N(0,1)² ≤ θ²Λ₂". -/
theorem thm_cn_iii (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 2 ≤ T) :
    meanNorm (fanW d T) (0, 1) ^ 2 ≤ (1 / T : ℝ) ^ 2 * fanΛ₂ d z := by
  have hT0 : 0 < T := by omega
  have H := fanWs_lip hd hT0
  have hLf := fanL_bd hd
  set θ : ℝ := 1 / T with hθ
  have h1 : meanLength (fanW d T) (0, 1) ≤ nm (θ • (fun n b i _ => fanL d z n b i : Fn)) := by
    apply nm_mono (H.bd _ _) (hLf.smul θ) (fun n b i k => H.nonneg _ _ _ _)
    filter_upwards [eventually_large hT 1] with n hnn b i hi k hk
    obtain ⟨e, hn1, hn3, hn2, -⟩ := hnn
    have g : _ → _ → fanWs d T n b (i, k) (i, k + 1) ≤ fanL d z n b i / T :=
      (hd n).step_iii (max_one_pos n) b i k
    rw [e] at g
    have k1 : (i : ℤ) + k + 1 + n ≤ n ^ 2 * T := by
      have : i + k + 1 + n ≤ n ^ 2 * T := by omega
      exact_mod_cast this
    have g := g (by positivity) k1
    have h2 : df (fanWs d T) 0 (0, 1) n b i k = fanWs d T n b (i, k) (i, k + 1) := by simp [df]
    rw [h2]
    refine g.trans (le_of_eq ?_)
    simp only [Pi.smul_apply, smul_eq_mul, hθ]
    ring
  have h2 : nm (θ • (fun n b i _ => fanL d z n b i : Fn)) ^ 2 = θ ^ 2 * fanΛ₂ d z := by
    rw [nm_sq (hLf.smul θ)]
    have : (θ • (fun n b i _ => fanL d z n b i : Fn) : Fn) * (θ • (fun n b i _ => fanL d z n b i : Fn)) =
        (θ ^ 2) • ((fun n b i _ => fanL d z n b i : Fn) * (fun n b i _ => fanL d z n b i : Fn)) := by
      funext n b i k
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, mean_smul (hLf.mul hLf), fanΛ₂]
  rw [← h2]
  exact pow_le_pow_left₀ (meanNorm_nonneg _ _) ((meanNorm_le_meanLength _ _).trans h1) 2

/-- "n²|L′² − L²| ≤ 2SD(D + |zm|)", for L′ = L_{i+S} and L = L_i. -/
theorem thm_cn_iv_bound (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (n : ℕ) (b : Bool) (i : ℤ) (S : ℕ) :
    |(n : ℝ) ^ 2 * (fanL d z n b (i + S) ^ 2 - fanL d z n b i ^ 2)| ≤ 2 * (D + w z m) * (S * D) := by
  have hD0 := fan_D_nonneg hd
  have hB0 := fan_w_nonneg hd z m
  have hLs : ∀ S : ℕ, |(n : ℝ) ^ 2 * (fanL d z n b (i + S) - fanL d z n b i)| ≤ S * D := by
    intro S
    induction S with
    | zero => simp
    | succ S ih =>
      have h1 := fanL_step hd n b (i + S)
      have e : (n : ℝ) ^ 2 * (fanL d z n b (i + (S + 1 : ℕ)) - fanL d z n b i) =
          n ^ 2 * (fanL d z n b (i + S + 1) - fanL d z n b (i + S))
            + n ^ 2 * (fanL d z n b (i + S) - fanL d z n b i) := by
        push_cast
        rw [← add_assoc]
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith
  have e : (n : ℝ) ^ 2 * (fanL d z n b (i + S) ^ 2 - fanL d z n b i ^ 2) =
      (fanL d z n b (i + S) + fanL d z n b i) * (n ^ 2 * (fanL d z n b (i + S) - fanL d z n b i)) := by ring
  rw [e, abs_mul]
  apply mul_le_mul _ (hLs S) (abs_nonneg _) (by positivity)
  rw [abs_of_nonneg (add_nonneg (fanL_nonneg hd n b _) (fanL_nonneg hd n b _))]
  linarith [fanL_le hd n b (i + S), fanL_le hd n b i]

theorem fanL_sq_bd (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) :
    Bd fun n b i _ => (n : ℝ) ^ 2 * (fanL d z n b (i + 1) ^ 2 - fanL d z n b i ^ 2) :=
  ⟨2 * (D + w z m) * ((1 : ℕ) * D), fun n b i _ => by simpa using thm_cn_iv_bound hd n b i 1⟩

/-- "n²(L′² − L²) telescopes along i to the mean SΓ", with Γ = |mz|² − ½|xz|² − ½|vz|²: here for S = 1, and only that the mean
is at least Γ, which is what claim (iv) uses. (Cat.mean_steps passes from S = 1 to any S.) -/
theorem thm_cn_iv_telescope (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 2 ≤ T) :
    w z m ^ 2 - (w z (x true) ^ 2 + w z (x false) ^ 2) / 2 ≤
      mean (fun n b i _ => (n : ℝ) ^ 2 * (fanL d z n b (i + 1) ^ 2 - fanL d z n b i ^ 2)) := by
  have h := le_mean_tele (F := fun n b i _ => fanL d z n b i ^ 2) (fanL_sq_bd hd)
    (c := fun _ => 2 * (w z m ^ 2 - (w z (x true) ^ 2 + w z (x false) ^ 2) / 2)) tendsto_const_nhds (by
      filter_upwards [eventually_large hT 0] with n hnn k hk
      obtain ⟨e, -⟩ := hnn
      have g1 : fanL d z n true (((max n 1 : ℕ) : ℤ) ^ 2) = w z m := (hd n).fanLen_last true
      have g2 : fanL d z n false (((max n 1 : ℕ) : ℤ) ^ 2) = w z m := (hd n).fanLen_last false
      have g3 : fanL d z n true 0 = w z (x true) := (hd n).fanLen_zero true
      have g4 : fanL d z n false 0 = w z (x false) := (hd n).fanLen_zero false
      rw [e] at g1 g2
      rw [Fintype.sum_bool, g3, g4]
      push_cast
      rw [g1, g2]
      linarith)
  linarith

/-- The next sentence of claim (iv): "Square this, use 2L′(L′ − L) ≥ L′² − L², and note that … 1 − ρ ≤ 2θ … and
n²|L′² − L²| ≤ 2SD(D + |zm|)." So for large n, at the points P = P(i,k) of the window,
W(P, P + S(1,−1−A))² ≥ (ASθ)²L′² + ASθ·n²(L′² − L²) − 4Aθ²S²D(D + |zm|). -/
theorem thm_cn_iv_square (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 2 ≤ T) (A S : ℕ) {n : ℕ}
    (hnn : max n 1 = n ∧ (1 : ℝ) ≤ n ∧ A * S ≤ n ∧ n ^ 2 + 2 * n ≤ n ^ 2 * T ∧ n ^ 2 + 2 * n ≤ 2 * n ^ 2)
    (b : Bool) {i k : ℕ} (hi : i < n ^ 2) (hk : k < n) :
    (A * S * (1 / T : ℝ)) ^ 2 * (fanL d z n b (i + S) * fanL d z n b (i + S))
      + A * S * (1 / T : ℝ) * ((n : ℝ) ^ 2 * (fanL d z n b (i + S) ^ 2 - fanL d z n b i ^ 2))
      - 4 * A * (1 / T : ℝ) ^ 2 * S ^ 2 * D * (D + w z m) ≤
      fanWs d T n b (i, k) (i + S, k - S - (A * S : ℕ)) * fanWs d T n b (i, k) (i + S, k - S - (A * S : ℕ)) := by
  obtain ⟨e, hn1, hAS, hn2, hn3⟩ := hnn
  have hT' : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hn0 : (0 : ℝ) < n := by linarith
  have hD0 := fan_D_nonneg hd
  have hB0 := fan_w_nonneg hd z m
  have k0 : ((A * S : ℕ) : ℤ) ≤ (i : ℤ) + k + n := by
    have : ((A * S : ℕ) : ℤ) ≤ n := by exact_mod_cast hAS
    linarith [Int.natCast_nonneg i, Int.natCast_nonneg k]
  have k1 : (i : ℤ) + k + n ≤ n ^ 2 * T := by
    have : i + k + n ≤ n ^ 2 * T := by omega
    exact_mod_cast this
  have g : _ → _ → |((max n 1 : ℕ) : ℝ) ^ 2 * (_ * (fanL d z n b (i + S) - fanL d z n b i))
      + A * S * (1 / T) * fanL d z n b (i + S)| ≤ fanWs d T n b (i, k) (i + S, k - S - (A * S : ℕ)) :=
    thm_cn_iv_step (hd n) (by omega) (max_one_pos n) b i k A S
  rw [e] at g
  have g := abs_le.1 (g k0 k1)
  push_cast at g
  set r : ℝ := 1 - (i + k + n) / (n ^ 2 * T) with hr
  have hr0 : 0 ≤ r := by
    rw [hr, sub_nonneg, div_le_one (by positivity)]
    exact_mod_cast k1
  have hr1 : 1 - r ≤ 2 * (1 / T) := by
    rw [hr, sub_sub_cancel, div_le_iff₀ (by positivity)]
    have k4 : (i : ℝ) + k + n ≤ 2 * n ^ 2 := by
      have : i + k + n ≤ 2 * n ^ 2 := by omega
      exact_mod_cast this
    refine k4.trans (le_of_eq ?_)
    field_simp
  have hr2 : 0 ≤ 1 - r := by
    rw [hr, sub_sub_cancel]
    positivity
  have E4 := sq_core hr0 hr2 hr1 (a := A * S * (1 / T)) (by positivity)
    (show 0 ≤ 2 * (D + w z m) * (S * D) by positivity) (abs_le.1 (thm_cn_iv_bound hd n b i S)).2
    (W := fanWs d T n b (i, k) (i + S, k - S - (A * S : ℕ)))
    (le_trans (le_of_eq (by ring)) g.2) (le_trans (le_of_eq (by ring)) (neg_le.1 g.1))
  refine le_trans (le_of_eq ?_) E4
  ring

/-- The end of claim (iv), for ν: "n²(L′² − L²) telescopes along i to the mean SΓ, while … the mean of L′² is Λ₂": so
ν(S(1,−1−A))² ≥ S²(A²θ²Λ₂ + AθΓ − 4Aθ²D(D + |zm|)) for every S. -/
theorem thm_cn_iv_mean (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 2 ≤ T) (A S : ℕ) :
    ((A : ℝ) ^ 2 * ((1 / T : ℝ) ^ 2 * fanΛ₂ d z)
      + A * (1 / T * (w z m ^ 2 - (w z (x true) ^ 2 + w z (x false) ^ 2) / 2)
        - 4 * (1 / T : ℝ) ^ 2 * D * (D + w z m))) * S ^ 2 ≤
      meanLength (fanW d T) (S • (1, -1 - (A : ℤ))) ^ 2 := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have H := fanWs_lip hd (by omega : 0 < T)
  have hLf := fanL_bd hd
  have hX := fanL_sq_bd hd
  have hXm := thm_cn_iv_telescope hd hT
  set θ : ℝ := 1 / T with hθ
  have hθ0 : 0 < θ := by positivity
  show _ ≤ nm (df (fanWs d T) 0 (S • (1, -1 - (A : ℤ)))) ^ 2
  rw [nm_sq (H.bd _ _)]
  obtain ⟨hZb, hZm⟩ := mean_steps (F := fun n b i _ => fanL d z n b i ^ 2) hX S
  have hsh := hLf.shift S 0
  have h4 : mean ((fun n b i _ => fanL d z n b (i + S) : Fn) * (fun n b i _ => fanL d z n b (i + S) : Fn)) =
      fanΛ₂ d z := mean_shift_left (hLf.mul hLf) S
  have h3 : mean ((A * S * θ) ^ 2 • ((fun n b i _ => fanL d z n b (i + S) : Fn) *
        (fun n b i _ => fanL d z n b (i + S) : Fn))
      + ((A * S * θ) • (fun n b i k => (n : ℝ) ^ 2 * (fanL d z n b (i + S) ^ 2 - fanL d z n b i ^ 2) : Fn)
      + (fun _ _ _ _ => -(4 * A * θ ^ 2 * S ^ 2 * D * (D + w z m)) : Fn))) ≤
      mean (df (fanWs d T) 0 (S • (1, -1 - (A : ℤ))) * df (fanWs d T) 0 (S • (1, -1 - (A : ℤ)))) := by
    apply mean_mono (((hsh.mul hsh).smul _).add ((hZb.smul _).add (Bd.const _)))
      ((H.bd _ _).mul (H.bd _ _))
    filter_upwards [eventually_large hT (A * S)] with n hnn b i hi k hk
    have e0 : df (fanWs d T) 0 (S • (1, -1 - (A : ℤ))) n b i k =
        fanWs d T n b (i, k) (i + S, k - S - (A * S : ℕ)) := by
      simp only [df, add_zero, Prod.smul_mk, prod_add_mk]
      congr 2
      · simp
      · simp only [nsmul_eq_mul]
        push_cast
        ring
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [e0]
    linarith [thm_cn_iv_square hd hT A S hnn b hi hk]
  rw [mean_add ((hsh.mul hsh).smul _) ((hZb.smul _).add (Bd.const _)),
    mean_smul (hsh.mul hsh), mean_add (hZb.smul _) (Bd.const _), mean_smul hZb, mean_const,
    hZm, h4] at h3
  have h5 : (A * S * θ) * (S * (w z m ^ 2 - (w z (x true) ^ 2 + w z (x false) ^ 2) / 2)) ≤ (A * S * θ) *
      (S * mean (fun n b i k => (n : ℝ) ^ 2 * (fanL d z n b (i + 1) ^ 2 - fanL d z n b i ^ 2))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hXm (Nat.cast_nonneg S)
  refine le_trans ?_ h3
  nlinarith

/-- **Claim (iv)** of the proof of Theorem thm:cn: "N(1,−1−A)² ≥ A²θ²Λ₂ + AθΓ − O(Aθ²)", with
Γ = |mz|² − ½|xz|² − ½|vz|² and with 4D(D + |zm|) for the constant in O, which depends on neither A nor θ. ("Divide by S²";
"for lower bounds it is enough to prove them for ν(Sg)/S for every S".) -/
theorem thm_cn_iv (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 2 ≤ T) (A : ℕ) :
    (A : ℝ) ^ 2 * ((1 / T : ℝ) ^ 2 * fanΛ₂ d z)
      + A * (1 / T * (w z m ^ 2 - (w z (x true) ^ 2 + w z (x false) ^ 2) / 2) - 4 * (1 / T : ℝ) ^ 2 * D * (D + w z m)) ≤
      meanNorm (fanW d T) (1, -1 - (A : ℤ)) ^ 2 := by
  set Q := (A : ℝ) ^ 2 * ((1 / T : ℝ) ^ 2 * fanΛ₂ d z)
    + A * (1 / T * (w z m ^ 2 - (w z (x true) ^ 2 + w z (x false) ^ 2) / 2) - 4 * (1 / T : ℝ) ^ 2 * D * (D + w z m))
    with hQdef
  rcases lt_or_ge Q 0 with h | hQ
  · exact h.le.trans (sq_nonneg _)
  have h1 : √Q ≤ meanNorm (fanW d T) (1, -1 - (A : ℤ)) := by
    refine le_meanNorm _ _ fun S _ => (abs_le_of_sq_le_sq' ?_ (meanLength_nonneg _ _)).2
    rw [mul_pow, Real.sq_sqrt hQ]
    exact thm_cn_iv_mean hd hT A S
  calc Q = √Q ^ 2 := (Real.sq_sqrt hQ).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2

/-- **The end** of the proof of Theorem thm:cn. "By Lemma lem:means the second differences of l ↦ N(1,−1−l)² are 2N(0,1)², so
by (iii) ψ(l) = N(1,−1−l)² − l²θ²Λ₂ is concave on l = −1, 0, 1, …, so ψ(A) ≤ ψ(0) + A(ψ(0) − ψ(−1)). Insert (i), (ii), (iv),
divide by A and let A → ∞: θΓ − O(θ²) ≤ D²(−θ + θ²) + θ²Λ₂." -/
theorem thm_cn_end (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 2 ≤ T)
    (hxx : w (x true) (x false) = 2 * D) :
    1 / T * (w z m ^ 2 - (w z (x true) ^ 2 + w z (x false) ^ 2) / 2) - 4 * (1 / T : ℝ) ^ 2 * D * (D + w z m) ≤
      D ^ 2 * (-(1 / T) + (1 / T : ℝ) ^ 2) + (1 / T : ℝ) ^ 2 * fanΛ₂ d z := by
  have hT0 : 0 < T := by omega
  have par := lem_means_norm (fanW_price hd) (thm_cn_lipschitz hd hT0)
  have s1 := thm_cn_i hd hT hxx
  have s2 := thm_cn_ii hd hT
  have s3 := thm_cn_iii hd hT
  have s4 := thm_cn_iv hd hT
  set N := meanNorm (fanW d T) with hN
  set θ : ℝ := 1 / T with hθ
  set Λ₂ := fanΛ₂ d z with hΛ
  set Gc := w z m ^ 2 - (w z (x true) ^ 2 + w z (x false) ^ 2) / 2 with hG
  have c0 : N (1, -1 - ((1 : ℕ) : ℤ)) ^ 2 + N (1, 0) ^ 2 ≤
      2 * N (1, -1 - ((0 : ℕ) : ℤ)) ^ 2 + 2 * (θ ^ 2 * Λ₂) := by
    have h := par (1, -1) (0, 1)
    norm_num at h ⊢
    linarith
  have c1 : ∀ j : ℕ, N (1, -1 - ((j + 2 : ℕ) : ℤ)) ^ 2 + N (1, -1 - (j : ℤ)) ^ 2 ≤
      2 * N (1, -1 - ((j + 1 : ℕ) : ℤ)) ^ 2 + 2 * (θ ^ 2 * Λ₂) := by
    intro j
    have h := par (1, -1 - ((j + 1 : ℕ) : ℤ)) (0, 1)
    have e1 : ((1, -1 - ((j + 1 : ℕ) : ℤ)) : ℤ × ℤ) + (0, 1) = (1, -1 - (j : ℤ)) := by
      ext
      · simp
      · simp
        ring
    have e2 : ((1, -1 - ((j + 1 : ℕ) : ℤ)) : ℤ × ℤ) - (0, 1) = (1, -1 - ((j + 2 : ℕ) : ℤ)) := by
      ext
      · simp
      · simp
        ring
    rw [e1, e2] at h
    linarith
  have c2 := conc (f := fun j : ℕ => N (1, -1 - (j : ℤ)) ^ 2) (φ := N (1, 0) ^ 2) c0 c1
  simp only [Nat.cast_zero, sub_zero] at c2
  have hφ : D ^ 2 ≤ N (1, 0) ^ 2 := pow_le_pow_left₀ (fan_D_nonneg hd) s1 2
  set Δ := θ * Gc - 4 * θ ^ 2 * D * (D + w z m) - (N (1, -1) ^ 2 - N (1, 0) ^ 2 + θ ^ 2 * Λ₂) with hΔ
  have hA : ∀ A : ℕ, (A : ℝ) * Δ ≤ N (1, -1) ^ 2 := by
    intro A
    have h1 := s4 A
    have h2 := c2 A
    rw [hΔ]
    nlinarith
  have hΔ0 : Δ ≤ 0 := by
    by_contra h
    push Not at h
    obtain ⟨A, hA'⟩ := exists_nat_gt (N (1, -1) ^ 2 / Δ)
    rw [div_lt_iff₀ h] at hA'
    linarith [hA A]
  rw [hΔ] at hΔ0
  linarith

end Claims

/-- **Paper: Theorem thm:cn.** "Let x, v, m, z be points of a price with |xm|, |vm| ≤ D and |xv| = 2D. Then
|zm|² ≤ ½|zx|² + ½|zv|² − D²." -/
theorem thm_cn {Y : Type} {w : Y → Y → ℝ} (hw : IsPrice K w) (x v m z : Y) {D : ℝ} (h1 : w x m ≤ D) (h2 : w v m ≤ D)
    (h3 : w x v = 2 * D) : w z m ^ 2 ≤ 1 / 2 * w z x ^ 2 + 1 / 2 * w z v ^ 2 - D ^ 2 := by
  have hD0 : 0 ≤ D := (hw.nonneg _ _).trans h1
  have hB0 : 0 ≤ w z m := hw.nonneg _ _
  -- for θ = 1/T: divide by θ
  have key : ∀ T : ℕ, 2 ≤ T → w z m ^ 2 - (w z x ^ 2 + w z v ^ 2) / 2 + D ^ 2 ≤
      1 / T * (D ^ 2 + (D + w z m) ^ 2 + 4 * D * (D + w z m)) := by
    intro T hT
    have hT0 : 0 < T := by omega
    have hθ0 : (0 : ℝ) < 1 / T := by
      have : (0 : ℝ) < T := by exact_mod_cast hT0
      positivity
    choose d hd using fun n : ℕ => thm_cn_fan hw (fun b => cond b x v) m z
      (by intro b; cases b <;> assumption) hT0 (max_one_pos n)
    have h4 := thm_cn_end hd hT h3
    have h5 := mul_le_mul_of_nonneg_left (thm_cn_Λ₂_le hd) (sq_nonneg (1 / T : ℝ))
    simp only [cond_true, cond_false] at h4
    refine le_of_mul_le_mul_left ?_ hθ0
    nlinarith
  -- let θ → 0
  have hT : Tendsto (fun T : ℕ => 1 / (T : ℝ) * (D ^ 2 + (D + w z m) ^ 2 + 4 * D * (D + w z m)))
      atTop (𝓝 (0 * (D ^ 2 + (D + w z m) ^ 2 + 4 * D * (D + w z m)))) :=
    tendsto_one_div_atTop_nhds_zero_nat.mul_const _
  rw [zero_mul] at hT
  have h4 := ge_of_tendsto hT (by
    filter_upwards [eventually_ge_atTop 2] with T hT
    exact key T hT)
  linarith

end Paper
