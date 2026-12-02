/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/L1JungGap/EvenDimArithmetic
   generality: G
   mirror-B: none(waiver:covered-by-l1-jung-exact-and-cube-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scalar clamping bounds for both cubic improvements in even dimension. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Scalar bounds for clamping a small shore -/

namespace SimpleGraph.L1JungGap

private theorem baseline_arithmetic {x : ℝ} (hx : 7 ≤ x) :
    let H := x ^ 2 - x - 1
    0 < H ∧ H < x ^ 2 ∧ 4 * x ^ 2 / 5 ≤ H ∧
      (x - 1) / (2 * H) = 1 / (2 * x) + 1 / (2 * x * H) := by
  dsimp only
  let H := x ^ 2 - x - 1
  change 0 < H ∧ H < x ^ 2 ∧ 4 * x ^ 2 / 5 ≤ H ∧
    (x - 1) / (2 * H) = 1 / (2 * x) + 1 / (2 * x * H)
  have hx₀ : 0 < x := by linarith
  have hl : 4 * x ^ 2 / 5 ≤ H := by
    dsimp [H]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 2 by linarith)]
  have hH₀ : 0 < H := by nlinarith [sq_pos_of_pos hx₀]
  refine ⟨hH₀, by dsimp [H]; linarith, hl, ?_⟩
  field_simp [hH₀.ne', hx₀.ne']
  dsimp [H]
  ring

private theorem upper_u_bound {x u : ℝ} (hx : 7 ≤ x)
    (hu : u ≤ (x - 1) / (2 * (x ^ 2 - x - 1)) + 1 / (4 * x ^ 3)) :
    u ≤ 1 / (2 * x) + 7 / (8 * x ^ 3) := by
  let H := x ^ 2 - x - 1
  obtain ⟨hH, _, hHle, he⟩ := baseline_arithmetic hx
  have hx₀ : 0 < x := by linarith
  have hfrac : 1 / (2 * x * H) ≤ 5 / (8 * x ^ 3) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * x * H) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hHle (show 0 ≤ 10 * x by positivity)]
  rw [he] at hu
  have hadd : 5 / (8 * x ^ 3) + 1 / (4 * x ^ 3) = 7 / (8 * x ^ 3) := by ring
  linarith

/-- An enclosing deficit in the cubic range is too small to support a shore
with fewer than `h` labels. -/
theorem even_dim_shore_size_arithmetic {h : ℕ} {u : ℝ} (hh : 7 ≤ h)
    (hu : u ≤ ((h : ℝ) - 1) / (2 * ((h : ℝ)^2 - h - 1)) + 1 / (4 * (h : ℝ)^3)) :
    ((h : ℝ) - 1) * u < 1 / 2 := by
  let x : ℝ := h
  change (x - 1) * u < 1 / 2
  have hx : 7 ≤ x := by dsimp [x]; exact_mod_cast hh
  have hx₀ : 0 < x := by linarith
  have hu' := upper_u_bound hx hu
  refine (mul_le_mul_of_nonneg_left hu' (show 0 ≤ x - 1 by linarith)).trans_lt ?_
  have hbase : (x - 1) * (1 / (2 * x)) = 1 / 2 - 1 / (2 * x) := by
    field_simp [hx₀.ne']
  have hfrac : (x - 1) * (7 / (8 * x ^ 3)) < 1 / (2 * x) := by
    rw [← mul_div_assoc]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x - 7 by linarith)]
  rw [mul_add, hbase]
  linarith

private theorem slack_arithmetic {x u : ℝ} (hx : 7 ≤ x)
    (hu : u ≤ (x - 1) / (2 * (x ^ 2 - x - 1)) + 1 / (4 * x ^ 3)) :
    let deficit := x * u - 1 / 2
    let t := u - deficit
    0 < t ∧ deficit / (2 * t) ≤ 21 / (16 * x) := by
  dsimp only
  let deficit := x * u - 1 / 2
  let t := u - deficit
  change 0 < t ∧ deficit / (2 * t) ≤ 21 / (16 * x)
  have hx₀ : 0 < x := by linarith
  have hu' := upper_u_bound hx hu
  have hlbound : deficit ≤ 7 / (8 * x ^ 2) := by
    have hp := mul_le_mul_of_nonneg_left hu' hx₀.le
    have he : x * (1 / (2 * x) + 7 / (8 * x ^ 3)) = 1 / 2 + 7 / (8 * x ^ 2) := by
      field_simp [hx₀.ne']
    dsimp [deficit]
    linarith
  have ht_def : t = 1 / (2 * x) - (x - 1) * deficit / x := by
    dsimp [t, deficit]
    field_simp [hx₀.ne']
    ring
  have ht : 1 / (3 * x) ≤ t := by
    have hratio : (x - 1) * deficit / x ≤ 1 / (6 * x) := by
      apply (div_le_div_iff₀ hx₀ (by positivity)).2
      have hb : (x - 1) * deficit ≤ 1 / 6 := by
        refine (mul_le_mul_of_nonneg_left hlbound (show 0 ≤ x - 1 by linarith)).trans ?_
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity : 0 < 8 * x ^ 2)).2
        nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx₀.le]
      nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 6 * x by positivity)]
    have he : 1 / (2 * x) - 1 / (6 * x) = 1 / (3 * x) := by ring
    linarith
  have ht₀ : 0 < t := (by positivity : 0 < 1 / (3 * x)).trans_le ht
  refine ⟨ht₀, ?_⟩
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hl' := mul_le_mul_of_nonneg_right hlbound (show 0 ≤ 16 * x by positivity)
  have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ 42 by norm_num)
  have he₁ : 7 / (8 * x ^ 2) * (16 * x) = 14 / x := by
    field_simp [hx₀.ne']
    ring
  have he₂ : 42 * (1 / (3 * x)) = 14 / x := by ring
  rw [he₁] at hl'
  rw [he₂] at ht'
  linarith

private theorem ratio_bound {x u κ : ℝ} (hx : 7 ≤ x) (hκ : 0 ≤ κ)
    (hu : u ≤ (x - 1) / (2 * (x ^ 2 - x - 1)) + κ / x ^ 3)
    (hl : 0 < x * u - 1 / 2) :
    let H := x ^ 2 - x - 1
    let u₀ := (x - 1) / (2 * H)
    let deficit := x * u - 1 / 2
    H * (u - u₀) / deficit ≤ (2 * κ * H ^ 2) / (x ^ 3 + 2 * κ * x * H) := by
  dsimp only
  let H := x ^ 2 - x - 1
  let u₀ := (x - 1) / (2 * H)
  let deficit := x * u - 1 / 2
  let δ := u - u₀
  let δ₀ := κ / x ^ 3
  change H * δ / deficit ≤ 2 * κ * H ^ 2 / (x ^ 3 + 2 * κ * x * H)
  change 0 < deficit at hl
  obtain ⟨hH, _, _, he⟩ := baseline_arithmetic hx
  have hx₀ : 0 < x := by linarith
  have hδ : δ ≤ δ₀ := by dsimp [δ, δ₀, u₀, H]; linarith
  let L := 1 / (2 * H)
  have hL : 0 < L := by positivity
  have hl_def : deficit = L + x * δ := by
    have hu₀ : x * u₀ = 1 / 2 + L := by
      rw [show u₀ = 1 / (2 * x) + 1 / (2 * x * H) from he]
      dsimp [L]
      field_simp [hx₀.ne', hH.ne']
    dsimp only [deficit, δ]
    linarith
  have hδ₀ : 0 ≤ δ₀ := by positivity
  have hLδ₀ : 0 < L + x * δ₀ := by positivity
  calc
    _ ≤ H * δ₀ / (L + x * δ₀) := by
      apply (div_le_div_iff₀ hl hLδ₀).2
      rw [hl_def]
      nlinarith only [mul_le_mul_of_nonneg_left hδ (mul_nonneg hH.le hL.le)]
    _ = _ := by
      have hden : 0 < x ^ 3 + 2 * κ * x * H := by positivity

      have heq : (L + x * δ₀) * (2 * H * x ^ 3) = x ^ 3 + 2 * κ * x * H := by
        dsimp [L, δ₀]
        have hH' : 0 < H := hH
        field_simp [hx₀.ne', hH'.ne']
      apply (div_eq_div_iff hLδ₀.ne' hden.ne').2
      rw [← heq]
      have hfac : H * δ₀ * (2 * H * x ^ 3) = 2 * κ * H ^ 2 := by
        dsimp [δ₀]
        field_simp [hx₀.ne']
      calc
        H * δ₀ * ((L + x * δ₀) * (2 * H * x ^ 3)) =
            H * δ₀ * (2 * H * x ^ 3) * (L + x * δ₀) := by ring
        _ = _ := by rw [hfac]

private theorem quadratic_cut_ratio {x k K ρ : ℝ}
    (hkK : k ≤ K) (hK : 2 * K ≤ x) (hρ : 0 ≤ ρ + 2)
    (hineq : (ρ + 2) * (K * (x - K)) ≤ x * (x + 1) - K) :
    (x - k) * (x + 1 - k) + k ^ 2 ≥ ρ * k * (x - k) := by
  have hprod : k * (x - k) ≤ K * (x - K) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkK) (show 0 ≤ x - K - k by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left hprod hρ, hineq, hkK]

private theorem clamping_contradiction {x ρ s : ℝ}
    (hx : 7 ≤ x) (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (hs : s ≤ 21 / (16 * x)) (hmargin : x * (x + 1) + 2 < ρ * (x * (x - 1) / 2)) :
    x * (x + 1) < ρ * (x * (x - 1) / 2 - s) - (x - 1) * s := by
  have hx₀ : 0 < x := by linarith
  have hs' : (ρ + x - 1) * s < 2 := by
    refine (mul_le_mul_of_nonneg_left hs (show 0 ≤ ρ + x - 1 by linarith)).trans_lt ?_
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 16 * x)).2
    linarith
  nlinarith only [hs', hmargin]

private theorem tenth_ratio_lt {x : ℝ} (hx : 7 ≤ x) :
    let H := x ^ 2 - x - 1
    (2 * (1 / 10) * H ^ 2) / (x ^ 3 + 2 * (1 / 10) * x * H) < x / 6 := by
  obtain ⟨hH, hHx, _, _⟩ := baseline_arithmetic hx
  let H := x ^ 2 - x - 1
  change 0 < H at hH
  change H < x ^ 2 at hHx
  change (2 * (1 / 10) * H ^ 2) / (x ^ 3 + 2 * (1 / 10) * x * H) < x / 6
  have hx₀ : 0 < x := by linarith
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2
  nlinarith only [mul_pos (sub_pos.mpr hHx) (show 0 < 5 * x ^ 2 + 6 * H by positivity)]

private theorem quarter_ratio_lt {x : ℝ} (hx : 7 ≤ x) :
    let H := x ^ 2 - x - 1
    (2 * (1 / 4) * H ^ 2) / (x ^ 3 + 2 * (1 / 4) * x * H) < x / 3 := by
  obtain ⟨hH, hHx, _, _⟩ := baseline_arithmetic hx
  let H := x ^ 2 - x - 1
  change 0 < H at hH
  change H < x ^ 2 at hHx
  change (2 * (1 / 4) * H ^ 2) / (x ^ 3 + 2 * (1 / 4) * x * H) < x / 3
  have hx₀ : 0 < x := by linarith
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2
  nlinarith only [mul_pos (sub_pos.mpr hHx) (show 0 < 2 * x ^ 2 + 3 * H by positivity)]

private theorem tenth_arithmetic {h : ℕ} {s : ℝ} (hh : 7 ≤ h) (ho : Odd h)
    (hs : s ≤ 21 / (16 * (h : ℝ))) :
    let x : ℝ := h
    let H := x ^ 2 - x - 1
    let B := (2 * (1 / 10) * H ^ 2) / (x ^ 3 + 2 * (1 / 10) * x * H)
    ∃ ρ ≥ 0, (∀ k : ℕ, (k : ℝ) ≤ 2 + B →
      (x - k) * (x + 1 - k) + (k : ℝ)^2 ≥ ρ * k * (x - k)) ∧
      x * (x + 1) < ρ * (x * (x - 1) / 2 - s) - (x - 1) * s := by
  let x : ℝ := h
  let H := x ^ 2 - x - 1
  let B := (2 * (1 / 10) * H ^ 2) / (x ^ 3 + 2 * (1 / 10) * x * H)
  have hx : 7 ≤ x := by dsimp only [x]; exact_mod_cast hh
  have hx₀ : 0 < x := by linarith
  have hB : B < x / 6 := tenth_ratio_lt hx
  change ∃ ρ ≥ 0, (∀ k : ℕ, (k : ℝ) ≤ 2 + B →
    (x - k) * (x + 1 - k) + (k : ℝ)^2 ≥ ρ * k * (x - k)) ∧
    x * (x + 1) < ρ * (x * (x - 1) / 2 - s) - (x - 1) * s
  let ρ := 5 / 2 + 3 / x
  have hρ : 0 ≤ ρ := by positivity
  refine ⟨ρ, hρ, ?_, ?_⟩
  · intro k hk
    change (k : ℝ) ≤ 2 + B at hk
    have hk₁ : (k : ℝ) ≤ x / 3 := by
      by_cases hbig : 12 ≤ h
      · have hxlarge : 12 ≤ x := by dsimp only [x]; exact_mod_cast hbig
        linarith
      · have hsmall : h = 7 ∨ h = 9 ∨ h = 11 := by
          obtain ⟨j, hj⟩ := ho
          omega
        rcases hsmall with rfl | rfl | rfl
        · have hB' : B < 1 := by norm_num [B, H, x]
          have hk' : (k : ℝ) < 3 := by linarith only [hk, hB']
          have hn : k < 3 := by exact_mod_cast hk'
          have hkR : (k : ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
          have hx' : x = (7 : ℝ) := rfl
          linarith only [hx', hkR]
        · have hx' : x = (9 : ℝ) := rfl
          have hB' : B < 2 := by norm_num [B, H, x]
          have hk' : (k : ℝ) < 4 := by linarith only [hk, hB']
          have hn : k < 4 := by exact_mod_cast hk'
          have hkR : (k : ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
          linarith only [hx', hkR]
        · have hx' : x = (11 : ℝ) := rfl
          have hB' : B < 2 := by norm_num [B, H, x]
          have hk' : (k : ℝ) < 4 := by linarith only [hk, hB']
          have hn : k < 4 := by exact_mod_cast hk'
          have hkR : (k : ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
          linarith only [hx', hkR]
    apply quadratic_cut_ratio hk₁ (by linarith) (by linarith)
    dsimp [ρ]
    calc
      _ = x * (x + 1) - x / 3 := by
        field_simp [hx₀.ne']
        ring
      _ ≤ _ := le_rfl
  · have hρ' : ρ < 3 := by
      dsimp [ρ]
      have h : 3 / x < 1 / 2 := (div_lt_iff₀ hx₀).2 (by linarith)
      linarith
    apply clamping_contradiction hx hρ hρ' hs
    have he : ρ * (x * (x - 1) / 2) - x * (x + 1) = (x ^ 2 - 3 * x - 6) / 4 := by
        dsimp [ρ]
        field_simp [hx₀.ne']
        ring
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 4 by linarith)]

private theorem large_quarter_arithmetic {x s : ℝ} (hx : 31 ≤ x) (hs : s ≤ 21 / (16 * x)) :
    let H := x ^ 2 - x - 1
    let B := (2 * (1 / 4) * H ^ 2) / (x ^ 3 + 2 * (1 / 4) * x * H)
    ∃ ρ ≥ 0, (∀ k : ℕ, (k : ℝ) ≤ 2 + B →
      (x - k) * (x + 1 - k) + (k : ℝ)^2 ≥ ρ * k * (x - k)) ∧
      x * (x + 1) < ρ * (x * (x - 1) / 2 - s) - (x - 1) * s := by
  let H := x ^ 2 - x - 1
  let B := (2 * (1 / 4) * H ^ 2) / (x ^ 3 + 2 * (1 / 4) * x * H)
  have hx₀ : 0 < x := by linarith
  have hB : B < x / 3 := quarter_ratio_lt (by linarith : 7 ≤ x)
  let ρ := 13 / 6 + 5 / (2 * x)
  have hρ : 0 ≤ ρ := by positivity
  refine ⟨ρ, hρ, ?_, ?_⟩
  · intro k hk
    change (k : ℝ) ≤ 2 + B at hk

    have hk' : (k : ℝ) ≤ 2 * x / 5 := by linarith
    apply quadratic_cut_ratio hk' (by linarith) (by linarith)
    dsimp [ρ]
    apply le_of_eq
    field_simp [hx₀.ne']
    ring
  · have hρ' : ρ < 3 := by
      dsimp [ρ]
      have h : 5 / (2 * x) < 5 / 6 := (div_lt_iff₀ (by positivity)).2 (by linarith)
      linarith
    apply clamping_contradiction (by linarith : 7 ≤ x) hρ hρ' hs
    have he :
          ρ * (x * (x - 1) / 2) - x * (x + 1) = x ^ 2 / 12 - 5 * x / 6 - 5 / 4 := by
        dsimp [ρ]
        field_simp [hx₀.ne']
        ring
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 21 by linarith)]

private theorem finite_quarter_case {h K : ℕ} {ρ s : ℝ}
    (hh : 7 ≤ h) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hs : s ≤ 21 / (16 * (h : ℝ)))
    (hK : 2 * (K : ℝ) ≤ h)
    (hineq : (ρ + 2) * ((K : ℝ) * ((h : ℝ) - K)) ≤ (h : ℝ) * ((h : ℝ) + 1) - K)
    (hmargin : (h : ℝ) * ((h : ℝ) + 1) + 2 < ρ * ((h : ℝ) * ((h : ℝ) - 1) / 2))
    (hB : let x : ℝ := h; let H := x ^ 2 - x - 1
      2 + (2 * (1 / 4) * H ^ 2) / (x ^ 3 + 2 * (1 / 4) * x * H) < (K : ℝ) + 1) :
    let x : ℝ := h
    let H := x ^ 2 - x - 1
    let B := (2 * (1 / 4) * H ^ 2) / (x ^ 3 + 2 * (1 / 4) * x * H)
    ∃ ρ ≥ 0, (∀ k : ℕ, (k : ℝ) ≤ 2 + B →
      (x - k) * (x + 1 - k) + (k : ℝ)^2 ≥ ρ * k * (x - k)) ∧
      x * (x + 1) < ρ * (x * (x - 1) / 2 - s) - (x - 1) * s := by
  refine ⟨ρ, hρ, ?_, clamping_contradiction (by exact_mod_cast hh) hρ hρ' hs hmargin⟩
  intro k hk
  have hk' : (k : ℝ) < (K : ℝ) + 1 := hk.trans_lt hB
  have hkK : k ≤ K := Nat.lt_succ_iff.mp (by exact_mod_cast hk')
  exact quadratic_cut_ratio (by exact_mod_cast hkK) hK (by linarith) hineq

private theorem quarter_arithmetic {h : ℕ} {s : ℝ} (hh : 13 ≤ h) (ho : Odd h)
    (hs : s ≤ 21 / (16 * (h : ℝ))) :
    let x : ℝ := h
    let H := x ^ 2 - x - 1
    let B := (2 * (1 / 4) * H ^ 2) / (x ^ 3 + 2 * (1 / 4) * x * H)
    ∃ ρ ≥ 0, (∀ k : ℕ, (k : ℝ) ≤ 2 + B →
      (x - k) * (x + 1 - k) + (k : ℝ)^2 ≥ ρ * k * (x - k)) ∧
      x * (x + 1) < ρ * (x * (x - 1) / 2 - s) - (x - 1) * s := by
  by_cases hlarge : 31 ≤ h
  · exact large_quarter_arithmetic (by exact_mod_cast hlarge) hs
  have hsmall : h = 13 ∨ h = 15 ∨ h = 17 ∨ h = 19 ∨ h = 21 ∨
      h = 23 ∨ h = 25 ∨ h = 27 ∨ h = 29 := by
    obtain ⟨j, hj⟩ := ho
    omega
  rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact finite_quarter_case (K := 5) (ρ := 97 / 40) (by decide)
      (by norm_num) (by norm_num) hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact finite_quarter_case (K := 6) (ρ := 7 / 3) (by decide)
      (by norm_num) (by norm_num) hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact finite_quarter_case (K := 7) (ρ := 159 / 70) (by decide)
      (by norm_num) (by norm_num) hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact finite_quarter_case (K := 7) (ρ := 205 / 84) (by decide)
      (by norm_num) (by norm_num) hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact finite_quarter_case (K := 8) (ρ := 123 / 52) (by decide)
      (by norm_num) (by norm_num) hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact finite_quarter_case (K := 9) (ρ := 97 / 42) (by decide)
      (by norm_num) (by norm_num) hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact finite_quarter_case (K := 9) (ρ := 353 / 144) (by decide)
      (by norm_num) (by norm_num) hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact finite_quarter_case (K := 10) (ρ := 203 / 85) (by decide)
      (by norm_num) (by norm_num) hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact finite_quarter_case (K := 11) (ρ := 463 / 198) (by decide)
      (by norm_num) (by norm_num) hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A small shore with the admissible cubic deficit has a single clamping
coefficient whose opposed pair estimate exceeds the cross-pair budget. -/
theorem even_dim_clamping_arithmetic {h : ℕ} {u κ : ℝ} (hh : 7 ≤ h) (hodd : Odd h)
    (hκ : κ = 1 / 10 ∨ 13 ≤ h ∧ κ = 1 / 4) :
    let x : ℝ := h
    let H := x ^ 2 - x - 1
    let u₀ := (x - 1) / (2 * H)
    let deficit := x * u - 1 / 2
    let t := u - deficit
    u ≤ u₀ + κ / x ^ 3 → 0 < deficit →
    0 < t ∧ ∃ ρ ≥ 0, (∀ k : ℕ, (k : ℝ) * deficit ≤ 2 * deficit + H * (u - u₀) →
      (x - k) * (x + 1 - k) + (k : ℝ)^2 ≥ ρ * k * (x - k)) ∧
      x * (x + 1) < ρ * (x * (x - 1) / 2 - deficit / (2 * t)) -
        (x - 1) * (deficit / (2 * t)) := by
  dsimp only
  let x : ℝ := h
  let H := x ^ 2 - x - 1
  let u₀ := (x - 1) / (2 * H)
  let deficit := x * u - 1 / 2
  let t := u - deficit
  let s := deficit / (2 * t)
  change u ≤ u₀ + κ / x ^ 3 → 0 < deficit →
    0 < t ∧ ∃ ρ ≥ 0, (∀ k : ℕ, (k : ℝ) * deficit ≤ 2 * deficit + H * (u - u₀) →
      (x - k) * (x + 1 - k) + (k : ℝ)^2 ≥ ρ * k * (x - k)) ∧
      x * (x + 1) < ρ * (x * (x - 1) / 2 - s) - (x - 1) * s
  intro hu hdef
  have hx : 7 ≤ x := by dsimp only [x]; exact_mod_cast hh
  have hx₀ : 0 < x := by linarith
  have hκle : κ ≤ 1 / 4 := by rcases hκ with rfl | ⟨_, rfl⟩ <;> norm_num
  have hκ₀ : 0 ≤ κ := by rcases hκ with rfl | ⟨_, rfl⟩ <;> norm_num
  have hu' : u ≤ u₀ + 1 / (4 * x ^ 3) := by
    have h := div_le_div_of_nonneg_right hκle (show 0 ≤ x ^ 3 by positivity)
    have he : (1 / 4) / x ^ 3 = 1 / (4 * x ^ 3) := by ring
    rw [he] at h
    linarith
  obtain ⟨ht, hs⟩ := slack_arithmetic hx hu'
  have hr := ratio_bound hx hκ₀ hu hdef
  have hk (k : ℕ) (hk : (k : ℝ) * deficit ≤ 2 * deficit + H * (u - u₀)) :
      (k : ℝ) ≤ 2 + (2 * κ * H ^ 2) / (x ^ 3 + 2 * κ * x * H) := by
    have hf : ((k : ℝ) - 2) ≤ H * (u - u₀) / deficit := by
      apply (le_div_iff₀ hdef).2
      linarith only [hk]
    change H * (u - u₀) / deficit ≤ (2 * κ * H ^ 2) / (x ^ 3 + 2 * κ * x * H) at hr
    linarith only [hf, hr]
  obtain ⟨ρ, hρ, hcoeff, hstrict⟩ :
      ∃ ρ ≥ 0, (∀ k : ℕ, (k : ℝ) ≤ 2 + (2 * κ * H ^ 2) / (x ^ 3 + 2 * κ * x * H) →

          (x - k) * (x + 1 - k) + (k : ℝ)^2 ≥ ρ * k * (x - k)) ∧
        x * (x + 1) < ρ * (x * (x - 1) / 2 - s) - (x - 1) * s := by
    rcases hκ with rfl | ⟨hh', rfl⟩
    · exact tenth_arithmetic hh hodd hs
    · exact quarter_arithmetic hh' hodd hs
  exact ⟨ht, ρ, hρ, fun k h => hcoeff k (hk k h), hstrict⟩

end SimpleGraph.L1JungGap
