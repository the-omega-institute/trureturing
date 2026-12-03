/- GID: D5/S1/Recurrence/SlowRecurrence/SeedArithmetic
   generality: G
   mirror-B: D5/B/S1/Recurrence/SlowRecurrence/SeedArithmetic
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [lit/aliabadi2026slowrecurrences]
   utility: none
   digest: Positive walk representations and bounds on winning seeds. -/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Find

namespace AliabadiQ62

private theorem positive_rep_iff {A B e n u₀ v₀ : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hgap : A = B + e) (he : e * e = 1)
    (hu : 1 ≤ u₀) (huB : u₀ ≤ B) (hn : n = u₀ * A + v₀ * B) :
    (∃ u v : ℤ, 1 ≤ u ∧ 1 ≤ v ∧ n = u * A + v * B) ↔ 1 ≤ v₀ := by
  constructor
  · rintro ⟨u, v, hu', hv', hrep⟩
    let l : ℤ := e * (u₀ + v₀ - u - v)
    have hraw : (u - u₀) * e = (u₀ + v₀ - u - v) * B := by
      linear_combination hn - hrep - (u - u₀) * hgap
    have hstep : u - u₀ = l * B := by
      dsimp [l]
      linear_combination e * hraw - (u - u₀) * he
    have hl : 0 ≤ l := by
      by_contra! h
      have hmul := mul_nonpos_of_nonpos_of_nonneg (show l + 1 ≤ 0 by omega) hB.le
      linarith
    have hvstep : v₀ - v = l * A := by
      have hsum : e * l = u₀ + v₀ - u - v := by
        dsimp [l]
        linear_combination (u₀ + v₀ - u - v) * he
      linear_combination -hsum + hstep - l * hgap
    have hmul := mul_nonneg hl hA.le
    linarith
  · intro hv
    exact ⟨u₀, v₀, hu, hv, hn⟩

private theorem affine_candidates {m w D M W z e c b j B k n u v : ℤ}
    (hw : w = m + 1) (hM : M = m * D) (hW : W = M * w)
    (he : e * e = 1)
    (hB : w * B = m * (z - e))
    (hn : D * n = c * z ^ 2 + e * (D * b - c))
    (hk : M * k + j = e * w * c * (z + e))
    (hu : u = e * n - k * B) (hv : v = e * k - u) :
    W * u = m * j * (z - e) + m * w * (D * b + (e - 1) * c) ∧
    W * v = (c * w ^ 2 - m * j) * z + e * (c * w ^ 2 - j) -
      m * w * (D * b + (e - 1) * c) := by
  have hWu : W * u = m * j * (z - e) + m * w * (D * b + (e - 1) * c) := by
    linear_combination W * hu + (e * n - k * B) * hW +
      e * w * n * hM + e * m * w * hn - w * B * hk +
      (j - e * w * c * (z + e)) * hB + m * w * (D * b - c + e * c) * he
  refine ⟨hWu, ?_⟩
  linear_combination W * hv + e * k * hW + w * e * hk - hWu +
    (z + e) * w ^ 2 * c * he - e * j * hw

private theorem candidates_represent {B e k n u v : ℤ}
    (he : e * e = 1) (hu : u = e * n - k * B) (hv : v = e * k - u) :
    n = u * (B + e) + v * B := by
  linear_combination -e * hu - B * hv - n * he

private theorem residue_window {M B j error u : ℤ}
    (hM : 0 < M) (hB : 0 < B) (hj : 1 ≤ j) (hjM : j < M)
    (hlo : -B < error) (hhi : error < B)
    (hu : M * u = j * B + error) :
    1 ≤ u ∧ u ≤ B := by
  have hlow := mul_nonneg (show 0 ≤ j - 1 by omega) hB.le
  have hhigh := mul_nonneg (show 0 ≤ M - 1 - j by omega) hB.le
  constructor
  · by_contra! h
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hM.le (show u ≤ 0 by omega)
    linarith
  · by_contra! h
    have hpos := mul_pos hM (sub_pos.mpr h)
    linarith

private theorem affine_sign {L z slope error R v : ℤ}
    (hL : 0 < L) (hR : 0 ≤ R) (hz : R + L < z)
    (hlo : -R ≤ error) (hhi : error ≤ R)
    (hv : L * v = slope * z + error) (hzero : slope = 0 → v < 1) :
    v ≤ 0 ↔ slope ≤ 0 := by
  have hzpos : 0 < z := by linarith
  constructor
  · intro hv'
    by_contra! hslope
    have hprod := mul_nonneg (show 0 ≤ slope - 1 by omega) hzpos.le
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hL.le hv'
    linarith
  · intro hslope
    rcases eq_or_lt_of_le hslope with hzero' | hneg
    · have := hzero hzero'
      omega
    · have hprod := mul_nonneg (show 0 ≤ -1 - slope by omega) hzpos.le
      by_contra! hv'
      have hpos := mul_pos hL hv'
      linarith

private theorem zero_slope {m w D e c b j v : ℤ}
    (hm : 3 ≤ m) (hw : w = m + 1) (hD : 0 < D)
    (he : -1 ≤ e) (hc : 0 ≤ c) (hcD : c ≤ D) (hb : 1 ≤ b)
    (hslope : c * w ^ 2 = m * j)
    (hv : m * D * w * v = e * (c * w ^ 2 - j) -
      m * w * (D * b + (e - 1) * c)) :
    v < 1 := by
  have hscale : w * (m ^ 2 * D * (v + b) - c * (m ^ 2 - e)) = 0 := by
    linear_combination m * hv + e * hslope + e * c * w * (m - 1) * hw
  have hid : m ^ 2 * D * (v + b) = c * (m ^ 2 - e) := by
    have hwpos : 0 < w := by omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp hscale).resolve_left hwpos.ne')
  by_contra! hvpos
  have hmpos : 0 < m ^ 2 - 1 := by nlinarith
  have hfactor : 0 ≤ m ^ 2 * D := mul_nonneg (sq_nonneg m) hD.le
  have hlo := mul_le_mul_of_nonneg_left (show 2 ≤ v + b by omega) hfactor
  have hhi : c * (m ^ 2 - e) ≤ D * (m ^ 2 + 1) := calc
    c * (m ^ 2 - e) ≤ c * (m ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left (by omega) hc
    _ ≤ D * (m ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right hcD (by linarith [sq_nonneg m])
  have hgap := mul_pos hD hmpos
  linarith

theorem stable_criterion {m w D M L z e c b j B k n : ℤ}
    (hm : 3 ≤ m) (hw : w = m + 1) (hD : 1 ≤ D)
    (hM : M = m * D) (hL : L = M * w)
    (he : e * e = 1) (hc : 0 ≤ c) (hcD : c ≤ D) (hb : 1 ≤ b) (hbD : b ≤ D)
    (hj : 0 ≤ j) (hjM : j < M) (hjzero : j = 0 → e = 1)
    (hz : L * (D + 5) < z)
    (hB : w * B = m * (z - e))
    (hn : D * n = c * z ^ 2 + e * (D * b - c))
    (hk : M * k + j = e * w * c * (z + e)) :
    (¬ ∃ u v : ℤ, 1 ≤ u ∧ 1 ≤ v ∧ n = u * (B + e) + v * B) ↔
      c * w ^ 2 ≤ m * j := by
  have heCases : e = 1 ∨ e = -1 := by
    have hfactor : (e - 1) * (e + 1) = 0 := by linear_combination he
    rcases mul_eq_zero.mp hfactor with h | h
    · left
      omega
    · right
      omega
  have heLo : -1 ≤ e := by rcases heCases with h | h <;> omega
  have heHi : e ≤ 1 := by rcases heCases with h | h <;> omega
  have hmPos : 0 < m := by omega
  have hwPos : 0 < w := by omega
  have hDPos : 0 < D := by omega
  have hMPos : 0 < M := hM ▸ mul_pos hmPos hDPos
  have hLPos : 0 < L := hL ▸ mul_pos hMPos hwPos
  have hbase : w * D ≤ L := by
    rw [hL, hM]
    nlinarith only [mul_nonneg (show 0 ≤ m - 1 by omega) (mul_nonneg hwPos.le hDPos.le)]
  have hcut : w * D * D < z - e := by
    have hprod := mul_le_mul_of_nonneg_right hbase hDPos.le
    linarith
  have hBbig : M * D < B := by
    have hprod := mul_lt_mul_of_pos_left hcut hmPos
    by_contra! h
    have hout := mul_le_mul_of_nonneg_left h hwPos.le
    rw [hM] at hout
    linarith
  have hDsmall : D ≤ M * D := by
    nlinarith only [mul_nonneg (show 0 ≤ M - 1 by omega) hDPos.le]
  have hBpos : 0 < B := by omega
  have hApos : 0 < B + e := by omega
  let u : ℤ := e * n - k * B
  let v : ℤ := e * k - u
  let E₀ : ℤ := D * b + (e - 1) * c
  obtain ⟨hU, hV⟩ := affine_candidates hw hM hL he hB hn hk (u := u) (v := v)
    rfl rfl
  change L * u = m * j * (z - e) + m * w * E₀ at hU
  change L * v = (c * w ^ 2 - m * j) * z + e * (c * w ^ 2 - j) -
    m * w * E₀ at hV
  have hElo : -(D ^ 2) ≤ E₀ := by
    dsimp [E₀]
    nlinarith only [mul_nonneg (show 0 ≤ e + 1 by omega) hc,
      mul_nonneg (show 0 ≤ b - 1 by omega) hDPos.le,
      mul_nonneg (show 0 ≤ D - 1 by omega) hDPos.le, hcD]
  have hEhi : E₀ ≤ D ^ 2 := by
    dsimp [E₀]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show e - 1 ≤ 0 by omega) hc,
      mul_le_mul_of_nonneg_left hbD hDPos.le]
  have hUr : M * u = j * B + m * E₀ := by
    have hscaled : w * (M * u - (j * B + m * E₀)) = 0 := by
      linear_combination hU - j * hB - u * hL
    exact sub_eq_zero.mp ((mul_eq_zero.mp hscaled).resolve_left hwPos.ne')
  have hu : 1 ≤ u ∧ u ≤ B := by
    by_cases h : j = 0
    · have he' := hjzero h
      have heq : M * (u - b) = 0 := by
        dsimp [E₀] at hUr
        rw [he', h] at hUr
        linear_combination hUr - b * hM
      have hub : u = b := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hMPos.ne')
      omega
    · apply residue_window hMPos hBpos (show 1 ≤ j by omega) hjM _ _ hUr
      · have hprod := mul_le_mul_of_nonneg_left hElo hmPos.le
        rw [hM] at hBbig
        linarith
      · have hprod := mul_le_mul_of_nonneg_left hEhi hmPos.le
        rw [hM] at hBbig
        linarith
  have hjL : j ≤ L := by
    rw [hL]
    nlinarith only [mul_nonneg (show 0 ≤ w - 1 by omega) hMPos.le, hjM]
  have hcWlo : 0 ≤ c * w ^ 2 := mul_nonneg hc (sq_nonneg w)
  have hcWhi : c * w ^ 2 ≤ 2 * L := by
    rw [hL, hM]
    nlinarith only [mul_le_mul_of_nonneg_right hcD (sq_nonneg w),
      mul_nonneg (show 0 ≤ 2 * m - w by omega) (mul_nonneg hDPos.le hwPos.le)]
  have hEscaled_lo : -(L * D) ≤ m * w * E₀ := by
    rw [hL, hM]
    nlinarith only [mul_le_mul_of_nonneg_left hElo (mul_nonneg hmPos.le hwPos.le)]
  have hEscaled_hi : m * w * E₀ ≤ L * D := by
    rw [hL, hM]
    nlinarith only [mul_le_mul_of_nonneg_left hEhi (mul_nonneg hmPos.le hwPos.le)]
  have hlo : -(L * (D + 2)) ≤ e * (c * w ^ 2 - j) - m * w * E₀ := by
    rcases heCases with h | h <;> rw [h] <;> linarith
  have hhi : e * (c * w ^ 2 - j) - m * w * E₀ ≤ L * (D + 2) := by
    rcases heCases with h | h <;> rw [h] <;> linarith
  have hvIff : v ≤ 0 ↔ c * w ^ 2 - m * j ≤ 0 := by
    refine affine_sign (z := z) hLPos ?_ ?_ hlo hhi ?_ ?_
    · exact mul_nonneg hLPos.le (show 0 ≤ D + 2 by omega)
    · linarith
    · linarith only [hV]
    · intro hzero
      rw [hzero] at hV
      apply zero_slope hm hw hDPos heLo hc hcD hb (sub_eq_zero.mp hzero)
      simpa only [hL, hM, zero_mul, zero_add] using hV
  have hrep : n = u * (B + e) + v * B := candidates_represent he (k := k) rfl rfl
  rw [positive_rep_iff hApos hBpos rfl he hu.1 hu.2 hrep]
  exact (show (¬1 ≤ v) ↔ v ≤ 0 by omega).trans
    (hvIff.trans (show c * w ^ 2 - m * j ≤ 0 ↔ c * w ^ 2 ≤ m * j by omega))

/-- The paper's positive walk starts at one. Index zero is outside the recurrence. -/
private def PositiveWalk (α β : ℤ) (w : ℕ → ℤ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → 1 ≤ w k) ∧
  (∀ k : ℕ, 1 ≤ k → w (k + 2) = α * w (k + 1) + β * w k)

private def walk (α β b a : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => b
  | 2 => a
  | k + 3 => α * walk α β b a (k + 2) + β * walk α β b a (k + 1)

def g (α β : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => α * g α β (k + 1) + β * g α β k

private theorem walk_step {α β b a : ℤ} {k : ℕ} (hk : 1 ≤ k) :
    walk α β b a (k + 2) = α * walk α β b a (k + 1) + β * walk α β b a k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rfl

private theorem walk_positive {α β b a : ℤ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hb : 1 ≤ b) (ha : 1 ≤ a) : PositiveWalk α β (walk α β b a) := by
  refine ⟨?_, fun _ => walk_step⟩
  intro k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction k using Nat.twoStepInduction with
  | zero => exact hb
  | one => exact ha
  | more k ih₀ ih₁ =>
    change 1 ≤ α * walk α β b a (k + 2) + β * walk α β b a (k + 1)
    have hprev : 1 ≤ walk α β b a (k + 1) := ih₀ (by omega)
    have hnext : 1 ≤ walk α β b a (k + 2) := ih₁ (by omega)
    have h₀ := mul_nonneg (show 0 ≤ β by omega) (show 0 ≤ walk α β b a (k + 1) by omega)
    have h₁ := mul_le_mul hα hnext (by decide : 0 ≤ (1 : ℤ)) (show 0 ≤ α by omega)
    linarith

private theorem walk_eq {α β : ℤ} {w : ℕ → ℤ} (hw : PositiveWalk α β w) (k : ℕ) :
    w (k + 1) = walk α β (w 1) (w 2) (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih₀ ih₁ =>
    rw [show k + 2 + 1 = (k + 1) + 2 by omega, hw.2 (k + 1) (by omega), ih₀, ih₁]
    rfl

/-- Equation (2.1), with `k+2` the actual one-based index. -/
private theorem walk_formula (α β b a : ℤ) (k : ℕ) :
    walk α β b a (k + 2) = a * g α β (k + 1) + β * b * g α β k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [walk, g]
  | one => simp [walk, g]; ring
  | more k ih₀ ih₁ =>
    rw [show k + 2 + 2 = (k + 2) + 2 by rfl, walk_step (by omega : 1 ≤ k + 2)]
    change α * walk α β b a ((k + 1) + 2) + β * walk α β b a (k + 2) = _
    rw [ih₀, ih₁]
    simp only [g.eq_3]
    ring

def Attains (α β : ℤ) (k : ℕ) (n : ℤ) : Prop :=
  1 ≤ k ∧ ∃ w : ℕ → ℤ, PositiveWalk α β w ∧ w k = n

theorem attains_of_le {α β n : ℤ} {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l)
    (h : Attains α β l n) : Attains α β k n := by
  obtain ⟨_, w, hw, hn⟩ := h
  let d := l - k
  refine ⟨hk, fun j => w (d + j), ⟨fun j hj => hw.1 _ (by omega), ?_⟩, ?_⟩
  · intro j hj
    simpa only [Nat.add_assoc] using hw.2 (d + j) (by omega)
  · simpa only [show d + k = l by dsimp [d]; omega] using hn

private theorem attains_iff_rep {α β n : ℤ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (k : ℕ) :
    Attains α β (k + 2) n ↔
      ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ n = a * g α β (k + 1) + β * b * g α β k := by
  constructor
  · rintro ⟨_, w, hw, hn⟩
    refine ⟨w 2, w 1, hw.1 2 (by decide), hw.1 1 (by decide), ?_⟩
    rw [← hn, show k + 2 = (k + 1) + 1 by omega, walk_eq hw, walk_formula]
  · rintro ⟨a, b, ha, hb, hn⟩
    exact ⟨by omega, walk α β b a, walk_positive hα hβ hb ha, (walk_formula _ _ _ _ _).trans hn.symm⟩

def MaxIndex (α β : ℤ) (n : ℤ) (k : ℕ) : Prop :=
  Attains α β k n ∧ ∀ l : ℕ, Attains α β l n → l ≤ k

private theorem maxIndex_iff {α β n : ℤ} {k : ℕ} :
    MaxIndex α β n k ↔ Attains α β k n ∧ ¬Attains α β (k + 1) n := by
  constructor
  · rintro ⟨hk, hmax⟩
    exact ⟨hk, fun h => (by omega : ¬k + 1 ≤ k) (hmax _ h)⟩
  · rintro ⟨hk, hn⟩
    refine ⟨hk, fun l hl => ?_⟩
    by_contra! h
    exact hn (attains_of_le (by omega) (by omega) hl)

private theorem attains_two {α β n : ℤ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hn : 1 ≤ n) :
    Attains α β 2 n :=
  ⟨by decide, walk α β 1 n, walk_positive hα hβ (by decide) hn, rfl⟩

/-- Positivity makes the set of attainable indices bounded for any fixed value. -/
private theorem attainable_index_bound {α β n : ℤ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {k : ℕ} (h : Attains α β k n) : k ≤ n.toNat + 1 := by
  obtain ⟨hk, w, hw, rfl⟩ := h
  have hw_bound (l : ℕ) : (l : ℤ) ≤ w (l + 1) := by
    induction l with
    | zero => have := hw.1 1 (by decide); simpa using (show 0 ≤ w 1 by omega)
    | succ l ih =>
      by_cases hl : l = 0
      · subst l
        exact hw.1 2 (by decide)
      · have hp := hw.1 l (by omega)
        have hn := hw.1 (l + 1) (by omega)
        have h₁ := mul_le_mul hα (le_refl (w (l + 1))) (by omega) (by omega)
        have h₂ := mul_le_mul hβ hp (by decide : 0 ≤ (1 : ℤ)) (by omega)
        change ((l + 1 : ℕ) : ℤ) ≤ w (l + 2)
        rw [hw.2 l (by omega)]
        simp only [Int.natCast_succ, one_mul] at *
        omega
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  change l + 1 ≤ (w (l + 1)).toNat + 1
  have h := hw_bound l
  omega

theorem maxIndex_exists {α β n : ℤ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hn : 1 ≤ n) :
    ∃ k, MaxIndex α β n k := by
  classical
  let k := Nat.findGreatest (fun l => Attains α β l n) (n.toNat + 1)
  have h₂ := attains_two hα hβ hn
  refine ⟨k, ?_, ?_⟩
  · exact Nat.findGreatest_spec (P := fun l => Attains α β l n)
      (attainable_index_bound hα hβ h₂) h₂
  · intro l hl
    exact Nat.le_findGreatest (P := fun l => Attains α β l n)
      (attainable_index_bound hα hβ hl) hl

def D (m : ℤ) : ℤ := m ^ 2 + 1

def G (m : ℤ) := g (m - 1) m

def H (m : ℤ) := g (m ^ 2 - 1) (m ^ 2)

def sign (t : ℕ) : ℤ := (-1 : ℤ) ^ t

theorem sign_sq (t : ℕ) : sign t * sign t = 1 := by
  rw [← pow_two, sign, ← pow_mul, mul_comm, pow_mul]
  norm_num

theorem sign_cases (t : ℕ) : sign t = 1 ∨ sign t = -1 := by
  have h : (sign t - 1) * (sign t + 1) = 0 := by linear_combination sign_sq t
  rcases mul_eq_zero.mp h with h | h
  · left; omega
  · right; omega

private theorem sign_next (t : ℕ) : sign (t + 1) = - sign t := by
  simp [sign, pow_succ]

private theorem companion_closed (r : ℤ) (t : ℕ) :
    (r + 1) * g (r - 1) r t = r ^ t - sign t := by
  induction t using Nat.twoStepInduction with
  | zero => simp [g, sign]
  | one => simp [g, sign]
  | more t ih₀ ih₁ =>
    change (r + 1) * ((r - 1) * g (r - 1) r (t + 1) + r * g (r - 1) r t) = _
    rw [pow_succ r (t + 1), pow_succ r t, sign_next (t + 1), sign_next t]
    rw [sign_next t] at ih₁
    linear_combination (r - 1) * ih₁ + r * ih₀

theorem G_closed (m : ℤ) (t : ℕ) : (m + 1) * G m t = m ^ t - sign t :=
  companion_closed m t

theorem H_closed (m : ℤ) (t : ℕ) : D m * H m t = (m ^ t) ^ 2 - sign t := by
  unfold D H
  rw [← pow_mul, Nat.mul_comm t 2, pow_mul]
  exact companion_closed (m ^ 2) t

theorem p_gap (m : ℤ) (t : ℕ) (hm : 3 ≤ m) : G m (t + 1) = m * G m t + sign t := by
  have h : (m + 1) * (G m (t + 1) - m * G m t - sign t) = 0 := by
    have h₁ := G_closed m (t + 1)
    rw [pow_succ, sign_next] at h₁
    linear_combination h₁ - m * G_closed m t
  have := (mul_eq_zero.mp h).resolve_left (by omega)
  omega

def qValue (m : ℤ) (t : ℕ) (a b : ℤ) : ℤ :=
  a * H m t + m ^ 2 * b * H m (t - 1)

theorem q_closed (m : ℤ) {t : ℕ} (ht : 1 ≤ t) (a b : ℤ) :
    D m * qValue m t a b = (a + b) * (m ^ t) ^ 2 + sign t * (D m * b - (a + b)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have h₀ := H_closed m k
  have h₁ := H_closed m (k + 1)
  change D m * (a * H m (k + 1) + m ^ 2 * b * H m k) =
    (a + b) * (m ^ (k + 1)) ^ 2 + sign (k + 1) * (D m * b - (a + b))
  rw [pow_succ m k, sign_next k] at h₁ ⊢
  unfold D at *
  linear_combination a * h₁ + m ^ 2 * b * h₀

theorem p_attains_iff {m n : ℤ} (hm : 3 ≤ m) (t : ℕ) :
    Attains (m - 1) m (t + 2) n ↔
      ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ n = a * G m (t + 1) + b * (m * G m t) := by
  rw [attains_iff_rep (by omega : 1 ≤ m - 1) (by omega : 1 ≤ m)]
  simp only [G, mul_assoc, mul_left_comm m]

theorem q_attains_iff {m n : ℤ} (hm : 3 ≤ m) {t : ℕ} (ht : 1 ≤ t) :
    Attains (m ^ 2 - 1) (m ^ 2) (t + 1) n ↔
      ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ n = qValue m t a b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hm' : 1 ≤ m ^ 2 - 1 := by nlinarith
  change Attains (m ^ 2 - 1) (m ^ 2) (k + 2) n ↔
    ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ n = a * H m (k + 1) + m ^ 2 * b * H m k
  exact attains_iff_rep hm' (show 1 ≤ m ^ 2 by nlinarith) k

theorem D_pos (m : ℤ) : 0 < D m := by unfold D; positivity

private theorem square_power (m : ℤ) (t : ℕ) : (m ^ t) ^ 2 = (m ^ 2) ^ t := by
  rw [← pow_mul, Nat.mul_comm t 2, pow_mul]

private theorem g_nonneg {α β : ℤ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (t : ℕ) :
    0 ≤ g α β t := by
  induction t using Nat.twoStepInduction with
  | zero => simp [g]
  | one => simp [g]
  | more t ih₀ ih₁ => exact add_nonneg (mul_nonneg hα ih₁) (mul_nonneg hβ ih₀)

theorem q_coeff_closed (m : ℤ) {t : ℕ} (ht : 1 ≤ t) :
    D m * (m ^ 2 * H m (t - 1)) = (m ^ t) ^ 2 + m ^ 2 * sign t := by
  have h := q_closed m ht 0 1
  simp only [qValue, zero_mul, mul_one, zero_add, one_mul] at h
  unfold D at *
  linear_combination h

private theorem p_coeff_bounds {m : ℤ} (hm : 3 ≤ m) {t : ℕ} (ht : 2 ≤ t) :
    (0 < G m (t + 1) ∧ G m (t + 1) < m ^ t) ∧
      (0 < m * G m t ∧ m * G m t < m ^ t) := by
  have hz := pow_le_pow_right₀ (show 1 ≤ m by omega) ht
  have hz' : m + 1 < m ^ t := by
    nlinarith only [hz, mul_nonneg (show 0 ≤ m - 3 by omega) (show 0 ≤ m by omega), hm]
  have hA := G_closed m (t + 1)
  rw [pow_succ, sign_next, sub_neg_eq_add] at hA
  have hB : (m + 1) * (m * G m t) = m * (m ^ t - sign t) := by
    linear_combination m * G_closed m t
  have hw : 0 < m + 1 := by omega
  have hm' : 0 < m := by omega
  have heLo : -1 ≤ sign t := by rcases sign_cases t with h | h <;> omega
  have heHi : sign t ≤ 1 := by rcases sign_cases t with h | h <;> omega
  have hAz : 0 < m ^ t * m + sign t := by
    have := mul_lt_mul_of_pos_right (show 1 < m ^ t by omega) hm'
    linarith
  have hBz := mul_pos hm' (show 0 < m ^ t - sign t by omega)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hw.le h)) (hA ▸ hAz)
  · apply lt_of_mul_lt_mul_left _ hw.le
    rw [hA]
    nlinarith only [hz', heHi, hm]
  · by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hw.le h)) (hB ▸ hBz)
  · apply lt_of_mul_lt_mul_left _ hw.le
    rw [hB]
    have := mul_le_mul_of_nonneg_left (show - sign t ≤ 1 by omega) hm'.le
    linarith

/-- Aliabadi's positive coin threshold for consecutive coefficients. -/
theorem positive_coin_of_gap {A B e n : ℤ} (hA : 0 < A) (hB : 0 < B)
    (hgap : A = B + e) (he : e * e = 1) (hn : A * B < n) :
    ∃ u v : ℤ, 1 ≤ u ∧ 1 ≤ v ∧ n = u * A + v * B := by
  let k := (e * n - 1) / B
  let u := (e * n - 1) % B + 1
  let v := e * k - u
  have hu₀ := Int.emod_nonneg (e * n - 1) hB.ne'
  have hu₁ := Int.emod_lt_of_pos (e * n - 1) hB
  have hu : 1 ≤ u := by dsimp [u]; omega
  have huB : u ≤ B := by dsimp [u]; omega
  have hdiv := Int.emod_add_ediv_mul (e * n - 1) B
  change (e * n - 1) % B + k * B = e * n - 1 at hdiv
  have hu' : u = e * n - k * B := by dsimp [u]; linarith
  have hrep : n = u * A + v * B := by
    rw [hgap]
    exact candidates_represent he hu' rfl
  refine ⟨u, v, hu, ?_, hrep⟩
  by_contra! hv
  have huA := mul_le_mul_of_nonneg_right huB hA.le
  have hvB := mul_nonpos_of_nonpos_of_nonneg (show v ≤ 0 by omega) hB.le
  linarith

/-- Theorem 1.2 specialized to the parameters of Question 6.2. -/
theorem bounded_seed_coverage {m a b : ℤ} (hm : 3 ≤ m) {t : ℕ} (ht : 2 ≤ t)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : ¬ Attains (m - 1) m (t + 2) (qValue m t a b)) :
    a + b ≤ D m := by
  by_contra! hc
  let X := (m ^ t) ^ 2
  let U := G m (t + 1)
  let V := m * G m t
  have hD := D_pos m
  have hm₂ : 0 < m ^ 2 := by positivity
  have hX : 0 < X := by dsimp [X]; positivity
  have ⟨⟨hU, hUz⟩, ⟨hV, hVz⟩⟩ := p_coeff_bounds hm ht
  have hUV : U * V < X := by
    unfold X U V
    rw [pow_two]
    exact mul_lt_mul'' hUz hVz hU.le hV.le
  have hbig : X < qValue m t a b := by
    rcases eq_or_lt_of_le ht with rfl | ht'
    · have h₀ : 0 ≤ m ^ 2 - 1 := by nlinarith
      have h₁ := mul_le_mul_of_nonneg_right (show D m + 1 ≤ a + b by omega) h₀
      have h₂ := mul_le_mul_of_nonneg_left (show m ^ 2 - 1 ≤ m ^ 2 by omega)
        (show 0 ≤ b by omega)
      change X < a * ((m ^ 2 - 1) * 1 + m ^ 2 * 0) + m ^ 2 * b * 1
      unfold X D at *
      nlinarith only [h₁, h₂, show 2 < m ^ 2 by nlinarith]
    · have hXp : (m ^ 2) ^ 3 ≤ X := by
        unfold X
        rw [square_power m t]
        exact pow_le_pow_right₀ (by nlinarith) (by omega)
      have hXlarge : m ^ 2 * (D m + 1) < X := by
        have hquad : D m + 1 < (m ^ 2) ^ 2 := by
          unfold D
          have := mul_pos hm₂ (show 0 < m ^ 2 - 2 by nlinarith)
          nlinarith only [this, hm₂, show 2 < m ^ 2 by nlinarith]
        linarith only [hXp, mul_lt_mul_of_pos_left hquad hm₂]
      have hXm : 0 ≤ X - m ^ 2 := by
        have := mul_nonneg hm₂.le (show 0 ≤ D m by omega)
        linarith
      have heLo : -1 ≤ sign t := by rcases sign_cases t with h | h <;> omega
      have heHi : sign t ≤ 1 := by rcases sign_cases t with h | h <;> omega
      have hC₁ : X - m ^ 2 ≤ D m * H m t := by
        rw [H_closed]
        dsimp [X]
        linarith only [heHi, show 1 ≤ m ^ 2 by nlinarith]
      have hC₂ : X - m ^ 2 ≤ D m * (m ^ 2 * H m (t - 1)) := by
        rw [q_coeff_closed m (by omega)]
        dsimp [X]
        nlinarith only [mul_le_mul_of_nonneg_left heLo hm₂.le]
      have han := mul_le_mul_of_nonneg_left hC₁ (show 0 ≤ a by omega)
      have hbn := mul_le_mul_of_nonneg_left hC₂ (show 0 ≤ b by omega)
      have hcnt := mul_le_mul_of_nonneg_right (show D m + 1 ≤ a + b by omega) hXm
      apply lt_of_mul_lt_mul_left _ hD.le
      unfold qValue
      nlinarith only [han, hbn, hcnt, hXlarge]
  exact hn ((p_attains_iff hm t).mpr
    (positive_coin_of_gap hU hV (p_gap m t hm) (sign_sq t) (hUV.trans hbig)))

def BoundedSeed (m a b : ℤ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ D m

private theorem seed_offset_bounds {m a b : ℤ} (hm : 3 ≤ m) (h : BoundedSeed m a b) :
    0 ≤ D m * b - (a + b) ∧ D m * b - (a + b) ≤ m ^ 4 - 1 := by
  obtain ⟨ha, hb, hab⟩ := h
  have hD := D_pos m
  have hb' : b ≤ m ^ 2 := by unfold D at hab; omega
  constructor
  · have := mul_le_mul_of_nonneg_left hb hD.le
    linarith
  · unfold D
    have := mul_le_mul_of_nonneg_left hb' (show 0 ≤ m ^ 2 by positivity)
    nlinarith only [this, ha]

theorem q_size_bounds {m a b : ℤ} (hm : 3 ≤ m) {t : ℕ} (ht : 2 ≤ t)
    (h : BoundedSeed m a b) :
    (m ^ t) ^ 2 ≤ D m * qValue m t a b ∧
      qValue m t a b ≤ (m ^ t) ^ 2 + m ^ 2 - 1 ∧ qValue m t a b ≤ 2 * (m ^ t) ^ 2 := by
  have hD := D_pos m
  have hX : m ^ 4 ≤ (m ^ t) ^ 2 := by
    rw [square_power m t, show m ^ 4 = (m ^ 2) ^ 2 by ring]
    exact pow_le_pow_right₀ (show 1 ≤ m ^ 2 by nlinarith) ht
  have hXm : m ^ 2 - 1 ≤ (m ^ t) ^ 2 := by
    nlinarith only [hX, mul_nonneg (sq_nonneg m) (show 0 ≤ m ^ 2 - 1 by nlinarith)]
  have ⟨hlo, hhi⟩ := seed_offset_bounds hm h
  have hmin := mul_le_mul_of_nonneg_right (show 2 ≤ a + b by obtain ⟨ha, hb, _⟩ := h; omega)
    (sq_nonneg (m ^ t))
  have hmax := mul_le_mul_of_nonneg_right h.2.2 (sq_nonneg (m ^ t))
  have hf := q_closed m (by omega : 1 ≤ t) a b
  have hoff : sign t * (D m * b - (a + b)) ≤ D m * (m ^ 2 - 1) := by
    rcases sign_cases t with he | he <;> rw [he] <;> unfold D at * <;>
      nlinarith only [hlo, hhi, show 0 ≤ m ^ 4 - 1 by
        nlinarith only [hX, show 1 ≤ (m ^ 2) ^ 2 by nlinarith [sq_nonneg (m ^ 2 - 1)]]]
  have hupper : qValue m t a b ≤ (m ^ t) ^ 2 + m ^ 2 - 1 := by
    apply le_of_mul_le_mul_left _ hD
    nlinarith only [hf, hmax, hoff]
  refine ⟨?_, hupper, by linarith only [hupper, hXm]⟩
  rcases sign_cases t with he | he <;> rw [he] at hf <;>
    linarith only [hf, hX, hlo, hhi, hmin]

theorem q_bounded_max {m a b : ℤ} (hm : 3 ≤ m) {t : ℕ} (ht : 2 ≤ t)
    (h : BoundedSeed m a b) : MaxIndex (m ^ 2 - 1) (m ^ 2) (qValue m t a b) (t + 1) := by
  rw [maxIndex_iff]
  refine ⟨(q_attains_iff hm (by omega)).mpr ⟨a, b, h.1, h.2.1, rfl⟩, ?_⟩
  intro hNext
  obtain ⟨a', b', ha', hb', hn⟩ := (q_attains_iff hm (t := t + 1) (by omega)).mp hNext
  have hD := D_pos m
  have hmin : qValue m (t + 1) 1 1 ≤ qValue m (t + 1) a' b' := by
    unfold qValue
    have h₀ := g_nonneg (show 0 ≤ m ^ 2 - 1 by nlinarith) (sq_nonneg m) (t + 1)
    have h₁ := g_nonneg (show 0 ≤ m ^ 2 - 1 by nlinarith) (sq_nonneg m) (t + 1 - 1)
    have hl := mul_le_mul_of_nonneg_right ha' h₀
    have hr := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hb' h₁) (sq_nonneg m)
    unfold H
    nlinarith only [hl, hr]
  have hbound := (q_size_bounds hm ht h).2.1
  have hX : (m ^ 2) ^ 2 ≤ (m ^ t) ^ 2 := by
    rw [square_power m t]
    exact pow_le_pow_right₀ (show 1 ≤ m ^ 2 by nlinarith) ht
  have heHi : sign t ≤ 1 := by rcases sign_cases t with he | he <;> omega
  have hgap : 0 < (m ^ 2 - 1) * ((m ^ t) ^ 2 - sign t - D m) := by
    have hm₂ : 3 ≤ m ^ 2 := by nlinarith
    refine mul_pos (show 0 < m ^ 2 - 1 by omega) ?_
    unfold D
    have hsmall : m ^ 2 + 2 < (m ^ 2) ^ 2 := by
      have hprod := mul_nonneg (show 0 ≤ m ^ 2 - 3 by omega) (sq_nonneg m)
      nlinarith only [hprod, hm₂]
    linarith only [hX, heHi, hsmall]
  have hnext := q_closed m (by omega : 1 ≤ t + 1) 1 1
  rw [pow_succ m t, sign_next t] at hnext
  have hx := mul_le_mul_of_nonneg_left hbound hD.le
  have hy := mul_le_mul_of_nonneg_left (hmin.trans_eq hn.symm) hD.le
  unfold D at *
  nlinarith only [hnext, hx, hy, hgap]

theorem q_bounded_injective {m a b a' b' : ℤ} (hm : 3 ≤ m) {t t' : ℕ}
    (ht : 2 ≤ t) (ht' : 2 ≤ t') (h : BoundedSeed m a b) (h' : BoundedSeed m a' b')
    (heq : qValue m t a b = qValue m t' a' b') : t = t' ∧ a = a' ∧ b = b' := by
  have hmax := q_bounded_max hm ht h
  have hmax' := q_bounded_max hm ht' h'
  rw [← heq] at hmax'
  have htEq : t = t' := by
    have h₀ := hmax.2 _ hmax'.1
    have h₁ := hmax'.2 _ hmax.1
    omega
  subst t'
  refine ⟨rfl, ?_⟩
  have ⟨hlo, hhi⟩ := seed_offset_bounds hm h
  have ⟨hlo', hhi'⟩ := seed_offset_bounds hm h'
  have hX : m ^ 4 ≤ (m ^ t) ^ 2 := by
    rw [square_power m t, show m ^ 4 = (m ^ 2) ^ 2 by ring]
    exact pow_le_pow_right₀ (show 1 ≤ m ^ 2 by nlinarith) ht
  have h₀ := q_closed m (by omega : 1 ≤ t) a b
  have h₁ := q_closed m (by omega : 1 ≤ t) a' b'
  rw [heq] at h₀
  have hdiff : (a + b - (a' + b')) * (m ^ t) ^ 2 =
      sign t * ((D m * b' - (a' + b')) - (D m * b - (a + b))) := by
    linear_combination h₁ - h₀
  have hₛ : a + b = a' + b' := by
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hl | hr
    · have hprod := mul_le_mul_of_nonneg_right (show a + b - (a' + b') ≤ -1 by omega)
        (sq_nonneg (m ^ t))
      rcases sign_cases t with he | he <;> rw [he] at hdiff <;>
        linarith only [hdiff, hprod, hX, hlo, hhi, hlo', hhi']
    · have hprod := mul_le_mul_of_nonneg_right (show 1 ≤ a + b - (a' + b') by omega)
        (sq_nonneg (m ^ t))
      rcases sign_cases t with he | he <;> rw [he] at hdiff <;>
        linarith only [hdiff, hprod, hX, hlo, hhi, hlo', hhi']
  rw [hₛ] at hdiff
  have hbEq : b = b' := by
    have hz : D m * (b' - b) = 0 := by
      rcases sign_cases t with he | he <;> rw [he] at hdiff <;> linarith only [hdiff]
    have := (mul_eq_zero.mp hz).resolve_left (D_pos m).ne'
    omega
  exact ⟨by omega, hbEq⟩

end AliabadiQ62
