/- GID: D5/S3/Analytic/PetojevicTamura/Dynamics/UniformCoalescence
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform Coalescence. -/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace UniformCoalescence

/-- Leen's oriented state has entries related by `Y = 3 ^ level * X + offset`. -/
structure PairState where
  level : ℕ
  offset : ℤ
deriving DecidableEq

/-- The label is the parity of the current oriented base entry. -/
def step : PairState → Bool → PairState
  | ⟨level, offset⟩, oddBase =>
    if offset % 2 = 0 then
      if oddBase then ⟨level, (3 * offset + 1 - 3 ^ level) / 2⟩
      else ⟨level, offset / 2⟩
    else if oddBase then
      match level with
      | 0 => ⟨1, (1 - 3 * offset) / 2⟩
      | level + 1 => ⟨level, (offset - 3 ^ level) / 2⟩
    else ⟨level + 1, (3 * offset + 1) / 2⟩

noncomputable def normalizedOffset (s : PairState) : ℝ :=
  (s.offset : ℝ) / 3 ^ s.level

noncomputable def offsetMoment (s : PairState) : ℝ :=
  Real.sqrt |normalizedOffset s|

noncomputable def mean (f : PairState → ℝ) : ℕ → PairState → ℝ
  | 0, s => f s
  | n + 1, s => (mean f n (step s false) + mean f n (step s true)) / 2

private theorem three_pow_mod_two (level : ℕ) : (3 : ℤ) ^ level % 2 = 1 := by
  induction level with
  | zero => decide
  | succ level ih => rw [pow_succ, Int.mul_emod, ih]; decide

private theorem cast_half (x : ℤ) (h : x % 2 = 0) :
    ((x / 2 : ℤ) : ℝ) = (x : ℝ) / 2 := by
  have hx : 2 * (x / 2) = x := by omega
  have hx' : (2 : ℝ) * ((x / 2 : ℤ) : ℝ) = (x : ℝ) := by exact_mod_cast hx
  linarith

private theorem half_pow (x : ℤ) (level : ℕ) (h : x % 2 = 0) :
    normalizedOffset ⟨level, x / 2⟩ = (x : ℝ) / (2 * 3 ^ level) := by
  change ((x / 2 : ℤ) : ℝ) / 3 ^ level = _
  rw [cast_half _ h]
  ring

/-- The even-base branch contracts by 1/2. The odd-base branch has
multiplier 3/2, except for the level-zero swap, where it is -1/2. -/
private theorem normalized_branches (s : PairState) :
    (|normalizedOffset (step s false)| ≤ (1/2 : ℝ) * |normalizedOffset s| + 1/2 ∧
     |normalizedOffset (step s true)| ≤ (3/2 : ℝ) * |normalizedOffset s| + 1/2) := by
  have affine {x a b : ℝ} (hb : |b| ≤ 1/2) : |a * x + b| ≤ |a| * |x| + 1/2 := by
    calc
      |a * x + b| ≤ |a * x| + |b| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; linarith
  have pow_one_le (level : ℕ) : (1 : ℝ) ≤ 3 ^ level :=
    one_le_pow₀ (by norm_num)
  have small (level : ℕ) : |(1 : ℝ) / (2 * 3 ^ level)| ≤ 1/2 := by
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity)).2
    linarith [pow_one_le level]
  have evenCorrection (level : ℕ) : |(1 : ℝ) / (2 * 3 ^ level) - 1/2| ≤ 1/2 := by
    apply abs_le.mpr
    have h := small level
    have hp : 0 ≤ (1 : ℝ) / (2 * 3 ^ level) := by positivity
    rw [abs_of_nonneg hp] at h
    constructor <;> linarith
  rcases s with ⟨level, offset⟩
  by_cases he : offset % 2 = 0
  · have h0 : normalizedOffset (step ⟨level, offset⟩ false) =
        1/2 * normalizedOffset ⟨level, offset⟩ + 0 := by
      simp only [step, he, ite_true, Bool.false_eq_true, ite_false]
      rw [half_pow _ _ he]
      unfold normalizedOffset
      ring
    have h1 : normalizedOffset (step ⟨level, offset⟩ true) =
        3/2 * normalizedOffset ⟨level, offset⟩ + (1 / (2 * 3 ^ level) - 1/2) := by
      have hp := three_pow_mod_two level
      have he' : (3 * offset + 1 - 3 ^ level) % 2 = 0 := by omega
      simp only [step, he, ite_true]
      rw [half_pow _ _ he']
      unfold normalizedOffset
      push_cast
      field_simp
      ring
    rw [h0, h1]
    constructor
    · simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] using
        (affine (x := normalizedOffset ⟨level, offset⟩) (a := 1/2) (b := 0) (by norm_num))
    · simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3/2)] using
        (affine (x := normalizedOffset ⟨level, offset⟩) (a := 3/2) (evenCorrection level))
  · have ho : offset % 2 = 1 := by omega
    have h0 : normalizedOffset (step ⟨level, offset⟩ false) =
        1/2 * normalizedOffset ⟨level, offset⟩ + 1 / (2 * 3 ^ (level + 1)) := by
      have he' : (3 * offset + 1) % 2 = 0 := by omega
      simp only [step, he, ite_false, Bool.false_eq_true]
      rw [half_pow _ _ he']
      unfold normalizedOffset
      push_cast
      rw [pow_succ]
      ring
    have hb0 := affine (x := normalizedOffset ⟨level, offset⟩) (a := 1/2) (small (level + 1))
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2), ← h0] at hb0
    cases level with
    | zero =>
      refine ⟨hb0, ?_⟩
      have h1 : normalizedOffset (step ⟨0, offset⟩ true) =
          (-1/2) * normalizedOffset ⟨0, offset⟩ + 1/6 := by
        have he' : (1 - 3 * offset) % 2 = 0 := by omega
        simp only [step, he, ite_false, ite_true]
        rw [half_pow _ _ he']
        unfold normalizedOffset
        push_cast
        norm_num
        ring
      rw [h1]
      have hb := affine (x := normalizedOffset ⟨0, offset⟩) (a := -1/2) (b := 1/6)
        (by norm_num)
      rw [abs_of_nonpos (by norm_num : (-1/2 : ℝ) ≤ 0)] at hb
      linarith [abs_nonneg (normalizedOffset ⟨0, offset⟩)]
    | succ level =>
      refine ⟨hb0, ?_⟩
      have h1 : normalizedOffset (step ⟨level + 1, offset⟩ true) =
          3/2 * normalizedOffset ⟨level + 1, offset⟩ - 1/2 := by
        have hp := three_pow_mod_two level
        have he' : (offset - 3 ^ level) % 2 = 0 := by omega
        simp only [step, he, ite_false, ite_true]
        rw [half_pow _ _ he']
        unfold normalizedOffset
        push_cast
        rw [pow_succ]
        field_simp
      rw [h1, sub_eq_add_neg]
      simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3/2)] using
        (affine (x := normalizedOffset ⟨level + 1, offset⟩) (a := 3/2) (b := -(1/2))
          (by norm_num))

private theorem sqrt_bound {x y a : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a)
    (h : x ≤ a * y + 1/2) : Real.sqrt x ≤ Real.sqrt a * Real.sqrt y + 1 := by
  apply (Real.sqrt_le_sqrt h).trans
  have hp : 0 ≤ Real.sqrt a * Real.sqrt y := by positivity
  have hsq : (Real.sqrt a * Real.sqrt y) ^ 2 = a * y := by
    rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hy]
  exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

/-- One-step contraction of the square-root moment in physical shortcut time. -/
theorem offset_drift (s : PairState) :
    mean offsetMoment 1 s ≤ (31/32 : ℝ) * offsetMoment s + 1 := by
  have half : Real.sqrt (1/2 : ℝ) ≤ 17/24 :=
    Real.sqrt_le_iff.2 (by norm_num)
  have threeHalf : Real.sqrt (3/2 : ℝ) ≤ 49/40 :=
    Real.sqrt_le_iff.2 (by norm_num)
  have hm : 0 ≤ offsetMoment s := Real.sqrt_nonneg _
  have combine (p q : PairState) (hp : |normalizedOffset p| ≤
      (1/2 : ℝ) * |normalizedOffset s| + 1/2)
      (hq : |normalizedOffset q| ≤ (3/2 : ℝ) * |normalizedOffset s| + 1/2) :
      (offsetMoment p + offsetMoment q) / 2 ≤ (31/32 : ℝ) * offsetMoment s + 1 := by
    have hp' := (sqrt_bound (abs_nonneg _) (by norm_num) hp).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right half hm) 1)
    have hq' := (sqrt_bound (abs_nonneg _) (by norm_num) hq).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right threeHalf hm) 1)
    change offsetMoment p ≤ 17/24 * offsetMoment s + 1 at hp'
    change offsetMoment q ≤ 49/40 * offsetMoment s + 1 at hq'
    linarith
  change (offsetMoment (step s false) + offsetMoment (step s true)) / 2 ≤ _
  exact combine _ _ (normalized_branches s).1 (normalized_branches s).2

noncomputable def levelSquare (s : PairState) : ℝ := (s.level : ℝ) ^ 2

/-- The squared-level increment averages to 0 on even offsets and 1 on odd offsets. -/
theorem level_square_step (s : PairState) :
    mean levelSquare 1 s = levelSquare s + if s.offset % 2 = 0 then 0 else 1 := by
  rcases s with ⟨level, offset⟩
  by_cases he : offset % 2 = 0
  · simp [mean, step, he, levelSquare]
  · cases level with
    | zero => norm_num [mean, step, he, levelSquare]
    | succ level =>
      simp [mean, step, he, levelSquare, Nat.cast_add]
      ring

private theorem offset_moment_centered (n : ℕ) (s : PairState) :
    mean offsetMoment n s ≤ (31/32 : ℝ) ^ n * (offsetMoment s - 32) + 32 := by
  induction n generalizing s with
  | zero => simp [mean]
  | succ n ih =>
    have hpow : 0 ≤ (31/32 : ℝ) ^ n := by positivity
    have hstep := mul_le_mul_of_nonneg_left (offset_drift s) hpow
    change (mean offsetMoment n (step s false) + mean offsetMoment n (step s true)) / 2 ≤ _
    change (31/32 : ℝ) ^ n * ((offsetMoment (step s false) +
      offsetMoment (step s true)) / 2) ≤ _ at hstep
    rw [pow_succ]
    linarith [ih (step s false), ih (step s true)]

/-- Iterated moment bound on the finite fair binary tree. -/
theorem offset_moment_bound (n : ℕ) (s : PairState) :
    mean offsetMoment n s ≤ (31/32 : ℝ) ^ n * offsetMoment s + 32 := by
  have hp : 0 ≤ (31/32 : ℝ) ^ n := by positivity
  linarith [offset_moment_centered n s]

theorem level_square_bound (n : ℕ) (s : PairState) :
    mean levelSquare n s ≤ levelSquare s + n := by
  induction n generalizing s with
  | zero => simp [mean]
  | succ n ih =>
    have hs := level_square_step s
    change (levelSquare (step s false) + levelSquare (step s true)) / 2 =
      levelSquare s + _ at hs
    change (mean levelSquare n (step s false) + mean levelSquare n (step s true)) / 2 ≤ _
    push_cast
    split at hs <;> linarith [ih (step s false), ih (step s true)]

/-- A common burn length for every integer shift of absolute size at most H. -/
def burnLength (H : ℕ) : ℕ := 24 * Nat.clog 2 (H + 1)

theorem logarithmic_burn_in (H : ℕ) (d : ℤ) (hd : d.natAbs ≤ H) :
    mean offsetMoment (burnLength H) ⟨0, d⟩ ≤ 33 ∧
    mean levelSquare (burnLength H) ⟨0, d⟩ ≤ burnLength H := by
  set k := Nat.clog 2 (H + 1) with hk
  have hpow : H + 1 ≤ 2 ^ k := Nat.le_pow_clog (by decide) _
  have hd' : ((d.natAbs : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.add_le_add_right hd 1).trans hpow
  have ha : (1 : ℝ) ≤ (d.natAbs : ℝ) + 1 := by
    have : 0 ≤ (d.natAbs : ℝ) := by positivity
    linarith
  have hmoment : offsetMoment ⟨0, d⟩ ≤ (2 : ℝ) ^ k := by
    have habs : |(d : ℝ)| = (d.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    simp only [offsetMoment, normalizedOffset, pow_zero, div_one, habs]
    apply le_trans _ hd'
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (d.natAbs : ℝ)]⟩
  have hcoeff : (31/32 : ℝ) ^ 24 ≤ 1/2 := by norm_num
  have hgeom : (31/32 : ℝ) ^ burnLength H ≤ (1/2 : ℝ) ^ k := by
    change (31/32 : ℝ) ^ (24 * k) ≤ _
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hcoeff _
  have hprod : (31/32 : ℝ) ^ burnLength H * offsetMoment ⟨0, d⟩ ≤ 1 := by
    calc
      _ ≤ (1/2 : ℝ) ^ k * 2 ^ k :=
        mul_le_mul hgeom hmoment (Real.sqrt_nonneg _) (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  constructor
  · linarith [offset_moment_bound (burnLength H) ⟨0, d⟩]
  · simpa [levelSquare] using level_square_bound (burnLength H) ⟨0, d⟩

private theorem mean_comp (f : PairState → ℝ) (m n : ℕ) (s : PairState) :
    mean f (m + n) s = mean (mean f n) m s := by
  induction m generalizing s with
  | zero => simp [mean]
  | succ m ih => simp only [Nat.succ_add, mean, ih]

private theorem mean_le_mean {f g : PairState → ℝ} (h : ∀ s, f s ≤ g s)
    (n : ℕ) (s : PairState) : mean f n s ≤ mean g n s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih => simp only [mean]; linarith [ih (step s false), ih (step s true)]

private theorem mean_budget (a b : PairState → ℝ) (C : ℝ) (n : ℕ) (s : PairState) :
    mean (fun x => C * (a x + 1 + b x)) n s = C * (mean a n s + 1 + mean b n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [mean, ih]; ring

private theorem mean_level_sq_le (n : ℕ) (s : PairState) :
    (mean (fun x => (x.level : ℝ)) n s) ^ 2 ≤ mean levelSquare n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [mean]
    let u := mean (fun x => (x.level : ℝ)) n (step s false)
    let v := mean (fun x => (x.level : ℝ)) n (step s true)
    change ((u + v) / 2)^2 ≤ _
    nlinarith [ih (step s false), ih (step s true), sq_nonneg (u - v)]

def absorbed : PairState := ⟨0, 0⟩

/-- Probability mass of unabsorbed leaves, with the absorbed state held fixed by `step`. -/
noncomputable def survival (n : ℕ) (s : PairState) : ℝ :=
  mean (fun x => if x = absorbed then 0 else 1) n s

/-- The remaining state estimate needed from Leen's Lemma 2.10.
This composition uses neither stopped processes nor asymptotic results. -/
theorem survival_after_burn (C : ℝ) (hC : 0 ≤ C)
    (tail : ∀ (s : PairState) (t : ℕ), 1 ≤ t →
      survival t s ≤ C * ((s.level : ℝ) + 1 + offsetMoment s) / Real.sqrt t)
    (H : ℕ) (d : ℤ) (hd : d.natAbs ≤ H) (t : ℕ) (ht : 1 ≤ t) :
    survival (burnLength H + t) ⟨0, d⟩ ≤
      C * (Real.sqrt (burnLength H : ℝ) + 34) / Real.sqrt t := by
  let n := burnLength H
  let s : PairState := ⟨0, d⟩
  let level : PairState → ℝ := fun x => x.level
  let scale := C / Real.sqrt t
  have hscale : 0 ≤ scale := div_nonneg hC (Real.sqrt_nonneg _)
  have htail (x : PairState) : survival t x ≤ scale * (level x + 1 + offsetMoment x) := by
    convert tail x t ht using 1
    unfold scale level
    ring
  obtain ⟨hmo, hsq⟩ := logarithmic_burn_in H d hd
  have hlev : mean level n s ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le ((mean_level_sq_le n s).trans hsq)
  change survival (n + t) s ≤ _
  calc
    _ = mean (survival t) n s := mean_comp _ _ _ _
    _ ≤ mean (fun x => scale * (level x + 1 + offsetMoment x)) n s :=
      mean_le_mean htail n s
    _ = scale * (mean level n s + 1 + mean offsetMoment n s) := mean_budget _ _ _ _ _
    _ ≤ scale * (Real.sqrt n + 34) :=
      mul_le_mul_of_nonneg_left (by dsimp [n, s] at *; linarith) hscale
    _ = _ := by dsimp [scale, n]; ring

/-- Conditional all-shifts statement with one depth for the entire window. -/
theorem uniform_depth_of_state_tail (C : ℝ) (hC : 0 ≤ C)
    (tail : ∀ (s : PairState) (t : ℕ), 1 ≤ t →
      survival t s ≤ C * ((s.level : ℝ) + 1 + offsetMoment s) / Real.sqrt t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (H : ℕ) (d : ℤ), d.natAbs ≤ H →
      survival (burnLength H + M * (burnLength H + 1)) ⟨0, d⟩ ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((35 * C / ε) ^ 2)
  let M := m + 1
  have hM : 1 ≤ M := by omega
  have hroot : 35 * C / ε ≤ Real.sqrt (M : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact hm.trans (by exact_mod_cast Nat.le_succ m)
  have hscale : 35 * C ≤ ε * Real.sqrt (M : ℝ) := by
    have := (div_le_iff₀ hε).1 hroot
    linarith
  refine ⟨M, hM, ?_⟩
  intro H d hd
  let b := burnLength H
  have ht : 1 ≤ M * (b + 1) := by
    exact Nat.mul_pos (by omega) (Nat.succ_pos b)
  have hbase : (1 : ℝ) ≤ Real.sqrt ((b : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) b])
  have hnum : Real.sqrt (b : ℝ) + 34 ≤ 35 * Real.sqrt ((b : ℝ) + 1) := by
    have hb := Real.sqrt_le_sqrt (show (b : ℝ) ≤ (b : ℝ) + 1 by linarith)
    linarith
  apply (survival_after_burn C hC tail H d hd _ ht).trans
  have hden : 0 < Real.sqrt ((M * (b + 1) : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  apply (div_le_iff₀ hden).2
  push_cast
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ M)]
  calc
    _ ≤ C * (35 * Real.sqrt ((b : ℝ) + 1)) := mul_le_mul_of_nonneg_left hnum hC
    _ = (35 * C) * Real.sqrt ((b : ℝ) + 1) := by ring
    _ ≤ (ε * Real.sqrt (M : ℝ)) * Real.sqrt ((b : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg _)
    _ = _ := by ring

private theorem survival_le_one (n : ℕ) (s : PairState) : survival n s ≤ 1 := by
  induction n generalizing s with
  | zero => unfold survival mean; split <;> norm_num
  | succ n ih =>
    change (survival n (step s false) + survival n (step s true)) / 2 ≤ 1
    linarith [ih (step s false), ih (step s true)]

private theorem survival_succ_le (n : ℕ) (s : PairState) : survival (n + 1) s ≤ survival n s := by
  induction n generalizing s with
  | zero =>
    by_cases hs : s = absorbed
    · subst s
      change ((0 : ℝ) + 0) / 2 ≤ 0
      norm_num
    · change survival 1 s ≤ if s = absorbed then 0 else 1
      rw [ite_eq_right hs]
      exact survival_le_one 1 s
  | succ n ih =>
    change (survival (n + 1) (step s false) + survival (n + 1) (step s true)) / 2 ≤
      (survival n (step s false) + survival n (step s true)) / 2
    linarith [ih (step s false), ih (step s true)]

private theorem survival_le_of_le {t u : ℕ} (h : t ≤ u) (s : PairState) :
    survival u s ≤ survival t s := by
  induction u, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (survival_succ_le k s).trans ih

/-- Probability of avoiding the target at times 0 through n, including both ends. -/
noncomputable def avoid (F : PairState → Prop) [DecidablePred F] : ℕ → PairState → ℝ
  | 0, s => if F s then 0 else 1
  | n + 1, s => if F s then 0 else (avoid F n (step s false) + avoid F n (step s true)) / 2

/-- Split survival by whether the path hits the target by time m.
A common post-hit bound from the target suffices. -/
theorem survival_le_avoid_add (F : PairState → Prop) [DecidablePred F]
    (m t : ℕ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ s, F s → survival t s ≤ B)
    (s : PairState) : survival (m + t) s ≤ avoid F m s + B := by
  induction m generalizing s with
  | zero =>
    by_cases hs : F s
    · simpa [avoid, hs] using hF s hs
    · simp only [Nat.zero_add, avoid, ite_eq_right hs]
      linarith [survival_le_one t s]
  | succ m ih =>
    by_cases hs : F s
    · simpa [avoid, hs] using
        (survival_le_of_le (Nat.le_add_left t (m + 1)) s).trans (hF s hs)
    · rw [Nat.succ_add]
      change (survival (m + t) (step s false) + survival (m + t) (step s true)) / 2 ≤
        avoid F (m + 1) s + B
      simp only [avoid, ite_eq_right hs]
      linarith [ih (step s false), ih (step s true)]

end UniformCoalescence
