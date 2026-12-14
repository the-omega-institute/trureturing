/- GID: D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion
   generality: G
   mirror-B: D5/B/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp denominator and stable inversion of four consecutive signed Chebyshev readings. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Consecutive signed Chebyshev readouts

The four readings start at index `n`, so the center of the first triple is `k = n + 1`.
The maximum absolute central reading has sharp floor `sin (π / (4*k + 2))`.
The two central recurrence equations give an inverse with a certified measured pivot.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial Real

namespace D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion

/-- The signed top-left readout at index `j`. -/
def reading (j : ℕ) (x : ℝ) : ℝ := (Chebyshev.T ℝ (j : ℤ)).eval x

/-- The four signed readings beginning at index `n`. -/
def block (n : ℕ) (x : ℝ) (i : Fin 4) : ℝ := reading (n + i.val) x

/-- The larger absolute reading at indices `n+1` and `n+2`. -/
def pivotMagnitude (r : Fin 4 → ℝ) : ℝ := max |r 1| |r 2|

/-- Choose the central reading of greater measured magnitude, with ties going to index `1`. -/
def estimate (r : Fin 4 → ℝ) : ℝ :=
  if |r 2| ≤ |r 1| then (r 0 + r 2) / (2 * r 1) else (r 1 + r 3) / (2 * r 2)

/-- The common absolute phase residual at the two extremal points. -/
def halfSpacing (n : ℕ) : ℝ := π / (4 * ((n : ℝ) + 1) + 2)

/-- The sharp floor for the pivot magnitude. -/
def pivotFloor (n : ℕ) : ℝ := sin (halfSpacing n)

private theorem halfSpacing_pos (n : ℕ) : 0 < halfSpacing n := by
  unfold halfSpacing
  positivity

private theorem halfSpacing_lt (n : ℕ) : halfSpacing n < π / 2 := by
  unfold halfSpacing
  have hn : (0 : ℝ) ≤ n := by positivity
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg hn pi_pos.le, pi_pos]

private theorem pivotFloor_pos (n : ℕ) : 0 < pivotFloor n :=
  sin_pos_of_pos_of_lt_pi (halfSpacing_pos n) (by linarith [halfSpacing_lt n, pi_pos])

private theorem reading_cos (j : ℕ) (θ : ℝ) :
    reading j (cos θ) = cos ((j : ℝ) * θ) := by
  simp [reading, Chebyshev.T_real_cos]

private theorem reading_neg (j : ℕ) (x : ℝ) :
    reading j (-x) = ((j : ℤ).negOnePow : ℝ) * reading j x :=
  Chebyshev.T_eval_neg ℝ _ x

private theorem abs_reading_neg (j : ℕ) (x : ℝ) :
    |reading j (-x)| = |reading j x| := by
  simp [reading_neg, abs_mul]

private theorem recurrence (j : ℕ) (x : ℝ) :
    reading j x + reading (j + 2) x = 2 * x * reading (j + 1) x := by
  simp only [reading, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Chebyshev.T_add_two,
    eval_sub, eval_mul, eval_X, eval_ofNat]
  ring

private theorem block_recurrences (n : ℕ) (x : ℝ) :
    block n x 0 + block n x 2 = 2 * x * block n x 1 ∧
    block n x 1 + block n x 3 = 2 * x * block n x 2 :=
  ⟨recurrence n x, recurrence (n + 1) x⟩

private theorem abs_cos_int_shift (u : ℝ) (j : ℤ) :
    |cos (u + (j : ℝ) * π)| = |cos u| := by
  rw [cos_add_int_mul_pi, abs_mul, abs_zpow]
  simp

private theorem abs_cos_half_shift (u : ℝ) (j : ℤ) (hu : |u| ≤ π / 2) :
    |cos (u + ((j : ℝ) + 1 / 2) * π)| = sin |u| := by
  rw [show u + ((j : ℝ) + 1 / 2) * π = (u + π / 2) + (j : ℝ) * π by ring,
    abs_cos_int_shift, cos_add_pi_div_two, abs_neg, abs_sin_eq_sin_abs_of_abs_le_pi]
  linarith [pi_pos]

private theorem half_integer_residual (t : ℝ) :
    ∃ (j : ℤ) (u : ℝ), t = u + ((j : ℝ) + 1 / 2) * π ∧ |u| ≤ π / 2 := by
  let j : ℤ := ⌊t / π⌋
  refine ⟨j, t - ((j : ℝ) + 1 / 2) * π, by ring, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := (le_div_iff₀ pi_pos).mp (Int.floor_le (t / π))
    dsimp [j]
    linarith
  · have h := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one (t / π))
    dsimp [j]
    linarith

private theorem residual_gap (k : ℕ) (θ u v : ℝ) (j l : ℤ)
    (hu : (k : ℝ) * θ = u + ((j : ℝ) + 1 / 2) * π)
    (hv : ((k : ℝ) + 1) * θ = v + ((l : ℝ) + 1 / 2) * π) :
    π / 2 ≤ |((k : ℝ) + 1) * u - (k : ℝ) * v| := by
  let m : ℤ := (k : ℤ) * l - ((k : ℤ) + 1) * j
  have hne : 2 * m - 1 ≠ 0 := by omega
  have hm : (1 : ℝ) ≤ |((2 * m - 1 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  have h : ((k : ℝ) + 1) * u - (k : ℝ) * v =
      ((2 * m - 1 : ℤ) : ℝ) * (π / 2) := by
    push_cast [m]
    linear_combination (k : ℝ) * hv - ((k : ℝ) + 1) * hu
  rw [h, abs_mul, abs_of_pos (half_pos pi_pos)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (half_pos pi_pos).le

private theorem residuals_at_floor {k : ℝ} (hk : 0 < k) {u v r : ℝ}
    (hu : |u| ≤ r) (hv : |v| ≤ r)
    (hgap : (2 * k + 1) * r ≤ |(k + 1) * u - k * v|) :
    (u = r ∧ v = -r) ∨ (u = -r ∧ v = r) := by
  have corner (a b : ℝ) (ha : a ≤ r) (hb : b ≤ r)
      (h : (2 * k + 1) * r ≤ (k + 1) * a + k * b) : a = r ∧ b = r := by
    have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ k + 1 by positivity)
    have hb' := mul_le_mul_of_nonneg_left hb hk.le
    have hEqA : (k + 1) * a = (k + 1) * r := by linarith
    have hEqB : k * b = k * r := by linarith
    exact ⟨mul_left_cancel₀ (by positivity : k + 1 ≠ 0) hEqA,
      mul_left_cancel₀ hk.ne' hEqB⟩
  rcases abs_choice ((k + 1) * u - k * v) with h | h
  · have h' := corner u (-v) (abs_le.mp hu).2 (by linarith [(abs_le.mp hv).1])
      (by rw [h] at hgap; linarith)
    exact Or.inl ⟨h'.1, neg_eq_iff_eq_neg.mp h'.2⟩
  · have h' := corner (-u) v (by linarith [(abs_le.mp hu).1]) (abs_le.mp hv).2
      (by rw [h] at hgap; linarith)
    exact Or.inr ⟨neg_eq_iff_eq_neg.mp h'.1, h'.2⟩

private theorem minimizer_readings (n : ℕ) :
    let x := cos (2 * halfSpacing n)
    |block n x 1| = pivotFloor n ∧ |block n x 2| = pivotFloor n := by
  have hmul : (2 * ((n : ℝ) + 1) + 1) * halfSpacing n = π / 2 := by
    unfold halfSpacing
    field_simp
    ring
  have hleft : ((n : ℝ) + 1) * (2 * halfSpacing n) = π / 2 - halfSpacing n := by
    linarith only [hmul]
  have hright : ((n : ℝ) + 2) * (2 * halfSpacing n) = π / 2 + halfSpacing n := by
    linarith only [hmul]
  have hs := pivotFloor_pos n
  change |reading (n + 1) (cos (2 * halfSpacing n))| = pivotFloor n ∧
    |reading (n + 2) (cos (2 * halfSpacing n))| = pivotFloor n
  simp only [reading_cos, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, hleft, hright,
    cos_pi_div_two_sub, add_comm (π / 2), cos_add_pi_div_two, abs_neg, pivotFloor,
    abs_of_pos (show 0 < sin (halfSpacing n) from hs), and_self]

/-- The larger central magnitude is bounded below by `sin (π/(4k+2))`.
Equality holds at precisely the two reflected points `±cos (π/(2k+1))`. -/
theorem sharp_pivot_floor (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    let r := block n x
    pivotFloor n ≤ pivotMagnitude r ∧
      (pivotMagnitude r = pivotFloor n ↔
        |x| = cos (2 * halfSpacing n)) := by
  let θ := arccos x
  let k : ℕ := n + 1
  let r := halfSpacing n
  have hk : (0 : ℝ) < k := by dsimp [k]; positivity
  have hθ : cos θ = x := cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  have hr := halfSpacing_pos n
  have hrπ := halfSpacing_lt n
  have hmul : (2 * (k : ℝ) + 1) * r = π / 2 := by
    dsimp [k, r, halfSpacing]
    push_cast
    field_simp
    ring
  obtain ⟨j, u, hu, huπ⟩ := half_integer_residual ((k : ℝ) * θ)
  obtain ⟨l, v, hv, hvπ⟩ := half_integer_residual (((k : ℝ) + 1) * θ)
  have hgap := residual_gap k θ u v j l hu hv
  have hB : |block n x 1| = sin |u| := by
    change |reading k x| = _
    rw [← hθ, reading_cos, hu, abs_cos_half_shift _ _ huπ]
  have hC : |block n x 2| = sin |v| := by
    change |reading (k + 1) x| = _
    rw [← hθ, reading_cos, Nat.cast_add, Nat.cast_one, hv, abs_cos_half_shift _ _ hvπ]
  have hsin : ∀ {t : ℝ}, |t| ≤ π / 2 → sin |t| ≤ pivotFloor n → |t| ≤ r :=
    fun {t} ht h => (strictMonoOn_sin.le_iff_le
      ⟨by linarith [abs_nonneg t, pi_pos], ht⟩ ⟨by linarith [pi_pos], hrπ.le⟩).mp h
  have corner (h : pivotMagnitude (block n x) ≤ pivotFloor n) :
      (u = r ∧ v = -r) ∨ (u = -r ∧ v = r) := by
    have h' := max_le_iff.mp h
    exact residuals_at_floor hk (hsin huπ (hB ▸ h'.1)) (hsin hvπ (hC ▸ h'.2))
      (hmul ▸ hgap)
  constructor
  · by_contra! h
    have hu' : |u| = r := by
      rcases corner h.le with ⟨hu', _⟩ | ⟨hu', _⟩ <;> simp [hu', abs_of_pos (show 0 < r from hr)]
    have hb : |block n x 1| = pivotFloor n := by rw [hB, hu']; rfl
    exact h.not_ge (hb ▸ le_max_left _ _)
  · constructor
    · intro h
      have hshift : θ = (v - u) + ((l - j : ℤ) : ℝ) * π := by
        push_cast
        linear_combination hv - hu
      have hcos : cos (v - u) = cos (2 * r) := by
        rcases corner h.le with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
        · rw [hu', hv', show -r - r = -(2 * r) by ring, cos_neg]
        · rw [hu', hv', show r - -r = 2 * r by ring]
      have hnonneg : 0 ≤ cos (2 * r) := by
        apply cos_nonneg_of_neg_pi_div_two_le_of_le
        · linarith [pi_pos]
        · have := mul_nonneg (show 0 ≤ 2 * (k : ℝ) - 1 by
                have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_pos n
                linarith) hr.le
          linarith
      rw [← hθ, hshift, abs_cos_int_shift, hcos, abs_of_nonneg hnonneg]
    · intro h
      rcases abs_choice x with hx' | hx'
      · have he : x = cos (2 * r) := hx'.symm.trans h
        rw [he, pivotMagnitude, (minimizer_readings n).1, (minimizer_readings n).2, max_self]
      · have he : x = -cos (2 * r) := neg_eq_iff_eq_neg.mp (hx'.symm.trans h)
        rw [he]
        change max |reading (n + 1) (-cos (2 * r))| |reading (n + 2) (-cos (2 * r))| = _
        rw [abs_reading_neg, abs_reading_neg]
        change pivotMagnitude (block n (cos (2 * r))) = _
        rw [pivotMagnitude, (minimizer_readings n).1, (minimizer_readings n).2, max_self]

private theorem ratio_error {a b c A B C x E D : ℝ}
    (hE : 0 ≤ E) (hD : 0 < D) (hB : D ≤ |B|)
    (ha : |A - a| ≤ E) (hb : |B - b| ≤ E) (hc : |C - c| ≤ E)
    (h : a + c = 2 * x * b) :
    |(A + C) / (2 * B) - x| ≤ (1 + |x|) * E / D := by
  have hBpos := hD.trans_le hB
  have hBn : B ≠ 0 := abs_pos.mp hBpos
  have hnum : |A + C - x * (2 * B)| ≤ 2 * ((1 + |x|) * E) := by
    have hrewrite : A + C - x * (2 * B) = ((A - a) + (C - c)) + -(2 * x * (B - b)) := by
      linear_combination h
    rw [hrewrite]
    calc
      _ ≤ |(A - a) + (C - c)| + |-(2 * x * (B - b))| := abs_add_le _ _
      _ ≤ (E + E) + 2 * |x| * E := by
        apply add_le_add ((abs_add_le _ _).trans (add_le_add ha hc))
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  rw [div_sub' (mul_ne_zero (by norm_num) hBn), abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [mul_comm (2 * B) x]
  apply (div_le_iff₀ (by positivity)).mpr
  have hED : 0 ≤ (1 + |x|) * E / D := by positivity
  have hm := mul_le_mul_of_nonneg_left hB hED
  rw [div_mul_cancel₀ _ hD.ne'] at hm
  nlinarith only [hnum, hm]

private theorem pivot_bound {r s : Fin 4 → ℝ} {E : ℝ}
    (h : ∀ i, |r i - s i| ≤ E) :
    pivotMagnitude s ≤ pivotMagnitude r + E := by
  have step (i : Fin 4) : |s i| ≤ |r i| + E := by
    calc
      |s i| = |r i + (s i - r i)| := by ring_nf
      _ ≤ |r i| + |s i - r i| := abs_add_le _ _
      _ ≤ _ := add_le_add_right (by rw [abs_sub_comm]; exact h i) _
  unfold pivotMagnitude
  exact max_le (by linarith [step 1, le_max_left |r 1| |r 2|]) (by
    linarith [step 2, le_max_right |r 1| |r 2|])

private theorem estimate_error {n : ℕ} {x E D : ℝ} {r : Fin 4 → ℝ}
    (h : ∀ i, |r i - block n x i| ≤ E)
    (hD : 0 < D) (hp : D ≤ pivotMagnitude r) :
    |estimate r - x| ≤ (1 + |x|) * E / D := by
  have hE := (abs_nonneg _).trans (h 0)
  obtain ⟨h₁, h₂⟩ := block_recurrences n x
  unfold estimate
  split_ifs with hc
  · exact ratio_error hE hD (by simpa [pivotMagnitude, max_eq_left hc] using hp)
      (h 0) (h 1) (h 2) h₁
  · exact ratio_error hE hD (by simpa [pivotMagnitude, max_eq_right (le_of_not_ge hc)] using hp)
      (h 1) (h 2) (h 3) h₂

private theorem clip_error_le {x t D : ℝ} (hx : |x| ≤ 1) (h : |t - x| ≤ D) :
    |min 1 (max (-1) t) - x| ≤ D := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp h
  have hD := (abs_nonneg _).trans h
  apply abs_le.mpr
  constructor
  · have hl : x - D ≤ min 1 (max (-1) t) :=
      le_min (by linarith) ((show x - D ≤ t by linarith).trans (le_max_right _ _))
    linarith
  · have hu : min 1 (max (-1) t) ≤ x + D :=
      (min_le_right _ _).trans (max_le (by linarith) (by linarith))
    linarith

/-- The true central magnitude minus the coordinatewise error bounds the measured pivot
from below. A positive measured pivot controls both the estimate and its clipping.
The true pivot and the sharp uniform floor give sufficient conditions and error bounds. -/
theorem measured_pivot_stability (n : ℕ) (x E : ℝ) (r : Fin 4 → ℝ)
    (hx : |x| ≤ 1) :
    let s := block n x
    (∀ i, |r i - s i| ≤ E) →
      pivotMagnitude s - E ≤ pivotMagnitude r ∧
      (0 < pivotMagnitude r →
        |estimate r - x| ≤ (1 + |x|) * E / pivotMagnitude r ∧
        |min 1 (max (-1) (estimate r)) - x| ≤ (1 + |x|) * E / pivotMagnitude r) ∧
      (E < pivotMagnitude s →
        |estimate r - x| ≤ (1 + |x|) * E / (pivotMagnitude s - E) ∧
        |min 1 (max (-1) (estimate r)) - x| ≤ (1 + |x|) * E / (pivotMagnitude s - E)) ∧
      (E < pivotFloor n →
        pivotFloor n - E ≤ pivotMagnitude r ∧
        |estimate r - x| ≤ (1 + |x|) * E / (pivotFloor n - E) ∧
        |min 1 (max (-1) (estimate r)) - x| ≤ (1 + |x|) * E / (pivotFloor n - E)) := by
  dsimp only
  intro h
  have hp := sub_le_iff_le_add.mpr (pivot_bound h)
  have bound {D : ℝ} (hD : 0 < D) (hle : D ≤ pivotMagnitude r) :
      |estimate r - x| ≤ (1 + |x|) * E / D ∧
      |min 1 (max (-1) (estimate r)) - x| ≤ (1 + |x|) * E / D := by
    have herr := estimate_error h hD hle
    exact ⟨herr, clip_error_le hx herr⟩
  refine ⟨hp, fun hpos => bound hpos le_rfl, fun hE => bound (sub_pos.mpr hE) hp, ?_⟩
  intro hE
  have hfloor := (sub_le_sub_right (sharp_pivot_floor n x hx).1 E).trans hp
  exact ⟨hfloor, bound (sub_pos.mpr hE) hfloor⟩

/-- Both rational formulas recover the exact parameter from the four signed readings,
using the larger pivot or using the sum of both squared central readings. -/
theorem reconstruct (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    let r := block n x
    estimate r = x ∧ 0 < r 1 ^ 2 + r 2 ^ 2 ∧
      (r 1 * (r 0 + r 2) + r 2 * (r 1 + r 3)) / (2 * (r 1 ^ 2 + r 2 ^ 2)) = x := by
  let r := block n x
  have hδ := pivotFloor_pos n
  have hmax := hδ.trans_le (sharp_pivot_floor n x hx).1
  have h := ((measured_pivot_stability n x 0 r hx (by simp [r])).2.1 hmax).1
  have hexact : estimate r = x := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (by simpa using h) (abs_nonneg _)))
  have hsq : 0 < r 1 ^ 2 + r 2 ^ 2 := by
    by_contra! hbad
    have h₁ : r 1 = 0 := by nlinarith [sq_nonneg (r 1), sq_nonneg (r 2)]
    have h₂ : r 2 = 0 := by nlinarith [sq_nonneg (r 1), sq_nonneg (r 2)]
    simp [pivotMagnitude, ← show r = block n x from rfl, h₁, h₂] at hmax
  refine ⟨hexact, hsq, (div_eq_iff (by positivity)).mpr ?_⟩
  obtain ⟨h₁, h₂⟩ := block_recurrences n x
  change r 0 + r 2 = 2 * x * r 1 at h₁
  change r 1 + r 3 = 2 * x * r 2 at h₂
  rw [h₁, h₂]
  ring

/-- A coordinatewise tolerance between two exact blocks controls their parameter separation.
Either block supplies a pivot, with the weight taken from the other block. -/
theorem exact_pair_stability (n : ℕ) (x y E : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : ∀ i, |block n x i - block n y i| ≤ E) :
    |x - y| ≤ (1 + min |x| |y|) * E / pivotFloor n ∧
      |x - y| ≤ min ((1 + |y|) * E / pivotMagnitude (block n x))
        ((1 + |x|) * E / pivotMagnitude (block n y)) := by
  have bound {a b D : ℝ} (ha : |a| ≤ 1)
      (hab : ∀ i, |block n a i - block n b i| ≤ E)
      (hD : 0 < D) (hp : D ≤ pivotMagnitude (block n a)) :
      |a - b| ≤ (1 + |b|) * E / D := by
    simpa only [(reconstruct n a ha).1] using estimate_error hab hD hp
  have hswap : ∀ i, |block n y i - block n x i| ≤ E := by
    intro i
    rw [abs_sub_comm]
    exact h i
  have hδ := pivotFloor_pos n
  have hpx := (sharp_pivot_floor n x hx).1
  have hpy := (sharp_pivot_floor n y hy).1
  constructor
  · rcases le_total |x| |y| with hxy | hyx
    · rw [min_eq_left hxy, abs_sub_comm]
      exact bound hy hswap hδ hpy
    · rw [min_eq_right hyx]
      exact bound hx h hδ hpx
  · apply le_min (bound hx h (hδ.trans_le hpx) le_rfl)
    rw [abs_sub_comm]
    exact bound hy hswap (hδ.trans_le hpy) le_rfl

private theorem neighbor_square {n : ℕ} {x : ℝ} (hx : |x| ≤ 1)
    (hb : block n x 1 = 0) : block n x 2 ^ 2 = 1 - x ^ 2 := by
  let θ := arccos x
  let t := ((n : ℝ) + 1) * θ
  have hθ : cos θ = x := cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  change reading (n + 1) x = 0 at hb
  rw [← hθ, reading_cos, Nat.cast_add, Nat.cast_one] at hb
  change cos t = 0 at hb
  have hc : block n x 2 = -sin t * sin θ := by
    change reading (n + 2) x = _
    rw [← hθ, reading_cos, Nat.cast_add, Nat.cast_ofNat,
      show ((n : ℝ) + 2) * θ = t + θ by dsimp [t]; ring, cos_add, hb]
    ring
  have ht : sin t ^ 2 = 1 := by simpa [hb] using sin_sq_add_cos_sq t
  calc
    _ = sin t ^ 2 * sin θ ^ 2 := by rw [hc]; ring
    _ = _ := by rw [ht, one_mul]; linarith [sin_sq_add_cos_sq θ, congrArg (fun a : ℝ => a ^ 2) hθ]

/-- The exact collisions of the first three readings are reflected central zeros
at odd centers, in addition to the diagonal. -/
theorem triple_collision_iff (n : ℕ) (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (∀ i : Fin 3, block n x (Fin.castLE (by decide) i) =
      block n y (Fin.castLE (by decide) i)) ↔
      x = y ∨ (Odd (n + 1) ∧ y = -x ∧ block n x 1 = 0) := by
  constructor
  · intro h
    have ha : block n x 0 = block n y 0 := h 0
    have hb : block n x 1 = block n y 1 := h 1
    have hc : block n x 2 = block n y 2 := h 2
    by_cases hz : block n x 1 = 0
    · have hzy := hb.symm.trans hz
      have hsx := neighbor_square hx hz
      have hsy := neighbor_square hy hzy
      rw [← hc] at hsy
      have he : x ^ 2 = y ^ 2 := by linarith
      have he' : (x - y) * (x + y) = 0 := by nlinarith
      rcases mul_eq_zero.mp he' with he' | he'
      · exact Or.inl (sub_eq_zero.mp he')
      · have hyx : y = -x := by linarith
        refine Or.inr ⟨?_, hyx, hz⟩
        by_contra hodd
        have hpar : Odd ((n + 2 : ℕ) : ℤ) := by
          rw [Int.odd_coe_nat, Nat.odd_iff]
          rw [Nat.odd_iff] at hodd
          omega
        have hnz : block n x 2 ≠ 0 := by
          intro hzero
          have hp := (sharp_pivot_floor n x hx).1
          rw [pivotMagnitude, hz, hzero, abs_zero, max_self] at hp
          exact (pivotFloor_pos n).not_ge hp
        apply hnz
        change reading (n + 2) x = reading (n + 2) y at hc
        rw [hyx, reading_neg, Int.negOnePow_odd _ hpar] at hc
        change reading (n + 2) x = 0
        norm_num at hc
        linarith
    · left
      have h₁ := (block_recurrences n x).1
      have h₂ := (block_recurrences n y).1
      rw [← ha, ← hb, ← hc, h₁] at h₂
      exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (mul_right_cancel₀ hz h₂)
  · rintro (rfl | ⟨hodd, rfl, hz⟩)
    · intro i
      rfl
    · intro i
      fin_cases i
      · change reading n x = reading n (-x)
        rw [reading_neg, Int.negOnePow_even _ (by
          rw [Int.even_coe_nat, Nat.even_iff]; rw [Nat.odd_iff] at hodd; omega)]
        norm_num
      · change reading (n + 1) x = reading (n + 1) (-x)
        rw [reading_neg, show reading (n + 1) x = 0 from hz, mul_zero]
      · change reading (n + 2) x = reading (n + 2) (-x)
        rw [reading_neg, Int.negOnePow_even _ (by
          rw [Int.even_coe_nat, Nat.even_iff]; rw [Nat.odd_iff] at hodd; omega)]
        norm_num

end D5.S3.Analytic.Chebyshev.ConsecutiveReadoutInversion
