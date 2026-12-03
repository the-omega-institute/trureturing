/- GID: D5/S3/Geometry/ProbabilityTransport/ThreeClockDelayStability
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ThreeClockDelayStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Stability of the shared-delay schedule under bounded population-mean errors. -/

module

public import D5.S3.Geometry.ProbabilityTransport.ThreeClockDelay
import all D5.S3.Geometry.ProbabilityTransport.ThreeClockDelay
import all D5.S3.Geometry.ProbabilityTransport.ThreeClockDecoder
import Mathlib.Tactic.Ring

/-! Bounds for the 55-command first-prime schedule with a common unknown offset. -/

set_option autoImplicit false

public section

namespace D5.S3.Geometry.ProbabilityTransport.ThreeClockDelayStability

open scoped Matrix Matrix.Norms.Operator
open Set
open ThreeClockDecoder (cellRate constraintCoefficients margins readings selectedTime)
open ThreeClockDelay

noncomputable section

private theorem sinh_determinant (a b u v : ℝ) :
    Real.sinh (a + u) * Real.sinh (b + v) -
        Real.sinh (b + u) * Real.sinh (a + v) =
      Real.sinh (b - a) * Real.sinh (u - v) := by
  rw [Real.sinh_add a u, Real.sinh_add b v, Real.sinh_add b u, Real.sinh_add a v,
    Real.sinh_sub b a, Real.sinh_sub u v]
  ring

private theorem first_window_width :
    (secondJump - firstJump) * (cellRate 63 : ℝ) = Real.log 2 * (5 / 7348) := by
  unfold secondJump selectedTime firstJump
  rw [first_rate, second_rate]
  ring

private theorem early_sinh_bounds {z : ℝ} (hz : |z| ≤ offsetBound) :
    (0 ≤ Real.sinh ((extraCommand + z) * (cellRate 63 : ℝ) - Real.log 2) ∧
      Real.sinh ((extraCommand + z) * (cellRate 63 : ℝ) - Real.log 2) ≤ 1 / 500) ∧
    (0 ≤ Real.sinh ((mainCommand 0 + z) * (cellRate 63 : ℝ) - Real.log 2) ∧
      Real.sinh ((mainCommand 0 + z) * (cellRate 63 : ℝ) - Real.log 2) ≤ 1 / 500) := by
  obtain ⟨h1, h12, h2⟩ := early_windows hz
  have bound (t : ℝ) (ht₁ : firstJump ≤ t + z) (ht₂ : t + z ≤ secondJump) :
      0 ≤ Real.sinh ((t + z) * (cellRate 63 : ℝ) - Real.log 2) ∧
      Real.sinh ((t + z) * (cellRate 63 : ℝ) - Real.log 2) ≤ 1 / 500 := by
    have hfirst : firstJump * (cellRate 63 : ℝ) = Real.log 2 := by
      exact div_mul_cancel₀ _ (rate_positive 63).ne'
    have hlo : 0 ≤ (t + z) * (cellRate 63 : ℝ) - Real.log 2 := by
      rw [← hfirst]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right ht₁ (rate_positive 63).le)
    have hhi : (t + z) * (cellRate 63 : ℝ) - Real.log 2 ≤ 1 / 1000 := by
      have hw := first_window_width
      have ht := mul_le_mul_of_nonneg_right ht₂ (rate_positive 63).le
      rw [sub_mul, hfirst] at hw
      linarith [Real.log_two_lt_d9]
    have h := sinh_lipschitz_on_unit (x := 0)
      (by simp) ⟨hlo, hhi.trans (by norm_num)⟩
    rw [Real.sinh_zero, sub_zero, sub_zero,
      abs_of_nonneg (Real.sinh_nonneg_iff.mpr hlo), abs_of_nonneg hlo] at h
    exact ⟨Real.sinh_nonneg_iff.mpr hlo, by linarith⟩
  exact ⟨bound _ h1.le (h12.trans h2).le, bound _ (h1.trans h12).le h2.le⟩

private theorem early_command_separation :
    1 / 5000 ≤ (mainCommand 0 - extraCommand) * (cellRate 63 : ℝ) := by
  change 1 / 5000 ≤ (secondJump - 2 * offsetBound - (firstJump + secondJump) / 2) *
    (cellRate 63 : ℝ)
  calc
    _ ≤ Real.log 2 * (5 / 7348) / 2 - 2 * offsetBound * (cellRate 63 : ℝ) := by
      rw [first_rate]
      norm_num [offsetBound]
      linarith [Real.log_two_gt_d9]
    _ = _ := by rw [← first_window_width]; ring

private theorem gain_bounds : (1 / 3 : ℝ) ≤ Real.log 2 / Real.sqrt 2 ∧
    Real.log 2 / Real.sqrt 2 ≤ 1 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsquare := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hlo : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hhi : Real.sqrt 2 ≤ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hlo) hpos.le]
  constructor
  · exact (le_div_iff₀ hpos).2 (by linarith [Real.log_two_gt_d9])
  · exact (div_le_iff₀ hpos).2 (by linarith [Real.log_two_lt_d9])

private theorem offset_estimate {p q : Fin 64 → ℝ} {x y μ η : ℝ}
    (hμ : 0 < μ) (hp : μ ≤ p 63) (hx : |x| ≤ offsetBound) (hy : |y| ≤ offsetBound)
    (hfirst : |mean p x extraCommand - mean q y extraCommand| ≤ η)
    (hsecond : |mean p x (mainCommand 0) - mean q y (mainCommand 0)| ≤ η) :
    |x - y| ≤ 80 * η / μ := by
  let s := (cellRate 63 : ℝ)
  let J := Real.log 2 / Real.sqrt 2
  let a := extraCommand * s - Real.log 2
  let b := mainCommand 0 * s - Real.log 2
  let u := x * s
  let v := y * s
  have hs : 0 < s := rate_positive _
  have hJ : 0 ≤ J := le_trans (by norm_num) gain_bounds.1
  have hsep : 1 / 5000 ≤ b - a := by
    simpa only [a, b, sub_sub_sub_cancel_right, sub_mul] using early_command_separation
  have ha (z : ℝ) : (extraCommand + z) * s - Real.log 2 = a + z * s := by
    dsimp [a]
    ring
  have hb (z : ℝ) : (mainCommand 0 + z) * s - Real.log 2 = b + z * s := by
    dsimp [b]
    ring
  obtain ⟨hx₁, hxOrder, hx₂⟩ := early_windows hx
  obtain ⟨hy₁, hyOrder, hy₂⟩ := early_windows hy
  rw [mean_in_first_window p x _ hx₁ (hxOrder.trans hx₂),
    mean_in_first_window q y _ hy₁ (hyOrder.trans hy₂), ha x, ha y] at hfirst
  rw [mean_in_first_window p x _ (hx₁.trans hxOrder) hx₂,
    mean_in_first_window q y _ (hy₁.trans hyOrder) hy₂, hb x, hb y] at hsecond
  obtain ⟨hva, hvb⟩ := early_sinh_bounds hy
  rw [ha y] at hva
  rw [hb y] at hvb
  have hη : 0 ≤ η := (abs_nonneg _).trans hfirst
  let e₁ := J * Real.sinh (a + u) * p 63 - J * Real.sinh (a + v) * q 63
  let e₂ := J * Real.sinh (b + u) * p 63 - J * Real.sinh (b + v) * q 63
  have hdet : J * p 63 * Real.sinh (b - a) * Real.sinh (u - v) =
      e₁ * Real.sinh (b + v) - e₂ * Real.sinh (a + v) := by
    dsimp [e₁, e₂]
    rw [mul_assoc (J * p 63), ← sinh_determinant]
    ring
  have hupper : |J * p 63 * Real.sinh (b - a) * Real.sinh (u - v)| ≤ η / 250 := calc
    _ ≤ |e₁ * Real.sinh (b + v)| + |e₂ * Real.sinh (a + v)| := by
      rw [hdet]
      exact abs_sub _ _
    _ ≤ η * (1 / 500) + η * (1 / 500) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hvb.1, abs_of_nonneg hva.1]
      exact add_le_add (mul_le_mul hfirst hvb.2 hvb.1 hη)
        (mul_le_mul hsecond hva.2 hva.1 hη)
    _ = _ := by ring
  have hd : 1 / 5000 ≤ Real.sinh (b - a) :=
    hsep.trans (Real.self_le_sinh_iff.mpr (by linarith))
  have hu : (3 / 4 : ℝ) * |x - y| ≤ |Real.sinh (u - v)| := calc
    _ ≤ s * |x - y| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      norm_num [s, first_rate]
    _ = |u - v| := by rw [show u - v = (x - y) * s by dsimp [u, v]; ring,
      abs_mul, abs_of_pos hs, mul_comm]
    _ ≤ _ := by rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hJ, abs_of_pos (hμ.trans_le hp),
    abs_of_nonneg (by linarith : 0 ≤ Real.sinh (b - a))] at hupper
  have hprod : (1 / 3) * μ * (1 / 5000) * ((3 / 4) * |x - y|) ≤
      J * p 63 * Real.sinh (b - a) * |Real.sinh (u - v)| :=
    mul_le_mul (mul_le_mul (mul_le_mul gain_bounds.1 hp hμ.le hJ) hd
      (by norm_num) (mul_nonneg hJ (hμ.trans_le hp).le))
      hu (mul_nonneg (by norm_num) (abs_nonneg _))
      (mul_nonneg (mul_nonneg hJ (hμ.trans_le hp).le) (by linarith))
  apply (le_div_iff₀ hμ).2
  linarith [hprod.trans hupper]

private theorem shifted_stable_pair {p q : Fin 64 → ℝ} {x : ℝ}
    (hx : |x| ≤ offsetBound) (hm : margins *ᵥ p = margins *ᵥ q) :
    ‖p - q‖ ≤ 620000 * ‖shiftedReadings x *ᵥ (p - q)‖ := by
  let d := p - q
  have hstab := ThreeClockDecoder.stable_pair p q hm
  rw [← Matrix.mulVec_sub] at hstab
  have heq : readings *ᵥ d =
      (readings - shiftedReadings x) *ᵥ d + shiftedReadings x *ᵥ d := by
    rw [Matrix.sub_mulVec]
    abel
  have hpert := (Matrix.linfty_opNorm_mulVec (readings - shiftedReadings x) d).trans
    (mul_le_mul_of_nonneg_right (matrix_perturbation hx) (norm_nonneg d))
  have htriangle := (norm_add_le ((readings - shiftedReadings x) *ᵥ d)
    (shiftedReadings x *ᵥ d)).trans (add_le_add_left hpert _)
  change ‖d‖ ≤ 600000 * ‖readings *ᵥ d‖ at hstab
  rw [heq] at hstab
  have h := hstab.trans (mul_le_mul_of_nonneg_left htriangle (by norm_num))
  norm_num [offsetBound] at h
  change ‖d‖ ≤ _
  linarith [norm_nonneg (shiftedReadings x *ᵥ d)]

private theorem main_time_at_most_one (i : Fin 54) {x : ℝ} (hx : |x| ≤ offsetBound) :
    mainCommand i + x ≤ 1 := by
  have h := (abs_le.mp (command_perturbation i hx)).2
  norm_num [offsetBound] at h
  linarith [(selectedTime_bounds i).2]

private theorem extra_time_at_most_one {x : ℝ} (hx : |x| ≤ offsetBound) :
    extraCommand + x ≤ 1 :=
  (early_windows hx).2.1.le.trans (main_time_at_most_one 0 hx)

private theorem row_offset_lipschitz {t x y : ℝ} (hx : t + x ≤ 1) (hy : t + y ≤ 1)
    (cell : Fin 64) : |responseRow t x cell - responseRow t y cell| ≤ 2 * |x - y| := by
  let r := (cellRate cell : ℝ)
  let a := max 0 ((t + x) * r - Real.log 2)
  let b := max 0 ((t + y) * r - Real.log 2)
  have hr := rate_positive cell
  have hclip : |a - b| ≤ |x - y| := calc
    _ ≤ |((t + x) * r - Real.log 2) - ((t + y) * r - Real.log 2)| := by
      simpa only [a, b, max_comm] using
        abs_max_sub_max_le_abs ((t + x) * r - Real.log 2) ((t + y) * r - Real.log 2) 0
    _ = |x - y| * r := by
      rw [show ((t + x) * r - Real.log 2) - ((t + y) * r - Real.log 2) =
        (x - y) * r by ring, abs_mul, abs_of_pos hr]
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (rate_bounds cell).2
  change |Real.log 2 / Real.sqrt 2 * Real.sinh a -
    Real.log 2 / Real.sqrt 2 * Real.sinh b| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (le_trans (by norm_num) gain_bounds.1)]
  calc
    _ ≤ |Real.sinh a - Real.sinh b| :=
      mul_le_of_le_one_left (abs_nonneg _) gain_bounds.2
    _ ≤ 2 * |a - b| := sinh_lipschitz_on_unit (clip_mem_unit cell hy) (clip_mem_unit cell hx)
    _ ≤ _ := mul_le_mul_of_nonneg_left hclip (by norm_num)

private theorem mean_offset_lipschitz {p : Fin 64 → ℝ} (hp : ∀ c, 0 ≤ p c)
    (hp1 : ∑ c, p c = 1) {t x y : ℝ} (hx : t + x ≤ 1) (hy : t + y ≤ 1) :
    |mean p x t - mean p y t| ≤ 2 * |x - y| := by
  unfold mean dotProduct
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ c, |responseRow t x c * p c - responseRow t y c * p c| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ c, (2 * |x - y|) * p c := by
      apply Finset.sum_le_sum
      intro c _
      rw [← sub_mul, abs_mul, abs_of_nonneg (hp c)]
      exact mul_le_mul_of_nonneg_right (row_offset_lipschitz hx hy c) (hp c)
    _ = _ := by rw [← Finset.mul_sum, hp1, mul_one]

private theorem norm_shifted_difference_le {p q : Fin 64 → ℝ} {x bound : ℝ}
    (hbound : 0 ≤ bound)
    (hread : ∀ i, |mean p x (mainCommand i) - mean q x (mainCommand i)| ≤ bound) :
    ‖shiftedReadings x *ᵥ (p - q)‖ ≤ bound := by
  rw [Matrix.mulVec_sub, pi_norm_le_iff_of_nonneg hbound]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  change |mean p x (mainCommand i) - mean q x (mainCommand i)| ≤ bound
  exact hread i

/-- The bounded common offset and the table are jointly stable when the top mass is bounded below. -/
theorem fixed_schedule_stability {p q : Fin 64 → ℝ} {x y μ η : ℝ}
    (hμ : 0 < μ) (hp : μ ≤ p 63) (hq : ∀ c, 0 ≤ q c) (hq1 : ∑ c, q c = 1)
    (hx : |x| ≤ offsetBound) (hy : |y| ≤ offsetBound)
    (hm : margins *ᵥ p = margins *ᵥ q)
    (hmain : ∀ i, |mean p x (mainCommand i) - mean q y (mainCommand i)| ≤ η)
    (hextra : |mean p x extraCommand - mean q y extraCommand| ≤ η) :
    |x - y| ≤ 80 * η / μ ∧ ‖p - q‖ ≤ 620000 * (η + 160 * η / μ) := by
  have hdelay := offset_estimate hμ hp hx hy hextra (hmain 0)
  have hη := (abs_nonneg _).trans hextra
  have hbound : 0 ≤ η + 2 * |x - y| :=
    add_nonneg hη (mul_nonneg (by norm_num) (abs_nonneg _))
  have hnorm := norm_shifted_difference_le hbound fun i => calc
    |mean p x (mainCommand i) - mean q x (mainCommand i)| ≤
        |mean p x (mainCommand i) - mean q y (mainCommand i)| +
          |mean q y (mainCommand i) - mean q x (mainCommand i)| := abs_sub_le ..
    _ ≤ _ := add_le_add (hmain i) (by
      simpa only [abs_sub_comm y x] using mean_offset_lipschitz hq hq1
        (main_time_at_most_one i hy) (main_time_at_most_one i hx))
  refine ⟨hdelay, (shifted_stable_pair hx hm).trans ?_⟩
  apply mul_le_mul_of_nonneg_left (hnorm.trans _) (by norm_num)
  have hdouble : 2 * |x - y| ≤ 2 * (80 * η / μ) := by linarith
  rw [mul_div_assoc, ← mul_assoc] at hdouble
  norm_num at hdouble
  have hdouble' : 2 * |x - y| ≤ 160 * η / μ := by
    simpa only [mul_div_assoc] using hdouble
  exact add_le_add_right hdouble' η

private def stackedReadings (x : ℝ) : Matrix (Fin 64) (Fin 64) ℝ := fun i c =>
  if hi : i.val < 54 then shiftedReadings x ⟨i.val, hi⟩ c
  else margins ⟨i.val - 54, by omega⟩ c

private theorem stacked_products_eq {x y : ℝ} {p q : Fin 64 → ℝ}
    (h : stackedReadings x *ᵥ p = stackedReadings y *ᵥ q) :
    (∀ i, mean p x (mainCommand i) = mean q y (mainCommand i)) ∧
      margins *ᵥ p = margins *ᵥ q := by
  constructor
  · intro i
    have hi := congrFun h (⟨i.val, by omega⟩ : Fin 64)
    simpa only [Matrix.mulVec, stackedReadings, dite_eq_left i.isLt, shiftedReadings, mean] using hi
  · funext i
    have hi := congrFun h (⟨i.val + 54, by omega⟩ : Fin 64)
    have hn : ¬ (i.val + 54 < 54) := by omega
    simpa only [Matrix.mulVec, stackedReadings, dite_eq_right hn, Nat.add_sub_cancel,
      Fin.eta] using hi

private theorem shifted_fit {y : ℝ} (hy : |y| ≤ offsetBound) (p : Fin 64 → ℝ) :
    ∃ q : Fin 64 → ℝ, (∀ i, mean q y (mainCommand i) = mean p 0 (mainCommand i)) ∧
      margins *ᵥ q = margins *ᵥ p := by
  let fit := (stackedReadings y).mulVecLin
  have hinj : Function.Injective fit := by
    intro v w heq
    obtain ⟨hrows, hm⟩ := stacked_products_eq heq
    have h := shifted_stable_pair hy hm
    have hzero : shiftedReadings y *ᵥ (v - w) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      exact funext hrows
    rw [hzero, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  obtain ⟨q, hq⟩ := LinearMap.injective_iff_surjective.mp hinj (stackedReadings 0 *ᵥ p)
  obtain ⟨hrows, hm⟩ := stacked_products_eq hq
  exact ⟨q, hrows, hm⟩

private def uniformTable : Fin 64 → ℝ := fun _ => 1 / 64

/-- The average of two margin-preserving rectangle moves that remove the mass at cell 63. -/
private def boundaryNumerator (c : Fin 64) : ℤ :=
  if c = 63 then 0
  else if c ∈ ({3, 23} : Finset (Fin 64)) then 1
  else if c ∈ ({15, 51, 31, 55} : Finset (Fin 64)) then 3
  else 2

private def boundaryTable (c : Fin 64) : ℝ := (boundaryNumerator c : ℝ) / 128

private theorem boundary_pos_off_top {c : Fin 64} (hc : c ≠ 63) :
    (1 / 128 : ℝ) ≤ boundaryTable c := by
  have h : (1 : ℤ) ≤ boundaryNumerator c := by
    unfold boundaryNumerator
    rw [ite_eq_right hc]
    split
    · exact Int.le_refl 1
    · split <;> decide
  have hcast : (1 : ℝ) ≤ (boundaryNumerator c : ℝ) := by exact_mod_cast h
  exact div_le_div_of_nonneg_right hcast (by norm_num)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem boundary_margin_integers :
    ∀ i : Fin 10, (∑ c : Fin 64, constraintCoefficients i c * boundaryNumerator c) =
      ∑ c : Fin 64, constraintCoefficients i c * 2 := by
  decide +kernel

private theorem boundary_margins : margins *ᵥ boundaryTable = margins *ᵥ uniformTable := by
  funext i
  simp only [Matrix.mulVec, dotProduct, margins, boundaryTable, uniformTable]
  have h : (∑ c : Fin 64, (constraintCoefficients i c : ℝ) * (boundaryNumerator c : ℝ)) =
      ∑ c : Fin 64, (constraintCoefficients i c : ℝ) * 2 := by
    exact_mod_cast boundary_margin_integers i
  calc
    _ = (∑ c : Fin 64, (constraintCoefficients i c : ℝ) *
        (boundaryNumerator c : ℝ)) / 128 := by simp only [Finset.sum_div, mul_div_assoc]
    _ = (∑ c : Fin 64, (constraintCoefficients i c : ℝ) * 2) / 128 := by rw [h]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro c _
      ring

private theorem margin_mass (p : Fin 64 → ℝ) : (margins *ᵥ p) 0 = ∑ c, p c := by
  simp [Matrix.mulVec, dotProduct, margins, constraintCoefficients]

private theorem same_mass {p q : Fin 64 → ℝ} (h : margins *ᵥ p = margins *ᵥ q) :
    (∑ c, p c) = ∑ c, q c := by
  have h0 := congrFun h 0
  simpa only [margin_mass] using h0

private theorem boundary_mass : ∑ c, boundaryTable c = 1 := by
  rw [same_mass boundary_margins]
  norm_num [uniformTable]

private theorem boundary_nonneg (c : Fin 64) : 0 ≤ boundaryTable c := by
  by_cases hc : c = 63
  · subst c
    norm_num [boundaryTable, boundaryNumerator]
  · exact le_trans (by norm_num) (boundary_pos_off_top hc)

private theorem mean_in_first_window_zero_iff (p : Fin 64 → ℝ) {x t : ℝ}
    (hlo : firstJump < t + x) (hhi : t + x < secondJump) :
    mean p x t = 0 ↔ p 63 = 0 := by
  rw [mean_in_first_window p x t hlo hhi]
  have hs : 0 < (t + x) * (cellRate 63 : ℝ) - Real.log 2 :=
    sub_pos.mpr ((div_lt_iff₀ (rate_positive 63)).mp hlo)
  have hgain : 0 < Real.log 2 / Real.sqrt 2 :=
    lt_of_lt_of_le (by norm_num) gain_bounds.1
  simp only [mul_eq_zero, (mul_pos hgain (Real.sinh_pos_iff.mpr hs)).ne', false_or]

private theorem matched_boundary_tables :
    ∃ q : Fin 64 → ℝ, (∀ c, c ≠ 63 → 0 < q c) ∧ q 63 = 0 ∧
      margins *ᵥ q = margins *ᵥ uniformTable ∧
      (∀ i, mean boundaryTable 0 (mainCommand i) = mean q offsetBound (mainCommand i)) ∧
      mean boundaryTable 0 extraCommand = mean q offsetBound extraCommand := by
  have hb : 0 < offsetBound := by norm_num [offsetBound]
  have h0 : |(0 : ℝ)| ≤ offsetBound := by simpa using hb.le
  have hB : |offsetBound| ≤ offsetBound := by rw [abs_of_pos hb]
  obtain ⟨q, hqrows, hqm⟩ := shifted_fit hB boundaryTable
  obtain ⟨h0lo, h0ord, h0hi⟩ := early_windows h0
  obtain ⟨hBlo, hBord, hBhi⟩ := early_windows hB
  have hpTop : boundaryTable 63 = 0 := by norm_num [boundaryTable, boundaryNumerator]
  have hqTop := (mean_in_first_window_zero_iff q (hBlo.trans hBord) hBhi).1
    ((hqrows 0).trans ((mean_in_first_window_zero_iff _ (h0lo.trans h0ord) h0hi).2 hpTop))
  have hextra :=
    ((mean_in_first_window_zero_iff _ h0lo (h0ord.trans h0hi)).2 hpTop).trans
      (((mean_in_first_window_zero_iff q hBlo (hBord.trans hBhi)).2 hqTop).symm)
  have hnorm := norm_shifted_difference_le (p := q) (q := boundaryTable)
    (x := offsetBound) (bound := 2 * offsetBound) (mul_nonneg (by norm_num) hb.le)
    fun i => by
      rw [hqrows i]
      simpa only [sub_zero, abs_of_pos hb, abs_sub_comm] using mean_offset_lipschitz
        boundary_nonneg boundary_mass (main_time_at_most_one i hB) (main_time_at_most_one i h0)
  have hclose := (shifted_stable_pair hB hqm).trans
    (mul_le_mul_of_nonneg_left hnorm (by norm_num))
  refine ⟨q, ?_, hqTop, hqm.trans boundary_margins, fun i => (hqrows i).symm, hextra⟩
  intro c hc
  have hc' : |q c - boundaryTable c| ≤ ‖q - boundaryTable‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      norm_le_pi_norm (q - boundaryTable) c
  have hc'' := (abs_le.mp (hc'.trans hclose)).1
  norm_num [offsetBound] at hc''
  linarith [boundary_pos_off_top hc]

private def mix (μ : ℝ) (p : Fin 64 → ℝ) : Fin 64 → ℝ :=
  (1 - 64 * μ) • p + (64 * μ) • uniformTable

private theorem mix_pos {μ : ℝ} (hμ : 0 < μ) (hmax : μ ≤ 1 / 64)
    {p : Fin 64 → ℝ} (hp : ∀ c, 0 ≤ p c) (c : Fin 64) : 0 < mix μ p c := by
  change 0 < (1 - 64 * μ) * p c + (64 * μ) * (1 / 64)
  have h := mul_nonneg (by linarith : 0 ≤ 1 - 64 * μ) (hp c)
  nlinarith

private theorem mix_top (μ : ℝ) {p : Fin 64 → ℝ} (hp : p 63 = 0) :
    mix μ p 63 = μ := by
  change (1 - 64 * μ) * p 63 + (64 * μ) * (1 / 64) = μ
  rw [hp]
  ring

private theorem mix_margins (μ : ℝ) {p : Fin 64 → ℝ}
    (hp : margins *ᵥ p = margins *ᵥ uniformTable) :
    margins *ᵥ mix μ p = margins *ᵥ uniformTable := by
  rw [mix, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hp, ← add_smul]
  rw [sub_add_cancel, one_smul]

private theorem mean_mix (μ : ℝ) (p : Fin 64 → ℝ) (x t : ℝ) :
    mean (mix μ p) x t = (1 - 64 * μ) * mean p x t + (64 * μ) * mean uniformTable x t := by
  simp only [mean, mix, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- With fixed uniform margins, vanishing top mass produces a linear loss of delay sensitivity. -/
theorem small_top_mass_delay_ambiguity :
    ∃ x y : ℝ, |x| ≤ offsetBound ∧ |y| ≤ offsetBound ∧ x ≠ y ∧
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 / 64 →
        ∃ p q : Fin 64 → ℝ,
          (∀ c, 0 < p c ∧ 0 < q c) ∧ (∑ c, p c) = 1 ∧ (∑ c, q c) = 1 ∧
          margins *ᵥ p = margins *ᵥ (fun _ => (1 / 64 : ℝ)) ∧
          margins *ᵥ q = margins *ᵥ (fun _ => (1 / 64 : ℝ)) ∧
          p 63 = μ ∧ q 63 = μ ∧
          (∀ i, |mean p x (mainCommand i) - mean q y (mainCommand i)| ≤
            128 * μ * |x - y|) ∧
          |mean p x extraCommand - mean q y extraCommand| ≤ 128 * μ * |x - y| := by
  have hb : 0 < offsetBound := by norm_num [offsetBound]
  have h0 : |(0 : ℝ)| ≤ offsetBound := by simpa using hb.le
  have hB : |offsetBound| ≤ offsetBound := by rw [abs_of_pos hb]
  have hmass : ∑ c, uniformTable c = 1 := by norm_num [uniformTable]
  obtain ⟨q, hqPos, hqTop, hqMargins, hqMain, hqExtra⟩ := matched_boundary_tables
  have hqnonneg (c : Fin 64) : 0 ≤ q c := by
    by_cases h : c = 63
    · subst c
      rw [hqTop]
    · exact (hqPos c h).le
  have hpTop : boundaryTable 63 = 0 := by norm_num [boundaryTable, boundaryNumerator]
  refine ⟨0, offsetBound, h0, hB, hb.ne, ?_⟩
  intro μ hμ hmax
  have hm₁ := mix_margins μ boundary_margins
  have hm₂ := mix_margins μ hqMargins
  have bound (t : ℝ) (hmatch : mean boundaryTable 0 t = mean q offsetBound t)
      (ht₀ : t + 0 ≤ 1) (htB : t + offsetBound ≤ 1) :
      |mean (mix μ boundaryTable) 0 t - mean (mix μ q) offsetBound t| ≤
        128 * μ * |0 - offsetBound| := by
    rw [mean_mix, mean_mix, hmatch, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 64 * μ)]
    have hdrift := mean_offset_lipschitz
      (fun _ => by norm_num [uniformTable]) hmass ht₀ htB
    exact (mul_le_mul_of_nonneg_left hdrift (by positivity)).trans_eq (by ring)
  refine ⟨mix μ boundaryTable, mix μ q, fun c => ⟨mix_pos hμ hmax boundary_nonneg c,
    mix_pos hμ hmax hqnonneg c⟩, (same_mass hm₁).trans hmass, (same_mass hm₂).trans hmass,
    hm₁, hm₂, mix_top μ hpTop, mix_top μ hqTop, ?_, ?_⟩
  · exact fun i => bound _ (hqMain i) (main_time_at_most_one i h0) (main_time_at_most_one i hB)
  · exact bound _ hqExtra (extra_time_at_most_one h0) (extra_time_at_most_one hB)

end

end D5.S3.Geometry.ProbabilityTransport.ThreeClockDelayStability
