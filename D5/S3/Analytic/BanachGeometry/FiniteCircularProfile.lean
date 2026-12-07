/- GID: D5/S3/Analytic/BanachGeometry/FiniteCircularProfile
   generality: G
   mirror-B: D5/B/S3/Analytic/BanachGeometry/FiniteCircularProfile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Discrete sine balancing and geometric sums for equally spaced complex phases. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators
open Finset
namespace FiniteCircular

noncomputable def α (m : ℕ) : ℝ := Real.pi / m
noncomputable def profile (m s : ℕ) : ℝ := Real.sin (s * α m) / Real.sin (α m)

theorem alpha_pos {m : ℕ} (hm : 2 ≤ m) : 0 < α m := by
  unfold α
  positivity

theorem alpha_le_half {m : ℕ} (hm : 2 ≤ m) : α m ≤ Real.pi / 2 := by
  unfold α
  apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
  exact_mod_cast hm

theorem sin_alpha_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.sin (α m) :=
  Real.sin_pos_of_pos_of_lt_pi (alpha_pos hm) (by linarith [alpha_le_half hm, Real.pi_pos])

theorem mul_alpha_le_pi {m s : ℕ} (hm : 2 ≤ m) (hs : s ≤ m) :
    (s : ℝ) * α m ≤ Real.pi := by
  have h : (s : ℝ) ≤ m := by exact_mod_cast hs
  calc
    (s : ℝ) * α m ≤ m * α m := mul_le_mul_of_nonneg_right h (alpha_pos hm).le
    _ = Real.pi := by unfold α; field_simp

theorem profile_nonneg {m s : ℕ} (hm : 2 ≤ m) (hs : s ≤ m) : 0 ≤ profile m s := by
  unfold profile
  exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity [alpha_pos hm]) (mul_alpha_le_pi hm hs)) (sin_alpha_pos hm).le

theorem profile_diff (m t : ℕ) :
    profile m (t+1) - profile m t =
    (2 * Real.sin (α m / 2) * Real.cos ((t + (1/2 : ℝ)) * α m)) / Real.sin (α m) := by
  unfold profile
  rw [← sub_div]
  congr 1
  push_cast
  rw [show ((t : ℝ) + 1) * α m = (t + 1/2) * α m + α m / 2 by ring,
      show (t : ℝ) * α m = (t + 1/2) * α m - α m / 2 by ring,
      Real.sin_add, Real.sin_sub]
  ring

theorem diff_antitone {m a b : ℕ} (hm : 2 ≤ m) (hab : a ≤ b) (hb : b < m) :
    profile m (b+1) - profile m b ≤ profile m (a+1) - profile m a := by
  rw [profile_diff, profile_diff]
  have hx : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hbm : (b : ℝ) + 1 ≤ m := by exact_mod_cast hb
  have hpos := alpha_pos hm
  have hhalf : 0 ≤ Real.sin (α m / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [alpha_le_half hm, Real.pi_pos])
  have htop : ((b : ℝ) + 1/2) * α m ≤ Real.pi := by
    calc
      _ ≤ (b+1 : ℕ) * α m := by push_cast; gcongr; norm_num
      _ ≤ _ := mul_alpha_le_pi hm hb
  apply div_le_div_of_nonneg_right _ (sin_alpha_pos hm).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨by positivity, le_trans (by gcongr) htop⟩
    ⟨by positivity, htop⟩ (by gcongr)

/-- An affine upper bound through two successive values of a discretely concave profile. -/
theorem discrete_support (f : ℕ → ℝ) {M q : ℕ} (hq : q < M)
    (hd : ∀ {a b : ℕ}, a ≤ b → b < M → f (b+1) - f b ≤ f (a+1) - f a)
    {s : ℕ} (hs : s ≤ M) :
    f s ≤ f q + ((s : ℝ) - q) * (f (q+1) - f q) := by
  let d := f (q+1) - f q
  change f s ≤ f q + ((s : ℝ) - q) * d
  rcases le_total q s with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep := hd (Nat.le_add_right q k) (show q+k < M by omega)
        have hprev := ih (by omega) (by omega)
        push_cast at hprev ⊢
        rw [show q + (k+1) = q+k+1 by omega]
        have hh : f (q+k+1) ≤ f (q+k) + d := by dsimp [d]; linarith
        linarith
  · have aux : ∀ k t : ℕ, t + k = q →
        f t ≤ f q + ((t : ℝ) - q) * d := by
      intro k
      induction k with
      | zero =>
          intro t ht
          have : t = q := by omega
          simp [this]
      | succ k ih =>
          intro t ht
          have hprev := ih (t+1) (by omega)
          have hstep := hd (show t ≤ q by omega) hq
          have hh : f t ≤ f (t+1) - d := by dsimp [d]; linarith
          push_cast at hprev
          linarith
    exact aux (q-s) s (by omega)

noncomputable def balancedTotal (m n : ℕ) : ℝ :=
  ((n - m % n : ℕ) : ℝ) * profile m (m / n) + ((m % n : ℕ) : ℝ) * profile m (m / n + 1)

theorem profile_sum_le_balanced {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    (s : Fin n → ℕ) (hs : ∑ j, s j = m) :
    ∑ j, profile m (s j) ≤ balancedTotal m n := by
  by_cases hn1 : n = 1
  · subst n
    simpa [balancedTotal, Nat.mod_one] using congrArg (profile m) (show s 0 = m by simpa using hs) |>.le
  let q := m / n
  let r := m % n
  have hr : r < n := Nat.mod_lt _ hn
  have hqr : r + n*q = m := Nat.mod_add_div _ _
  have hq : q < m := Nat.div_lt_self (by omega) (by omega)
  have hcast : (r : ℝ) + n*q = m := by exact_mod_cast hqr
  have hsum : ∑ j, (s j : ℝ) = m := by exact_mod_cast hs
  calc
    ∑ j, profile m (s j) ≤
        ∑ j : Fin n, (profile m q + ((s j : ℝ) - q) * (profile m (q+1) - profile m q)) := by
      apply sum_le_sum
      intro j _
      have hj : s j ≤ m := hs ▸ single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ j)
      exact discrete_support _ hq (fun hab hb => diff_antitone hm hab hb) hj
    _ = balancedTotal m n := by
      rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, hsum]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold balancedTotal
      change (n : ℝ) * profile m q + (m - n*q) * (profile m (q+1) - profile m q) =
        (↑(n-r) : ℝ) * profile m q + r * profile m (q+1)
      rw [Nat.cast_sub hr.le, show (m : ℝ) - n*q = r by linarith]
      ring

open Complex in
noncomputable def cis (x : ℝ) : ℂ := exp (x * I)

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp [cis, add_mul, Complex.exp_add]

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_neg_mul (x : ℝ) : cis (-x) * cis x = 1 := by
  rw [← cis_add, neg_add_cancel, cis_zero]

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem cis_sub_neg (x : ℝ) :
    cis x - cis (-x) = 2 * Complex.I * (Real.sin x : ℂ) := by
  simp only [cis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  ring

noncomputable def root (m : ℕ) : ℂ := cis (2 * α m)

theorem root_pow (m k : ℕ) : root m ^ k = cis (2 * α m * k) := by
  unfold root cis
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem root_pow_period {m : ℕ} (hm : 2 ≤ m) : root m ^ m = 1 := by
  rw [root_pow, show (2 * α m * m : ℝ) = 2 * Real.pi by unfold α; field_simp]
  simp [cis]

theorem norm_root_pow (m k : ℕ) : ‖root m ^ k‖ = 1 := by
  rw [root_pow, norm_cis]

theorem consecutive_sum {m : ℕ} (hm : 2 ≤ m) (s : ℕ) (c : ℝ) :
    ∑ k ∈ range s, (cis c * root m ^ k) =
      cis (c + ((s : ℝ)-1) * α m) * (profile m s : ℂ) := by
  have chord (t : ℝ) : cis (2*t) - 1 = cis t * (2 * Complex.I * (Real.sin t : ℂ)) := by
    rw [← cis_sub_neg, mul_sub, ← cis_add, mul_comm (cis t) (cis (-t)), cis_neg_mul,
      show t+t = 2*t by ring]
  have hα : Real.sin (α m) ≠ 0 := (sin_alpha_pos hm).ne'
  have hαc : (Real.sin (α m) : ℂ) ≠ 0 := by exact_mod_cast hα
  have hroot : root m - 1 ≠ 0 := by
    rw [root, chord]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (by simp) hαc)
  apply mul_right_cancel₀ hroot
  rw [← mul_sum, mul_assoc, geom_sum_mul, root_pow, root, chord,
    show 2 * α m * s = 2 * ((s : ℝ) * α m) by ring, chord]
  unfold profile
  rw [Complex.ofReal_div]
  have hphase : cis (c + ((s : ℝ)-1) * α m) * cis (α m) = cis c * cis (s * α m) := by
    rw [← cis_add, ← cis_add]
    congr 1
    ring
  calc
    _ = (cis c * cis (s * α m)) * (2 * Complex.I * (Real.sin (s * α m) : ℂ)) := by ring
    _ = _ := by rw [← hphase]; field_simp

theorem norm_consecutive_sum {m : ℕ} (hm : 2 ≤ m) {s : ℕ} (hs : s ≤ m) (c : ℝ) :
    ‖∑ k ∈ range s, (cis c * root m ^ k)‖ = profile m s := by
  rw [consecutive_sum hm, norm_mul, norm_cis, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (profile_nonneg hm hs)]

theorem norm_add_phase_sq (x y z : ℂ) (hz : ‖z‖ = 1) :
    ‖x + z*y‖^2 = ‖x‖^2 + ‖y‖^2 + 2 * (star x * y * z).re := by
  rw [add_comm x (z*y), ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  simp only [Complex.normSq_eq_norm_sq, norm_mul, hz, one_mul, Complex.star_def]
  ring_nf

end FiniteCircular
