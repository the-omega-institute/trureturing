/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/Arithmetic
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Arithmetic constraints on nearly equal four-piece areas. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Arithmetic constraints on nearly equal four-piece areas. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

theorem chord_not_unit (n x : ℤ) :
    2 * x^2 - 5 * n^2 ≠ 1 ∧ 2 * x^2 - 5 * n^2 ≠ -1 := by
  constructor <;> intro h
  all_goals
    have h5 := congrArg (fun t : ℤ => (t : ZMod 5)) h
    push_cast at h5
    have hz : (5 : ZMod 5) = 0 := by decide
    simp only [hz, zero_mul, sub_zero] at h5
    generalize (x : ZMod 5) = r at h5
    fin_cases r <;> revert h5 <;> decide

def profile (n u v : ℤ) : ℤ :=
  2*u*v - (max (u-n) 0)^2 - (max (v-n) 0)^2

theorem profile_swap (n u v : ℤ) : profile n u v = profile n v u := by
  unfold profile
  ring

private theorem sq_max_step (u n : ℤ) :
    (max (u+1-n) 0)^2 - (max (u-n) 0)^2 =
      if u < n then 0 else 2*(u-n)+1 := by
  by_cases h : u < n
  · simp [h, max_eq_right (show u+1-n ≤ 0 by omega),
      max_eq_right (show u-n ≤ 0 by omega)]
  · simp only [h, ite_false, max_eq_left (show 0 ≤ u+1-n by omega),
      max_eq_left (show 0 ≤ u-n by omega)]
    ring

theorem profile_step (n u v : ℤ) :
    profile n (u+1) (v+1) - profile n u v =
      if u < n then (if v < n then 2*(u+v+1) else 2*u+2*n+1)
      else (if v < n then 2*v+2*n+1 else 4*n) := by
  rw [show profile n (u+1) (v+1) - profile n u v =
      2*(u+v+1) - ((max (u+1-n) 0)^2 - (max (u-n) 0)^2)
        - ((max (v+1-n) 0)^2 - (max (v-n) 0)^2) by
    unfold profile
    ring, sq_max_step, sq_max_step]
  split <;> split <;> ring

private theorem profile_step_gap {n u v : ℤ} (hn : 1 ≤ n) (hu : 1 ≤ u)
    (hv : 1 ≤ v) : profile n u v + 1 < profile n (u+1) (v+1) := by
  have h := profile_step n u v
  split at h <;> split at h <;> omega

private theorem profile_nat_mono {n u v : ℤ} (hn : 1 ≤ n) (hu : 1 ≤ u)
    (hv : 1 ≤ v) (k : ℕ) : profile n u v ≤ profile n (u+k) (v+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := profile_step_gap hn (u := u + k) (v := v + k) (by omega) (by omega)
    push_cast
    exact le_trans ih (by simpa only [add_assoc] using le_of_lt (lt_trans
      (show profile n (u + k) (v + k) < profile n (u + k) (v + k) + 1 by omega) hs))

private theorem profile_pos_shift {n u v w : ℤ} (hn : 1 ≤ n) (hu : 1 ≤ u)
    (hv : 1 ≤ v) (hw : 1 ≤ w) :
    profile n u v + 1 < profile n (u+w) (v+w) := by
  have hs := profile_step_gap hn hu hv
  have hk : ((w-1).toNat : ℤ) = w-1 := Int.toNat_of_nonneg (by omega)
  have hm := profile_nat_mono hn (u := u+1) (v := v+1) (by omega) (by omega)
    (w-1).toNat
  rw [hk, show u+1+(w-1) = u+w by omega, show v+1+(w-1) = v+w by omega] at hm
  exact lt_of_lt_of_le hs hm

theorem two_y_close_forces_alignment {n u v u' v' : ℤ}
    (hn : 1 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v) (hu' : 1 ≤ u') (hv' : 1 ≤ v')
    (hcross : u+u' = v+v')
    (h₁ : profile n u v ≤ profile n u' v' + 1)
    (h₂ : profile n u' v' ≤ profile n u v + 1) :
    u = v' ∧ v = u' := by
  rw [profile_swap n u' v'] at h₁ h₂
  rcases lt_trichotomy u v' with h | h | h
  · have hg := profile_pos_shift hn hu hv (w := v'-u) (by omega)
    rw [show u+(v'-u) = v' by omega, show v+(v'-u) = u' by omega] at hg
    omega
  · omega
  · have hg := profile_pos_shift hn hv' hu' (w := u-v') (by omega)
    rw [show v'+(u-v') = u by omega, show u'+(u-v') = v by omega] at hg
    omega

private theorem profile_step_large {n u v : ℤ} (hn : 1 ≤ n)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (harea : n^2 < profile n u v) :
    profile n u v + n < profile n (u+1) (v+1) := by
  have hstep := profile_step n u v
  by_cases hun : u < n <;> by_cases hvn : v < n <;> simp only [hun, hvn, ite_true, ite_false] at hstep
  · rw [profile, max_eq_right (by omega : u-n ≤ 0),
      max_eq_right (by omega : v-n ≤ 0)] at harea
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at harea
    have hsum : n < u+v := by
      by_contra! h
      have hmul := mul_nonneg (show 0 ≤ n-(u+v) by omega)
        (show 0 ≤ n+(u+v) by omega)
      nlinarith only [harea, hmul, sq_nonneg (u-v)]
    omega
  · omega
  · omega
  · omega

private theorem profile_shift_large {n u v w : ℤ} (hn : 1 ≤ n)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (harea : n^2 < profile n u v) (hw : 1 ≤ w) :
    profile n u v + n < profile n (u+w) (v+w) := by
  have hm := profile_nat_mono hn (u := u+1) (v := v+1) (by omega) (by omega) (w-1).toNat
  rw [Int.toNat_of_nonneg (show 0 ≤ w-1 by omega),
    show u+1+(w-1) = u+w by omega, show v+1+(w-1) = v+w by omega] at hm
  exact lt_of_lt_of_le (profile_step_large hn hu hv harea) hm

theorem two_y_small_defect_alignment {n u v u' v' : ℤ}
    (hn : 1 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v) (hu' : 1 ≤ u') (hv' : 1 ≤ v')
    (hcross : u+u' = v+v')
    (harea : n^2 < profile n u v) (harea' : n^2 < profile n u' v')
    (h₁ : profile n u v < profile n u' v' + n)
    (h₂ : profile n u' v' < profile n u v + n) :
    u = v' ∧ v = u' := by
  rw [profile_swap n u' v'] at h₁ h₂ harea'
  rcases lt_trichotomy u v' with h | h | h
  · have hg := profile_shift_large hn hu hv harea (w := v'-u) (by omega)
    rw [show u+(v'-u) = v' by omega, show v+(v'-u) = u' by omega] at hg
    omega
  · omega
  · have hg := profile_shift_large hn hv' hu' harea' (w := u-v') (by omega)
    rw [show v'+(u-v') = u by omega, show u'+(u-v') = v by omega] at hg
    omega

theorem y_gaps_ge {n p q : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : p+q < n) :
    (q*(6*n-4*p-3*q) = 0 ∨ max 2 n ≤ q*(6*n-4*p-3*q)) ∧
    (2*p*(3*n+q) = 0 ∨ max 2 n ≤ 2*p*(3*n+q)) := by
  constructor
  · by_cases h : q = 0
    · simp [h]
    · right
      calc
        max 2 n ≤ 6*n-4*p-3*q := max_le (by omega) (by omega)
        _ = 1*(6*n-4*p-3*q) := (one_mul _).symm
        _ ≤ q*(6*n-4*p-3*q) := mul_le_mul_of_nonneg_right (by omega) (by omega)
  · by_cases h : p = 0
    · simp [h]
    · right
      calc
        max 2 n ≤ 3*n+q := max_le (by omega) (by omega)
        _ ≤ (2*p)*(3*n+q) := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (show 1 ≤ 2*p by omega) (show 0 ≤ 3*n+q by omega)

theorem y_gaps {n p q : ℤ} (_hn : 1 ≤ n) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : p+q < n) :
    (q*(6*n-4*p-3*q) = 0 ∨ 1 < q*(6*n-4*p-3*q)) ∧
    (2*p*(3*n+q) = 0 ∨ 1 < 2*p*(3*n+q)) := by
  obtain ⟨h₁, h₂⟩ := y_gaps_ge hp hq hd
  have htwo : (2 : ℤ) ≤ max 2 n := le_max_left _ _
  exact ⟨h₁.imp_right (by omega), h₂.imp_right (by omega)⟩

def outer (n a b : ℤ) : ℤ := 2 * (n + b) * (n - a) - b^2

private theorem outer_mono_second {n a b c : ℤ} (hbc : b ≤ c) (h : a + c ≤ n) :
    outer n a b ≤ outer n a c := by
  have he : outer n a c - outer n a b = (c-b) * (2*(n-a)-c-b) := by
    unfold outer
    ring
  have hp : 0 ≤ (c-b) * (2*(n-a)-c-b) := mul_nonneg (by omega) (by omega)
  omega

private theorem outer_first_gap {n a b c : ℤ} (hn : 0 ≤ n) (hc : 0 ≤ c) (hab : a < b) :
    outer n b c + 2*n ≤ outer n a c := by
  have he : outer n a c - outer n b c = 2 * (b-a) * (n+c) := by
    unfold outer
    ring
  have hp : 0 ≤ (b-a-1) * (n+c) := mul_nonneg (by omega) (by omega)
  nlinarith only [he, hp, hn, hc]

private theorem pinwheel_min_first_close {n a b c : ℤ} (hn : 1 ≤ n)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hac : a ≤ c) (ham : a+b ≤ n)
    (h₁ : outer n a b < outer n b c + 2*n)
    (h₂ : outer n a b < outer n c a + 2*n) :
    a = b ∧ b = c := by
  by_cases hbc : c ≤ b
  · have hmono := outer_mono_second hbc ham
    by_cases h : a < b
    · have hgap := outer_first_gap (n := n) (by omega) hc h
      omega
    · omega
  · have hmono := outer_mono_second hab ham
    have hgap := outer_first_gap (n := n) (by omega) ha (show a < c by omega)
    omega

theorem pinwheel_alignment_of_close_areas {n a b c : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : a+b ≤ n) (hbc : b+c ≤ n) (hca : c+a ≤ n)
    (h₁₂ : outer n a b < outer n b c + 2*n)
    (h₁₃ : outer n a b < outer n c a + 2*n)
    (h₂₃ : outer n b c < outer n c a + 2*n)
    (h₂₁ : outer n b c < outer n a b + 2*n)
    (h₃₁ : outer n c a < outer n a b + 2*n)
    (h₃₂ : outer n c a < outer n b c + 2*n) :
    a = b ∧ b = c := by
  by_cases hn : 1 ≤ n
  case neg => exact ⟨by omega, by omega⟩
  by_cases ab : a ≤ b
  · by_cases ac : a ≤ c
    · exact pinwheel_min_first_close hn ha hc ab ac hab h₁₂ h₁₃
    · obtain ⟨h₁, h₂⟩ := pinwheel_min_first_close hn hc hb (by omega) (by omega) hca h₃₁ h₃₂
      omega
  · by_cases bc : b ≤ c
    · obtain ⟨h₁, h₂⟩ := pinwheel_min_first_close hn hb ha bc (by omega) hbc h₂₃ h₂₁
      omega
    · obtain ⟨h₁, h₂⟩ := pinwheel_min_first_close hn hc hb (by omega) (by omega) hca h₃₁ h₃₂
      omega

theorem pinwheel_close_forces_symmetry {n a b c : ℤ} (hn : 2 ≤ n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : a+b ≤ n) (hbc : b+c ≤ n) (hca : c+a ≤ n)
    (h₁₂ : outer n a b ≤ outer n b c + 2)
    (h₁₃ : outer n a b ≤ outer n c a + 2)
    (h₂₃ : outer n b c ≤ outer n c a + 2)
    (h₂₁ : outer n b c ≤ outer n a b + 2)
    (h₃₁ : outer n c a ≤ outer n a b + 2)
    (h₃₂ : outer n c a ≤ outer n b c + 2) :
    a = b ∧ b = c := by
  exact pinwheel_alignment_of_close_areas ha hb hc hab hbc hca
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem pinwheel_sign_transition {x y z : ℝ}
    (h : ¬ (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z)) (hpos : 0 < x+y+z) :
    (x ≤ 0 ∧ 0 ≤ y) ∨ (y ≤ 0 ∧ 0 ≤ z) ∨ (z ≤ 0 ∧ 0 ≤ x) := by
  rcases lt_or_ge x 0 with hx | hx
  · rcases le_or_gt 0 y with hy | hy
    · exact Or.inl ⟨hx.le, hy⟩
    · exact Or.inr (Or.inl ⟨hy.le, by linarith⟩)
  · rcases lt_or_ge z 0 with hz | hz
    · exact Or.inr (Or.inr ⟨hz.le, hx⟩)
    · exact Or.inr (Or.inl ⟨le_of_not_ge (fun hy => h ⟨hx, hy, hz⟩), hz⟩)

end D5.S3.Geometry.Polygons.Roldan.FourPiece
