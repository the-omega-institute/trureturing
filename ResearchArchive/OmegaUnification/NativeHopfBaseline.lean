import NativeHopfGain
namespace NativeHopfBaseline
open NativeHopfBridge NativeHopfInfluence NativeHopfGain Real
noncomputable section

theorem orient (x : ℝ) :
    (∀ t, fold (x+t) = fold (fold x+t)) ∨
    (∀ t, fold (x+t) = fold (fold x-t)) := by
  have h : sin (π*fold x/128) = sin (π*x/128) := by
    rw [show π*fold x/128 = arcsin (sin (π*x/128)) by unfold fold; field_simp]
    exact sin_arcsin (neg_one_le_sin _) (sin_le_one _)
  have e : cos (π*x/128)^2 = cos (π*fold x/128)^2 := by
    have u := sin_sq_add_cos_sq (π*fold x/128)
    rw [h] at u
    linarith [sin_sq_add_cos_sq (π*x/128)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with u|u
  · left
    intro t
    unfold fold at *
    rw [mul_add,mul_add π (128 * _ / π),add_div,add_div,sin_add,sin_add,h,u]
  · right
    intro t
    unfold fold at *
    rw [mul_add,mul_sub π (128 * _ / π),add_div,sub_div,sin_add,sin_sub,h,u]
    ring_nf

theorem center (y t : ℝ) (hy : |y| ≤ 64) : |fold (y+t)-y| ≤ |t| := by
  have v := abs_le.mp hy
  have b := abs_le.mp ((cap (y+t)).trans (min_le_left _ _))
  by_cases ht : 128 ≤ |t|
  · rw [abs_le]; constructor <;> linarith
  have p := abs_lt.mp (lt_of_not_ge ht)
  by_cases h : |y+t| ≤ 64
  · rw [linear _ h,add_sub_cancel_left]
  rcases lt_or_gt_of_ne (show y+t ≠ 0 by intro e; rw [e] at h; norm_num at h) with l|l
  · rw [abs_of_neg l] at h
    have z : fold (y+t) = fold (-128-(y+t)) := by
      unfold fold
      rw [show π*(-128-(y+t))/128 = -π-π*(y+t)/128 by ring,
        sin_sub,sin_neg,cos_neg,sin_pi,cos_pi]
      ring_nf
    rw [z,linear _ (abs_le.mpr (by constructor <;> linarith)),abs_of_neg (show t < 0 by linarith),abs_le]
    constructor <;> linarith
  · rw [abs_of_pos l] at h
    have z : fold (y+t) = fold (128-(y+t)) := by
      unfold fold
      rw [show π*(128-(y+t))/128 = π-π*(y+t)/128 by ring,sin_pi_sub]
    rw [z,linear _ (abs_le.mpr (by constructor <;> linarith)),abs_of_pos (show 0 < t by linarith),abs_le]
    constructor <;> linarith

theorem lip (x t : ℝ) : |fold (x+t)-fold x| ≤ |t| := by
  have h := (cap x).trans (min_le_left _ _)
  rcases orient x with q|q
  · rw [q]; exact center _ _ h
  · rw [q,sub_eq_add_neg (fold x)]
    simpa only [abs_neg] using center _ (-t) h

open Finset hiding fold

def total (d j n : ℕ) (f : ℕ → ℝ) :=
  ∑ k ∈ range (d+j+1), coeff d j k * f (2^k*n)

theorem span (d j n : ℕ) (hn : 0 < n) (ε : ℝ) (he : 0 ≤ ε) (t : ℝ) :
    (∃ h : ℕ → ℝ, (∀ m, |h m| ≤ ε) ∧ total d j n h = t) ↔ |t| ≤ gain d j*ε := by
  constructor
  · rintro ⟨h,b,rfl⟩
    unfold total gain
    rw [sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (b _) (abs_nonneg _)
  · intro ht
    obtain ⟨u,hu,e⟩ : ∃ u, |u| ≤ ε ∧ gain d j*u = t := by
      by_cases z : gain d j = 0
      · rw [z,zero_mul,abs_nonpos_iff] at ht
        exact ⟨0,by simpa using he,by rw [mul_zero,ht]⟩
      have p : 0 < gain d j := lt_of_le_of_ne
        (by unfold gain; exact sum_nonneg fun _ _ => abs_nonneg _) (Ne.symm z)
      refine ⟨t/gain d j,?_,mul_div_cancel₀ _ z⟩
      rw [abs_div,abs_of_pos p,div_le_iff₀ p,mul_comm ε]
      exact ht
    let h := fun m : ℕ => if 0 ≤ coeff d j (Nat.log 2 (m/n)) then u else -u
    refine ⟨h,fun m => ?_,?_⟩
    · unfold h
      split <;> simpa using hu
    rw [← e]
    unfold total gain
    rw [sum_mul]
    apply sum_congr rfl
    intro k _
    unfold h
    rw [Nat.mul_div_cancel _ hn,Nat.log_pow (by decide : 1 < (2:ℕ))]
    split
    · next q => rw [abs_of_nonneg q]
    · next q => rw [abs_of_neg (lt_of_not_ge q)]; ring

theorem reach (d n : ℕ) (hn : 0 < n) (a : ℕ → ℕ) (ε : ℝ) (he : 0 ≤ ε)
    (f : ℕ → ℝ) (z : ℝ) :
    (∃ h : ℕ → ℝ, (∀ m, |h m| ≤ ε) ∧ bridge d a (raw (f+h)) n = z) ↔
    |z| ≤ 64 ∧ |z-bridge d a (raw f) n| ≤ gain d (a n)*ε := by
  let x := total d (a n) n f
  have e (h : ℕ → ℝ) : bridge d a (raw (f+h)) n = fold (x+total d (a n) n h) := by
    rw [expand _ _ hn]
    simp only [x,total,Pi.add_apply,mul_add,sum_add_distrib]
  rw [expand _ _ hn a f]
  change _ ↔ |z| ≤ 64 ∧ |z-fold x| ≤ _
  constructor
  · rintro ⟨h,b,rfl⟩
    rw [e]
    exact ⟨(cap _).trans (min_le_left _ _),
      (lip _ _).trans ((span _ _ _ hn ε he _).mp ⟨h,b,rfl⟩)⟩
  · rintro ⟨hz,ht⟩
    rcases orient x with q|q
    · obtain ⟨h,b,u⟩ := (span d (a n) n hn ε he _).mpr ht
      exact ⟨h,b,by rw [e,u,q,add_sub_cancel,linear z hz]⟩
    · rw [abs_sub_comm] at ht
      obtain ⟨h,b,u⟩ := (span d (a n) n hn ε he _).mpr ht
      exact ⟨h,b,by rw [e,u,q,sub_sub_cancel,linear z hz]⟩

#print axioms reach
#print axioms lip
end
end NativeHopfBaseline
