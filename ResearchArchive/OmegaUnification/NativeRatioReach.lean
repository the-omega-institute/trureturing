import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace NativeRatioReach
noncomputable section

def possible (x g E η r : ℝ) :=
  ∃ n h : ℝ, h ≠ 0 ∧ |n-g*x| ≤ E*|g| ∧ |h-g| ≤ η*|g| ∧ n/h = r

theorem exactRange (x g E η r : ℝ) (hg : g ≠ 0) (he : 0 ≤ E)
    (ht : 0 ≤ η) (hu : η < 1) :
    possible x g E η r ↔ |r-x| ≤ E+η*|r| := by
  constructor
  · rintro ⟨n,h,p,a,b,e⟩
    have z := (div_eq_iff p).mp e
    apply le_of_mul_le_mul_right _ (abs_pos.mpr hg)
    rw [← abs_mul,show (r-x)*g = (n-g*x)-(h-g)*r by rw [z]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,add_mul]
    have := mul_le_mul_of_nonneg_right b (abs_nonneg r)
    linarith
  · intro a
    by_cases hr : r = 0
    · subst r
      simp at a
      refine ⟨0,g,hg,?_,by rw [sub_self,abs_zero]; positivity,by simp⟩
      rw [zero_sub,abs_neg,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right a (abs_nonneg _)
    let t := max (-(η*|r|)) (x-r-E)
    rw [abs_le] at a
    have b : |t| ≤ η*|r| := by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by have := mul_nonneg ht (abs_nonneg r); linarith)
        (by linarith)⟩
    have c : |r+t-x| ≤ E := by
      rw [abs_le]
      unfold t
      constructor
      · linarith [le_max_right (-(η*|r|)) (x-r-E)]
      · rcases le_total (-(η*|r|)) (x-r-E) with h|h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
    have v : |t/r| ≤ η := by rw [abs_div,div_le_iff₀ (abs_pos.mpr hr)]; exact b
    have p : 0 < 1+t/r := by linarith [(abs_le.mp v).1]
    refine ⟨(r+t)*g,(1+t/r)*g,mul_ne_zero p.ne' hg,?_,?_,?_⟩
    · rw [show (r+t)*g-g*x = (r+t-x)*g by ring,abs_mul]
      exact mul_le_mul_of_nonneg_right c (abs_nonneg _)
    · rw [show (1+t/r)*g-g = t/r*g by ring,abs_mul]
      exact mul_le_mul_of_nonneg_right v (abs_nonneg _)
    · rw [mul_div_mul_right _ _ hg,div_eq_iff p.ne']
      field_simp

theorem overlap (x y g k E η : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hg : g ≠ 0) (hk : k ≠ 0) (he : 0 ≤ E) (ht : 0 ≤ η) (hu : η < 1) :
    (∃ r, possible x g E η r ∧ possible y k E η r) ↔
      |x-y| ≤ 2*E+η*(x+y) := by
  simp only [exactRange _ g _ _ _ hg he ht hu,exactRange _ k _ _ _ hk he ht hu,abs_le]
  constructor
  · rintro ⟨r,⟨a,b⟩,⟨c,d⟩⟩
    rcases le_total 0 r with p|p
    · rw [abs_of_nonneg p] at a b c d
      have m : 0 ≤ 1-η := by linarith
      have n : 0 ≤ 1+η := by linarith
      constructor <;> linarith [mul_le_mul_of_nonneg_left a m,mul_le_mul_of_nonneg_left c m,
        mul_le_mul_of_nonneg_left b n,mul_le_mul_of_nonneg_left d n]
    · rw [abs_of_nonpos p] at a c
      have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.le) p
      have t := mul_nonneg ht (add_nonneg hx hy)
      constructor <;> linarith
  · rintro ⟨a,b⟩
    refine ⟨(x+y)/2,?_⟩
    rw [abs_of_nonneg (by positivity : 0 ≤ (x+y)/2)]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

#print axioms overlap
#print axioms exactRange
end
end NativeRatioReach
