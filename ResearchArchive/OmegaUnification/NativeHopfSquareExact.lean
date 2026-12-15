import NativeHopfThreshold
import NativeHopfSquare
namespace NativeHopfSquareExact
open NativeWords NativeHopfCanonical NativeHopfNormal NativeHopfSquare NativeHopfExact
open NativeHopfWrapped NativeHopfTotal Finset Filter
open scoped Topology
noncomputable section

def worst (f : ℕ → ℝ) (n J : ℕ) (x ε : ℝ) :=
  min 128 (circular (square f n J - x) + (J:ℝ)^2 * radius ε)

theorem exact_max (f : ℕ → ℝ) (n J : ℕ) (hj : 0 < J) (g : ℕ → Fin 64)
    (x ε : ℝ) (he : 0 ≤ ε) :
    IsGreatest {d : ℝ | ∃ y : ℕ → ℝ,
      (∀ m, compatible (g m) (y m) (f m) ε) ∧ d = circular (square y n J - x)}
      (worst f n J x ε) := by
  have hg : 0 < (J:ℝ)^2 := by positivity
  have hr := (show 0 ≤ min 1 ε by positivity).trans (NativeHopfThreshold.sandwich ε he).1
  unfold worst
  constructor
  · obtain ⟨u,hu,eq⟩ := attain (square f n J-x) ((J:ℝ)^2*radius ε) (mul_nonneg hg.le hr)
    let t := u/(J:ℝ)^2
    have ht : |t| ≤ radius ε := by
      unfold t
      rw [abs_div,abs_of_pos hg,div_le_iff₀ hg,mul_comm]
      exact hu
    refine ⟨fun m => f m+t, ?_, ?_⟩
    · intro m
      rw [single _ _ _ _ he,add_sub_cancel_left]
      exact (cap _).trans ((min_le_right _ _).trans ht)
    · have a : square (fun m => f m+t) n J = square f n J + (J:ℝ)^2*t := by
        simp [square,dyadicSum,sum_add_distrib]
        ring
      rw [a,show (J:ℝ)^2*t = u by exact mul_div_cancel₀ _ hg.ne',add_sub_right_comm,eq]
  · rintro d ⟨y,hy,rfl⟩
    let e := fun m => reduceArc (y m-f m)
    let k := fun m => branch (y m-f m)
    have h (m : ℕ) : |e m| ≤ radius ε := by
      unfold e
      rw [← nearest]
      exact (single _ _ _ _ he).mp (hy m)
    have b (m : ℕ) : |dyadicSum e m J| ≤ (J:ℝ)*radius ε := by
      apply (abs_sum_le_sum_abs _ _).trans
      simpa using (sum_le_sum (s := range J) (fun j _ => h (2^j*m)))
    have c : |square e n J| ≤ (J:ℝ)^2*radius ε := by
      unfold square
      apply (abs_sum_le_sum_abs _ _).trans
      rw [sq,mul_assoc]
      simpa using (sum_le_sum (s := range J) (fun j _ => b (2^j*n)))
    have a : square y n J - x = (square f n J-x) + square e n J +
        256*((∑ i ∈ range J, ∑ j ∈ range J, k (2^j*(2^i*n)) : ℤ):ℝ) := by
      unfold square dyadicSum e reduceArc k
      push_cast
      simp only [sum_sub_distrib,← mul_sum]
      ring
    rw [a,circular_shift,reduce]
    apply (cap _).trans
    apply min_le_min le_rfl
    rw [nearest]
    exact (abs_add_le _ _).trans (add_le_add le_rfl c)

theorem threshold (S : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ ε : ℕ → ℝ, (∀ J, 0 ≤ ε J) →
      (Tendsto (fun J => worst (signedArc S) n J (remainder S n) (ε J)) atTop (𝓝 0) ↔
       Tendsto (fun J : ℕ => (J:ℝ)^2*ε J) atTop (𝓝 0)) := by
  filter_upwards [convergence S] with n hn
  intro ε he
  constructor
  · intro h
    refine squeeze_zero' (Eventually.of_forall fun j => mul_nonneg (sq_nonneg _) (he j)) ?_ h
    filter_upwards [eventually_ge_atTop 1,h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
      with j hj hw
    change worst (signedArc S) n j (remainder S n) (ε j) < 1 at hw
    unfold worst at hw ⊢
    rw [nearest] at hw ⊢
    have small := (min_lt_iff.mp hw).resolve_left (by norm_num)
    rw [min_eq_right (by linarith)]
    have u := mul_le_mul_of_nonneg_left (NativeHopfThreshold.sandwich _ (he j)).1
      (sq_nonneg (j:ℝ))
    have m : ε j ≤ 1 := by
      by_contra! q
      rw [min_eq_left q.le] at u
      have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
      nlinarith [abs_nonneg (reduceArc (square (signedArc S) n j - remainder S n))]
    rw [min_eq_right m] at u
    exact u.trans (le_add_of_nonneg_left (abs_nonneg _))
  · intro h
    have ht := (hn.sub_const (remainder S n)).abs.add (h.const_mul 128)
    rw [sub_self,abs_zero,mul_zero,add_zero] at ht
    refine squeeze_zero (fun j => ?_) (fun j => ?_) ht
    · unfold worst
      rw [nearest]
      have hr := (show 0 ≤ min 1 (ε j) by have := he j; positivity).trans
        (NativeHopfThreshold.sandwich _ (he j)).1
      exact le_min (by norm_num) (by positivity)
    · apply (min_le_right _ _).trans
      apply add_le_add ((cap _).trans (min_le_right _ _))
      linarith [mul_le_mul_of_nonneg_left (NativeHopfThreshold.sandwich _ (he j)).2
        (sq_nonneg (j:ℝ))]

#print axioms threshold
#print axioms exact_max
end
end NativeHopfSquareExact
