import NativeSlotCenter
namespace NativeSlotOffset
open NativeSlotFirst Finset Real
noncomputable section

abbrev V := Fin 18 → ℝ

def data (x : ℝ) : V := fun i => signal (x+θ i.val)
def avg (u : V) := (∑ i, u i)/18
def remove (u : V) : V := fun i => u i-avg u

theorem zeroMean (x : ℝ) : avg (data x) = 0 := by
  unfold avg data
  rw [Fin.sum_univ_eq_sum_range (fun k => signal (x+θ k)) 18]
  have h (j : ℕ) (p : 0 < j) (q : j < 18) :
      ∑ k ∈ range 18, sin (j*(x+θ k)) = 0 := by
    simp_rw [mul_add]
    exact cancel _ _ p q
  have h1 := h 1 (by decide) (by decide)
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  norm_num at h1 h2 h3 h4 h5 h6
  simp only [signal,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,← sum_div,← mul_sum,
    h1,h2,h3,h4,h5,h6]
  norm_num

theorem invariant (u : V) (c : ℝ) : remove (fun i => u i+c) = remove u := by
  funext i
  simp [remove,avg,sum_add_distrib]
  ring

theorem energy (u v : V) :
    (∑ i, (remove u i-remove v i)^2) =
      (∑ i, (u i-v i)^2)-18*(avg u-avg v)^2 := by
  have h (i : Fin 18) : (remove u i-remove v i)^2 =
      (u i-v i)^2 - 2*(avg u-avg v)*(u i-v i) + (avg u-avg v)^2 := by
    unfold remove
    ring
  simp only [h,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,avg]
  push_cast
  ring

theorem decoder :
    ∃ f : V → ℂ, (∀ x, f (data x) = ⟨cos (6*x),sin (6*x)⟩) ∧
      (∀ u c, f (fun i => u i+c) = f u) ∧
      ∀ u v, ‖f u-f v‖^2 ≤ 4/21*((∑ i, (u i-v i)^2)-18*(avg u-avg v)^2) := by
  obtain ⟨g,h,k⟩ := NativeSlotCenter.decoder
  refine ⟨fun u => g (WithLp.toLp 2 (remove u)),?_,?_,?_⟩
  · intro x
    have e : remove (data x) = data x := by funext i; simp [remove,zeroMean]
    dsimp only
    rw [e]
    exact h x
  · intro u c
    dsimp only
    rw [invariant]
  · intro u v
    rw [← energy]
    have w := k (WithLp.toLp 2 (remove u)) (WithLp.toLp 2 (remove v))
    simpa only [EuclideanSpace.norm_sq_eq,PiLp.sub_apply,Real.norm_eq_abs,sq_abs] using w

#print axioms decoder
#print axioms zeroMean
#print axioms invariant
#print axioms energy
end
end NativeSlotOffset
