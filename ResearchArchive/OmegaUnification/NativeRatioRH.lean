import NativeMixedNoise
namespace NativeRatioRH
open NativeWords NativeGainRH Real Filter
noncomputable section

theorem normalize (x n h g δ η e : ℝ) (hx : 0 ≤ x) (he : 0 ≤ e) (hg : g ≠ 0)
    (hd : 0 ≤ δ) (hu : δ < 1) (ht : η < 1)
    (hn : |n-g*x| ≤ (δ*x+e)*|g|) (hh : |h-g| ≤ η*|g|) :
    h ≠ 0 ∧ (1-δ)/2*x-e/(1-η) ≤ n/h ∧ n/h ≤ (1+δ)/(1-η)*x+e/(1-η) := by
  have p : 0 < 1-η := by linarith
  have a : |n/g-x| ≤ δ*x+e := by
    rw [div_sub' hg,abs_div,div_le_iff₀ (abs_pos.mpr hg)]
    exact hn
  have b : |h/g-1| ≤ η := by
    rw [div_sub' hg,mul_one,abs_div,div_le_iff₀ (abs_pos.mpr hg)]
    exact hh
  rw [abs_le] at a b
  have l : 1-η ≤ h/g := by linarith
  have r : h/g ≤ 2 := by linarith
  have z := p.trans_le l
  have v : h ≠ 0 := by intro eq; simp [eq] at z
  refine ⟨v,?_⟩
  rw [← div_div_div_cancel_right₀ hg n h,le_div_iff₀ z,div_le_iff₀ z]
  have t : e ≤ e/(1-η)*(h/g) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ p]
    exact mul_le_mul_of_nonneg_left l he
  constructor
  · have w := mul_le_mul_of_nonneg_left r
      (by have := sub_pos.mpr hu; positivity : 0 ≤ (1-δ)/2*x)
    linarith
  · have w := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (1+δ)/(1-η)*x)
    have eq : (1+δ)/(1-η)*x*(1-η) = (1+δ)*x := by field_simp
    linarith

theorem criterion (Y Z O G : ℕ → ℝ) (B δ η : ℝ) (hb : 0 ≤ B)
    (hd : 0 ≤ δ) (hu : δ < 1) (ht : η < 1)
    (hg : ∀ᶠ i in atTop, G i ≠ 0)
    (hn : ∀ᶠ i in atTop, |Y i-Z i-G i*squareError i^2| ≤
      (δ*squareError i^2+B*windowRate i^2)*|G i|)
    (hh : ∀ᶠ i in atTop, |O i-Z i-G i| ≤ η*|G i|) :
    (∀ᶠ i in atTop, O i-Z i ≠ 0) ∧
    (test (fun i => (Y i-Z i)/(O i-Z i)) ↔ RiemannHypothesis) := by
  have p := sub_pos.mpr ht
  have q := sub_pos.mpr hu
  constructor
  · filter_upwards [hg,hn,hh] with i g n h
    exact (normalize _ _ _ _ _ _ _ (sq_nonneg _) (by positivity) g hd hu ht n h).1
  · apply NativeMixedNoise.criterion _ ((1-δ)/2) ((1+δ)/(1-η)) (B/(1-η)) 0
      (by positivity) (by positivity) (by positivity)
    filter_upwards [hg,hn,hh] with i g n h
    rw [sub_zero,div_mul_eq_mul_div B]
    exact (normalize _ _ _ _ _ _ _ (sq_nonneg _) (by positivity) g hd hu ht n h).2

#print axioms criterion
#print axioms normalize
end
end NativeRatioRH
