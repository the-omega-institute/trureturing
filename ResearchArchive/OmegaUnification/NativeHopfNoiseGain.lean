import NativeHopfTruncate
namespace NativeHopfNoiseGain
open NativeWords NativeHopfCanonical NativeHopfTruncate Filter Finset
noncomputable section

def gain (J : ℕ) : ℝ := J*((J:ℝ)+1)/2

def measured (S : Finset ℕ) (n J : ℕ) (e : ℕ → ℝ) :=
  ∑ j ∈ range J, ((j:ℝ)+1)*(signedArc S (2^j*n)+e j)

theorem weights (J : ℕ) : (∑ j ∈ range J, ((j:ℝ)+1)) = gain J := by
  induction J with
  | zero => simp [gain]
  | succ J ih =>
    rw [sum_range_succ,ih]
    unfold gain
    push_cast
    ring

theorem perturb (S : Finset ℕ) (n J : ℕ) (ε : ℝ) (e : ℕ → ℝ)
    (he : ∀ j < J, |e j| ≤ ε) :
    |measured S n J e - approx S n J| ≤ gain J * ε := by
  unfold measured approx
  simp only [mul_add,sum_add_distrib,add_sub_cancel_left]
  rw [← weights,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (j:ℝ)+1 by positivity)]
  exact mul_le_mul_of_nonneg_left (he j (mem_range.mp hj)) (by positivity)

theorem constant (S : Finset ℕ) (n J : ℕ) (c : ℝ) :
    measured S n J (fun _ => c) = approx S n J + gain J*c := by
  unfold measured approx
  simp only [mul_add]
  rw [sum_add_distrib,← sum_mul,weights]

theorem sharp (S : Finset ℕ) (n J : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (B : ℝ) :
    (∀ e : ℕ → ℝ, (∀ j < J, |e j| ≤ ε) → |remainder S n - measured S n J e| ≤ B) ↔
      |remainder S n - approx S n J| + gain J*ε ≤ B := by
  constructor
  · intro h
    have a := h (fun _ => ε) (by simp [abs_of_nonneg hε])
    have b := h (fun _ => -ε) (by simp [abs_of_nonneg hε])
    rw [constant,abs_le] at a b
    rcases le_total 0 (remainder S n - approx S n J) with u|u
    · rw [abs_of_nonneg u]
      linarith
    · rw [abs_of_nonpos u]
      linarith
  · intro h e he
    have b := perturb S n J ε e he
    rw [abs_sub_comm] at b
    exact (abs_sub_le _ (approx S n J) _).trans ((add_le_add le_rfl b).trans h)

theorem noisy_bound (S : Finset ℕ) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ (J : ℕ) (ε : ℝ), 0 ≤ ε →
      ∀ e : ℕ → ℝ, (∀ j < J, |e j| ≤ ε) → |remainder S n - measured S n J e| ≤
        (1+7*(J:ℝ)/4)*(C*windowRate n*(3/4:ℝ)^J) + gain J*ε := by
  obtain ⟨C,hC,h⟩ := truncation S rh
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  intro J ε hε
  exact (sharp S n J ε hε _).mpr (add_le_add (hn J) le_rfl)

#print axioms sharp
#print axioms noisy_bound
end
end NativeHopfNoiseGain
