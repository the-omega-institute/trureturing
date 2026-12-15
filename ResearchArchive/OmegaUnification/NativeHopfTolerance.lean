import NativeHopfCompare
namespace NativeHopfTolerance
open NativeWords NativeHopfLocalGap NativeHopfCompare Filter Real
noncomputable section

def wide (m : ℕ → ℕ) (w : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) (n : ℕ) :=
  recoverSignal (m n) (probe 1 n) (w n)

theorem cap (m : ℕ → ℕ) (w : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) (n : ℕ) (hn : 2 ≤ n) :
    |wide m w n| ≤ 128*windowRate n := by
  let j := probe 1 n
  have jp : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by unfold j probe; omega)
  have h : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have p : 0 < windowRate n := div_pos (pow_pos (log_pos h) _) (by linarith)
  have lo : 1 < ((⌊1/windowRate n⌋₊:ℝ)+1)*windowRate n :=
    (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  have hj : (⌊1/windowRate n⌋₊:ℝ) ≤ j := by
    exact_mod_cast (show ⌊1/windowRate n⌋₊ ≤ j from le_max_right _ _)
  have step : 1 ≤ 2*j*windowRate n := by
    apply lo.le.trans
    apply mul_le_mul_of_nonneg_right _ p.le
    linarith
  let y := (strip (m n) j (w n)).2
  have u : |128*arcsin y/π| ≤ 64 := by
    have l := arcsin_le_pi_div_two (-y)
    rw [arcsin_neg] at l
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ pi_pos]; linarith
    · rw [div_le_iff₀ pi_pos]; linarith [arcsin_le_pi_div_two y]
  change |128*arcsin y/π/j| ≤ _
  have pos : 0 < (j:ℝ) := by linarith
  rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]
  linarith

theorem toleranceRH (S : Finset ℕ) (m l : ℕ → ℕ) (r : ℕ → ℝ)
    (w : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) :
    RiemannHypothesis ↔ controlled (fun n => output S l 1 r n - wide m w n) := by
  rw [← criterion S l 1 (by decide) r]
  constructor
  · rintro ⟨C,hC,t⟩
    refine ⟨C+128,by positivity,?_⟩
    filter_upwards [t,eventually_ge_atTop 2] with n b hn
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add b (cap m w n hn))
  · rintro ⟨C,hC,t⟩
    refine ⟨C+128,by positivity,?_⟩
    filter_upwards [t,eventually_ge_atTop 2] with n b hn
    rw [add_mul]
    have u := (abs_add_le (output S l 1 r n - wide m w n) (wide m w n)).trans
      (add_le_add b (cap m w n hn))
    rwa [sub_add_cancel] at u

#print axioms cap
#print axioms toleranceRH
end
end NativeHopfTolerance
