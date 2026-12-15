import NativeHopfGapRate
namespace NativeHopfCompare
open NativeHopfLocalGap NativeHopfGapRate NativeWords Filter
noncomputable section

def probe (c : ℝ) (n : ℕ) := max 1 ⌊c/windowRate n⌋₊

theorem compareRH (S : Finset ℕ) (m l : ℕ → ℕ) (e r : ℕ → ℝ) :
    RiemannHypothesis ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      output S m (probe c n) e n = output S l 1 r n := by
  rw [capacity S m e]
  constructor
  · rintro ⟨c,hc,t⟩
    refine ⟨c,hc,?_⟩
    filter_upwards [t,eventual S l 1 (by decide) r,eventual S m 1 (by decide) e,
      eventually_ge_atTop 2] with n b u v hn
    rw [u]
    by_cases h : probe c n = 1
    · rwa [h]
    have p : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have w : 0 < windowRate n := div_pos (pow_pos (Real.log_pos p) _) (by linarith)
    apply b _ (by unfold probe; omega)
    have q : probe c n = ⌊c/windowRate n⌋₊ := by unfold probe at *; omega
    rw [q]
    exact (le_div_iff₀ w).mp (Nat.floor_le (by positivity))
  · rintro ⟨c,hc,t⟩
    refine ⟨c,hc,?_⟩
    filter_upwards [t,eventual S l 1 (by decide) r,eventually_ge_atTop 2] with n b u hn
    intro j hj a
    have p : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have w : 0 < windowRate n := div_pos (pow_pos (Real.log_pos p) _) (by linarith)
    have h : j ≤ probe c n := le_max_of_le_right (Nat.le_floor ((le_div_iff₀ w).mpr a))
    have z := (exactGap (m n) (probe c n) (hj.trans_le h) (signal S n) (e n)).mp (b.trans u)
    apply (exactGap _ _ hj _ _).mpr
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (abs_nonneg _)).trans z

#print axioms compareRH
end
end NativeHopfCompare
