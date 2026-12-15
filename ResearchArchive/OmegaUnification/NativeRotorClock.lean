import NativeCertifiedRotor
import NativePrimeClock

namespace NativeRotorClock
open NativeWords NativeWords.PlaneFiber NativeDrive NativePrimeClock NativeClockLi Filter
open scoped Topology

def energyRate (q : ℕ → Quaternion ℚ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    16-cliffEnergy (embedQ (q n)) ≤ C*windowRate n^4

theorem choose_rotors (S : Finset ℕ) (b : ℕ → Bool) :
    ∃ (p : ℕ → ℕ) (q : ℕ → Quaternion ℚ), ∀ n, rotorAt S n (p n) (b n) (q n) := by
  have h (n : ℕ) : ∃ p q, rotorAt S n p (b n) q := (rotor_exists S n (b n)).exists
  choose p q hq using h
  exact ⟨p,q,hq⟩

theorem selected_rate {S : Finset ℕ} {p : ℕ → ℕ} {b : ℕ → Bool} {q : ℕ → Quaternion ℚ}
    (h : ∀ᶠ n in atTop, rotorAt S n (p n) (b n) (q n)) :
    energyRate q ↔ RiemannHypothesis := by
  rw [← rotor_iff_rh S]
  constructor
  · rintro ⟨C,hC,hr⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h,hr] with n hn he
    intro p' b' q' hq
    rw [rotor_invariant hq hn]
    exact he
  · rintro ⟨C,hC,hr⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h,hr] with n hn he
    exact he _ _ _ hn

theorem selected_clock {S : Finset ℕ} {p : ℕ → ℕ} {b : ℕ → Bool} {q : ℕ → Quaternion ℚ}
    (h : ∀ᶠ n in atTop, rotorAt S n (p n) (b n) (q n)) :
    energyRate q ↔ Tendsto scoreGap atTop (𝓝 0) ∧ Tendsto riskGap atTop (𝓝 0) := by
  rw [selected_rate h,← prime_clock S (fun _ => 0)]
  exact (readout_iff_rh S (fun _ => 0)).symm

#print axioms choose_rotors
#print axioms selected_rate
#print axioms selected_clock
end NativeRotorClock
