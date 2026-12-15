import NativePrimeLimit
import NativeClockLi

namespace NativePrimeClock
open NativeWords NativeClockLi NativeLiMass Filter
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open scoped Topology

def primeRate (S : Finset ℕ) (k : ℕ → ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    circular (threeScale (fun j => observed S blockBase j+256*(k j:ℝ)) n) ≤
      C*windowRate n

theorem prime_clock (S : Finset ℕ) (k : ℕ → ℤ) :
    primeRate S k ↔ Tendsto scoreGap atTop (𝓝 0) ∧ Tendsto riskGap atTop (𝓝 0) := by
  unfold primeRate
  rw [readout_iff_rh]
  constructor
  · intro rh
    have he : 2*NativeZeroWindow.tail 0-firstLiMass = 0 := by
      linarith [li_normalization rh]
    rw [← he]
    exact ⟨score_gap_limit,risk_gap_limit⟩
  · intro h
    exact common_zero_iff.mp (Or.inl h.1)

theorem persistent_gap (S : Finset ℕ) (k : ℕ → ℤ) :
    ¬ primeRate S k ↔ ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ T in atTop, ε < scoreGap T ∧ ε < riskGap T := by
  constructor
  · intro h
    have hn : ¬ RiemannHypothesis := fun rh => h ((readout_iff_rh S k).mpr rh)
    have hp : 0 < 2*NativeZeroWindow.tail 0-firstLiMass := by
      have hl := finite_displacement ∅
      rw [Finset.sum_empty] at hl
      exact lt_of_le_of_ne hl (fun he => hn (li_normalization_iff.mp (by linarith)))
    obtain ⟨ε,he,hu⟩ := exists_between hp
    exact ⟨ε,he,((tendsto_order.mp score_gap_limit).1 ε hu).and
      ((tendsto_order.mp risk_gap_limit).1 ε hu)⟩
  · rintro ⟨ε,he,h⟩ hr
    obtain ⟨T,hT,hl⟩ := (h.and ((tendsto_order.mp ((prime_clock S k).mp hr).1).2 ε he)).exists
    exact hT.1.not_ge hl.le

#print axioms prime_clock
#print axioms persistent_gap
end NativePrimeClock
