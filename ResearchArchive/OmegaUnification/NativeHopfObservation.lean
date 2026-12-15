import NativeHopfChord
import NativeHopfWrapped
namespace NativeHopfObservation
open NativeWords NativeHopfNormal NativeHopfCanonical NativeHopfNoiseGain NativeHopfOriented
open NativeHopfFullArc NativeHopfChord Quaternion Finset Filter
noncomputable section

def estimate (y : ℕ → ℝ) (J : ℕ) :=
  ∑ j ∈ range J, ((j:ℝ)+1)*y j

theorem lift_error (S : Finset ℕ) (n J : ℕ) (y : ℕ → ℝ) (t : ℝ) :
    circular (estimate y J - t) =
    circular (measured S n J (fun j => reduceArc (y j - signedArc S (2^j*n))) - t) := by
  let k (j : ℕ) : ℤ := ((j:ℤ)+1)*branch (y j - signedArc S (2^j*n))
  have h (m : ℕ) : estimate y m =
      measured S n m (fun j => reduceArc (y j - signedArc S (2^j*n))) +
      256*((∑ j ∈ range m, k j : ℤ):ℝ) := by
    induction m with
    | zero => simp [estimate,measured]
    | succ m ih =>
      unfold estimate measured at *
      rw [sum_range_succ,sum_range_succ,sum_range_succ,ih]
      unfold k reduceArc
      push_cast
      ring
  rw [h,add_sub_right_comm,circular_shift]

theorem reconstruction (S : Finset ℕ) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ (J : ℕ) (ε : ℝ), 0 ≤ ε →
      ∀ (g : ℕ → Fin 64) (z : ℕ → Quaternion ℝ) (y : ℕ → ℝ),
      (∀ j < J, normSq (output (g j) (signedArc S (2^j*n)) - z j) ≤ ε^2) →
      (∀ j < J, normSq (output (g j) (y j) - z j) ≤ ε^2) →
      circular (estimate y J - remainder S n) ≤ min 128
        ((1+7*(J:ℝ)/4)*(C*windowRate n*(3/4:ℝ)^J) + gain J*(128*ε)) := by
  obtain ⟨C,hC,h⟩ := noisy_bound S rh
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  intro J ε he g z y hz hy
  rw [lift_error S n]
  apply (NativeHopfWrapped.cap _).trans
  apply min_le_min le_rfl
  rw [abs_sub_comm]
  apply hn J (128*ε) (by positivity)
  intro j hj
  let a := signedArc S (2^j*n)
  have p := feasible (g j) (y j) a ε (z j) he (hy j hj) (hz j hj)
  rw [recover_all,recover_all,reduceArc,reduceArc,
    show y j - 256*(branch (y j):ℝ) - (a - 256*(branch a:ℝ)) =
      y j-a + 256*((branch a - branch (y j) : ℤ):ℝ) by push_cast; ring,
    circular_shift,nearest] at p
  exact p

#print axioms lift_error
#print axioms reconstruction
end
end NativeHopfObservation
