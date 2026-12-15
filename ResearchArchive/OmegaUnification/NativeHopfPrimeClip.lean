import NativeHopfScalar
namespace NativeHopfPrimeClip
open NativeWords NativeHopfScalar NativeHopfCanonical NativeHopfNormal Filter Real
open scoped Topology
noncomputable section

def radius (n : ℕ) := 44000 * (log n / n)

theorem inside (S : Finset ℕ) :
    ∀ᶠ n in atTop, |remainder S n - errorWindow n| ≤ radius n := by
  filter_upwards [gap_bound S blockBase (primeCenter S) block_valid,omit_cancel S] with n h e
  rw [← e]
  exact h

def clip (n : ℕ) (z : ℝ) :=
  max (errorWindow n - radius n) (min (errorWindow n + radius n) z)

def estimate (b : ℕ → Bool) (y : ℕ → ℝ) (n : ℕ) :=
  clip n (tail (tail (fun j => readScalar (b j) (y j))) n)

theorem clean (S : Finset ℕ) (g : ℕ → Fin 64) (k : ℕ → ℤ) (rh : RiemannHypothesis) :
    estimate (NativeHopfBit.bit ∘ g) (sensor S g k) =ᶠ[atTop] remainder S := by
  filter_upwards [inside S,recover_prime_one S g k rh] with n h e
  change clip n (tail (tail (oneArc S g k)) n) = _
  obtain ⟨l,u⟩ := abs_le.mp h
  rw [e,clip,min_eq_right (by linarith),max_eq_right (by linarith)]

theorem robust (S : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ (b : ℕ → Bool) (y : ℕ → ℝ),
      |estimate b y n - remainder S n| ≤ 88000 * (log n / n) := by
  filter_upwards [inside S] with n h
  intro b y
  have p := (abs_nonneg _).trans h
  have lo : errorWindow n - radius n ≤ estimate b y n := le_max_left _ _
  have hi : estimate b y n ≤ errorWindow n + radius n :=
    max_le (by linarith) (min_le_left _ _)
  obtain ⟨l,u⟩ := abs_le.mp h
  unfold radius at *
  rw [abs_le]
  constructor <;> linarith

theorem arbitrary (S : Finset ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (b : ℕ → Bool) (y : ℕ → ℝ),
      |estimate b y n - remainder S n| ≤ ε * windowRate n := by
  have t := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [robust S,t.eventually (eventually_ge_atTop (88000/ε))] with n h l
  intro b y
  change 88000/ε ≤ log n at l
  have p := (by positivity : (0:ℝ) < 88000/ε).trans_le l
  apply (h b y).trans
  rw [windowRate,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp l) p.le]

#print axioms clean
#print axioms robust
#print axioms arbitrary
end
end NativeHopfPrimeClip
