import NativePrimeTrace

namespace NativeWords
open NativeFive Filter
noncomputable section

def fourEnergy (q : Quaternion ℝ) :=
  distanceT 7 q ^ 2 + distanceT 14 q ^ 2 + distanceT 21 q ^ 2 + distanceT 28 q ^ 2

theorem energy_identity (q : Quaternion ℝ) :
    fourEnergy q = 64*q.re^2*(Quaternion.normSq q - q.re^2) := by
  have h7 : reading 7 q.re q.imI q.imJ q.imK =
      q.re * (q.imI + q.imJ + q.imK) := by
    rw [reading,show coeff 7 0 = 4 by decide +kernel,
      show coeff 7 1 = 4 by decide +kernel,
      show coeff 7 2 = 4 by decide +kernel,
      show coeff 7 3 = 0 by decide +kernel,
      show coeff 7 4 = 0 by decide +kernel,
      show coeff 7 5 = 0 by decide +kernel,
      show coeff 7 6 = 0 by decide +kernel,
      show coeff 7 7 = 0 by decide +kernel,
      show coeff 7 8 = 0 by decide +kernel]
    push_cast
    ring
  have h14 : reading 14 q.re q.imI q.imJ q.imK =
      q.re * (q.imI + q.imJ - q.imK) := by
    rw [reading,show coeff 14 0 = 4 by decide +kernel,
      show coeff 14 1 = 4 by decide +kernel,
      show coeff 14 2 = -4 by decide +kernel,
      show coeff 14 3 = 0 by decide +kernel,
      show coeff 14 4 = 0 by decide +kernel,
      show coeff 14 5 = 0 by decide +kernel,
      show coeff 14 6 = 0 by decide +kernel,
      show coeff 14 7 = 0 by decide +kernel,
      show coeff 14 8 = 0 by decide +kernel]
    push_cast
    ring
  have h21 : reading 21 q.re q.imI q.imJ q.imK =
      q.re * (q.imI - q.imJ + q.imK) := by
    rw [reading,show coeff 21 0 = 4 by decide +kernel,
      show coeff 21 1 = -4 by decide +kernel,
      show coeff 21 2 = 4 by decide +kernel,
      show coeff 21 3 = 0 by decide +kernel,
      show coeff 21 4 = 0 by decide +kernel,
      show coeff 21 5 = 0 by decide +kernel,
      show coeff 21 6 = 0 by decide +kernel,
      show coeff 21 7 = 0 by decide +kernel,
      show coeff 21 8 = 0 by decide +kernel]
    push_cast
    ring
  have h28 : reading 28 q.re q.imI q.imJ q.imK =
      q.re * (q.imI - q.imJ - q.imK) := by
    rw [reading,show coeff 28 0 = 4 by decide +kernel,
      show coeff 28 1 = -4 by decide +kernel,
      show coeff 28 2 = -4 by decide +kernel,
      show coeff 28 3 = 0 by decide +kernel,
      show coeff 28 4 = 0 by decide +kernel,
      show coeff 28 5 = 0 by decide +kernel,
      show coeff 28 6 = 0 by decide +kernel,
      show coeff 28 7 = 0 by decide +kernel,
      show coeff 28 8 = 0 by decide +kernel]
    push_cast
    ring
  simp only [fourEnergy,distance_eq,h7,h14,h21,h28,mul_pow,sq_abs,Quaternion.normSq_def']
  ring

theorem energy_slice (q : Quaternion ℝ) (r : ℝ)
    (hu : Quaternion.normSq q = 1) (hr : q.re^2 = (primeArc r).re^2) :
    fourEnergy q = 4 * distanceT 4 (primeArc r)^2 := by
  rw [energy_identity,hu,hr,arc_reading,show coeff 4 0 = -4 by decide +kernel,
    show coeff 4 3 = 0 by decide +kernel,sq_abs]
  have h := primeArc_unit r
  rw [Quaternion.normSq_def'] at h
  have hs : 1 - (primeArc r).re^2 = (primeArc r).imI^2 := by
    simp only [primeArc] at h ⊢
    linarith
  rw [hs]
  push_cast
  ring

theorem energy_iff_rh (S : Finset ℕ) (k : ℕ → ℤ) (q : ℕ → Quaternion ℝ)
    (h : ∀ᶠ n in atTop, Quaternion.normSq (q n) = 1 ∧
      (q n).re^2 = (primeArc (residual S k n)).re^2) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      fourEnergy (q n) ≤ C * windowRate n ^ 2) ↔ RiemannHypothesis := by
  rw [← single_trace_iff_rh S k]
  have he : ∀ᶠ n in atTop, fourEnergy (q n) = 4 * traceSignal S k n 4 ^ 2 :=
    h.mono fun n hn => energy_slice _ _ hn.1 hn.2
  constructor
  · rintro ⟨C,hC,hb⟩
    refine ⟨Real.sqrt C / 2,by positivity,?_⟩
    filter_upwards [hb,he] with n bn en
    have hw : 0 ≤ windowRate n := by unfold windowRate; positivity
    have hp : 0 ≤ Real.sqrt C / 2 * windowRate n := by positivity
    have hs : (Real.sqrt C / 2 * windowRate n)^2 = C * windowRate n ^ 2 / 4 := by
      rw [mul_pow,div_pow,Real.sq_sqrt hC]
      ring
    nlinarith
  · rintro ⟨C,hC,hb⟩
    refine ⟨4*C^2,by positivity,?_⟩
    filter_upwards [hb,he] with n bn en
    have hp : 0 ≤ traceSignal S k n 4 := abs_nonneg _
    have hs := pow_le_pow_left₀ hp bn 2
    rw [mul_pow] at hs
    linarith

#print axioms energy_iff_rh
#print axioms energy_identity
#print axioms energy_slice
end
end NativeWords
