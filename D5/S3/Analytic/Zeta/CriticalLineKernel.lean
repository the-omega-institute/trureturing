/- GID: D5/S3/Analytic/Zeta/CriticalLineKernel
   generality: G
   mirror-B: D5/B/S3/Analytic/Zeta/CriticalLineKernel
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: RH gives a weighted Gram factorization for every finite centered zero kernel. -/

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.Zeta.CriticalLineKernel

open scoped BigOperators ComplexConjugate

/-- The zero and exclusions that occur in Mathlib's classical Riemann hypothesis. -/
def NontrivialZero (z : ℂ) : Prop :=
  riemannZeta z = 0 ∧ (¬ ∃ n : ℕ, z = -2 * (n + 1)) ∧ z ≠ 1

/-- Evolution by the zeta zero centered on the critical line. -/
noncomputable def phase (t : ℝ) (z : ℂ) : ℂ := Complex.exp ((t : ℂ) * (z - 1 / 2))

/-- A finite weighted packet of centered zeta phases, evaluated at a time difference. -/
noncomputable def kernel {J : Type*} [Fintype J] (w : J → ℝ) (z : J → ℂ) (t : ℝ) : ℂ :=
  ∑ j, (w j : ℂ) * phase t (z j)

private theorem phase_sub (rh : RiemannHypothesis) {z : ℂ} (hz : NontrivialZero z) (s t : ℝ) :
    phase (s-t) z = conj (phase t z) * phase s z := by
  have hreal := rh z hz.1 hz.2.1 hz.2.2
  have hconj : conj (z - 1/2) = -(z - 1/2) := by
    apply Complex.ext <;> simp [hreal]
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, hconj,
    Complex.ofReal_sub]
  congr 1
  ring

private theorem gram_sum {I : Type*} [Fintype I] (f : I → ℂ) :
    ∑ i, ∑ k, conj (f i) * f k = (Complex.normSq (∑ i, f i) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- Under RH the quadratic form of the lag kernel is exactly a weighted sum of squared norms.
The identity allows signed real weights and repeated sampled times or zeros. -/
theorem quadratic_eq (rh : RiemannHypothesis) {I J : Type*} [Fintype I] [Fintype J]
    (w : J → ℝ) (z : J → ℂ) (hz : ∀ j, NontrivialZero (z j)) (t : I → ℝ) (c : I → ℂ) :
    ∑ i, ∑ k, conj (c i) * c k * kernel w z (t k - t i) =
      ∑ j, (w j : ℂ) * (Complex.normSq (∑ i, c i * phase (t i) (z j)) : ℂ) := by
  classical
  let f (j : J) (i : I) := c i * phase (t i) (z j)
  let term (i k : I) (j : J) := (w j : ℂ) * (conj (f j i) * f j k)
  have entry (i k : I) : conj (c i) * c k * kernel w z (t k-t i) = ∑ j, term i k j := by
    unfold kernel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [phase_sub rh (hz j)]
    simp only [term, f, map_mul]
    ring
  calc
    _ = ∑ i, ∑ k, ∑ j, term i k j := by simp_rw [entry]
    _ = ∑ i, ∑ j, ∑ k, term i k j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, term i k j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change (∑ i, ∑ k, term i k j) = (w j : ℂ) * (Complex.normSq (∑ i, f j i) : ℂ)
      rw [← gram_sum]
      simp only [term, ← Finset.mul_sum]

/-- Every finite matrix sampled from this kernel has nonnegative quadratic form on complex
coefficients when the weights are nonnegative. -/
theorem quadratic_nonneg (rh : RiemannHypothesis) {I J : Type*} [Fintype I] [Fintype J]
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (z : J → ℂ) (hz : ∀ j, NontrivialZero (z j))
    (t : I → ℝ) (c : I → ℂ) :
    0 ≤ (∑ i, ∑ k, conj (c i) * c k * kernel w z (t k - t i)).re := by
  rw [quadratic_eq rh w z hz t c, Complex.re_sum]
  apply Finset.sum_nonneg
  intro j _
  simpa using mul_nonneg (hw j) (Complex.normSq_nonneg (∑ i, c i * phase (t i) (z j)))

end D5.S3.Analytic.Zeta.CriticalLineKernel
