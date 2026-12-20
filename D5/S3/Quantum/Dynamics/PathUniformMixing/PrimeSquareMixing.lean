/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/PrimeSquareMixing
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/PrimeSquareMixing
   mirror-E: none(waiver:symbolic-path-mixing)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Algebra.MatrixExponential]
   utility: none
   digest: Finite positive uniform average mixing laws for odd prime-square path moduli. -/

import D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw
import D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedOrbitMixing

/-! The odd prime-square case of Viren's uniform average mixing conjecture. -/

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.PrimeSquareMixing

open PrimePowerRelations PositiveOrbitTransfer

/-- Transport the complex moments on the folded torus to the moments used by the
native path projector. -/
private theorem mixing_of_stretched_phase_moments {p e : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    let q := p ^ (e + 1)
    let h := p ^ e
    let N := q - 1
    ∀ {k₀ : ℕ} (w₀ : Fin k₀ → ℝ) (z₀ : Fin k₀ → PathIndex q → ℂ) (stretch : ℝ),
      1 < stretch → (∀ a, 0 ≤ w₀ a) → (∑ a, w₀ a) = 1 → (∀ a i, ‖z₀ a i‖ = 1) →
      (∀ a r, 1 ≤ r → r ≤ h / 2 →
        (∏ i ∈ Finset.univ.filter (fun i : PathIndex q => foldedResidue h i.val = r),
          z₀ a i) = 1) →
      (∀ i j, i ≠ j →
        (∑ a, (w₀ a : ℂ) * (z₀ a i * conj (z₀ a j))) = (-stretch / (N : ℝ) : ℝ)) →
      (∀ i j, (∑ a, (w₀ a : ℂ) * (z₀ a i * z₀ a j)) = 0) →
      ∃ (k : ℕ) (t w : Fin k → ℝ), 1 ≤ k ∧ k ≤ (N / 2) ^ 2 + 1 ∧
        Function.Injective t ∧ (∀ j, 0 < t j) ∧ (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
        ∀ u v : Fin N, (∑ j, w j * mixingMatrix N (t j) u v) = 1 / (N : ℝ) := by
  classical
  intro q h N k₀ w₀ z₀ stretch hstretch hw₀ hmass₀ hunit hblock hconj hsum
  let z (j : Fin k₀) (i : PathIndex q) : Circle :=
    ⟨z₀ j i, mem_sphere_zero_iff_norm.mpr (hunit j i)⟩
  have hz (j : Fin k₀) : z j ∈ foldedPhaseTorus q (p ^ e) := by
    intro r hr
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_Icc.mp hr
    apply Circle.coe_injective
    change Circle.coeHom (∏ i ∈ Finset.univ.filter
      (fun i : PathIndex q => foldedResidue (p ^ e) i.val = r), z j i) = 1
    rw [map_prod]
    exact hblock j r hr₁ hr₂
  have hz' (j : Fin k₀) : z j ∈ closure (phaseOrbit q '' Set.Ioi 0) := by
    rw [closure_positive_phaseOrbit (e := e) hp hpodd]
    exact hz j
  exact StretchedOrbitMixing.mixing_of_stretched_phase_moments
    hpodd.pow w₀ z stretch hstretch hw₀ hmass₀ hz' hconj hsum

/-- The path on one fewer vertex than the square of an odd prime has a bounded
finite law of distinct positive times with strictly positive weights and
entrywise uniform average mixing. -/
theorem prime_square {p : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    let N := p ^ 2 - 1
    ∃ (k : ℕ) (t w : Fin k → ℝ), 1 ≤ k ∧ k ≤ (N / 2) ^ 2 + 1 ∧
      Function.Injective t ∧ (∀ j, 0 < t j) ∧ (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
      ∀ u v : Fin N, (∑ j, w j * mixingMatrix N (t j) u v) = 1 / (N : ℝ) := by
  have hq : p ^ 2 = p * p := pow_two p
  have hdenom : ((p ^ 2 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one]
  have hphase := StretchedPhaseLaw.finite_square_stretched_phase_law hp.one_lt hpodd
  dsimp only at hphase
  rw [← hq] at hphase
  obtain ⟨hstretch, k₀, w₀, z₀, hw₀, hmass₀, hunit, hblock, hconj, hsum⟩ := hphase
  apply mixing_of_stretched_phase_moments (e := 1) hp hpodd w₀ z₀ (1 + 1 / (2 * p))
    hstretch hw₀ hmass₀ hunit _ _ hsum
  · simpa only [pow_one] using hblock
  · rw [hdenom]
    exact hconj

end D5.S3.Quantum.Dynamics.PathUniformMixing.PrimeSquareMixing
