/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerWalkCriterion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerWalkCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Cayley]
   utility: none
   digest: Ordered tuples detect prime-power divisibility of integral Cayley spectra. -/

import D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerSpectrum
import D5.S3.LinearAlgebra.Matrix.PrimePowerDivisibility

/-! A walk-count criterion for prime-power divisibility in finite integral Cayley graphs. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerWalkCriterion

open PrimePowerSpectrum
open D5.S3.LinearAlgebra.Matrix.PrimePowerDivisibility

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable (S : Set G) [DecidablePred (· ∈ S)]
variable (h1 : (1 : G) ∉ S) (hi : ∀ s ∈ S, s⁻¹ ∈ S)

include h1 hi in
private theorem adj_pow_eq_tuple_count (m : ℕ) (x y : G) :
    (adj S ℤ ^ m) x y = (tupleCount S m (x⁻¹ * y) : ℤ) := by
  rw [pow_eq_count S ℤ, ← tuple_eq_endpoint S h1 hi]

include h1 hi in
/-- In a finite integral Cayley graph, a uniform prime-power divisor of the
adjacency eigenvalues is detected by divisibility of the ordered tuple counts. -/
theorem complex_cayley_prime_power_iff (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (hspec : IntegralSpectrum (adj S ℂ)) :
    let n := Fintype.card G
    let m := r * (n - 1) + 1
    let k := r * (m - n + 1)
    SpectrumDivisible (adj S ℂ) p r ↔ ∀ g : G, p ^ k ∣ tupleCount S m g := by
  let n := Fintype.card G
  let m := r * (n - 1) + 1
  let k := r * (m - n + 1)
  change SpectrumDivisible (adj S ℂ) p r ↔ ∀ g : G, p ^ k ∣ tupleCount S m g
  have hadj : complexMatrix (adj S ℤ) = adj S ℂ := adj_cast S
  have hspec' : IntegralSpectrum (complexMatrix (adj S ℤ)) := by
    rwa [hadj]
  have h := matrix_prime_power_iff (adj S ℤ) p r hr hspec'
  change SpectrumDivisible (complexMatrix (adj S ℤ)) p r ↔
    ∀ x y, (p : ℤ) ^ k ∣ (adj S ℤ ^ m) x y at h
  rw [hadj] at h
  rw [h]
  simp_rw [adj_pow_eq_tuple_count S h1 hi, ← Nat.cast_pow, Int.natCast_dvd_natCast]
  constructor
  · intro hw g
    simpa only [inv_one, one_mul] using hw 1 g
  · intro hw x y
    exact hw (x⁻¹ * y)

end D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerWalkCriterion
