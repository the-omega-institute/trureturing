/- GID: D5/S3/Analytic/GoldenTomography/EqualResidueClockCollision
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/EqualResidueClockCollision
   mirror-E: none(waiver:algebraically-proved)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Lagrange]
   utility: none
   digest: Any finite schedule admits a signed rational clock collision with zero total residue and a prescribed product numerator. -/

import OmegaBuild.Commands
import Mathlib.LinearAlgebra.Lagrange

compile_only_with_mathlib

/-!
# A clock collision with zero total signed residue

Barycentric interpolation realizes a prescribed clock polynomial as a pole
response. Leaving two degrees of separation makes the signed residues sum to zero.
-/

open Finset Polynomial

namespace D5.S3.Analytic.GoldenTomography.EqualResidueClockCollision

/-- The clock polynomial divided by the pole polynomial has nonzero residues of
total sum zero when the pole set has at least two more members than the clock set. -/
theorem equal_residue_clock_collision {K ι κ : Type*} [Field K] [DecidableEq ι]
    (poles : Finset ι) (clocks : Finset κ) (t : ι → K) (x : κ → K) {scale : K}
    (hscale : scale ≠ 0) (ht : Set.InjOn t poles)
    (hdisjoint : ∀ i ∈ poles, ∀ j ∈ clocks, t i ≠ x j)
    (hcard : clocks.card + 1 < poles.card) :
    ∃ a : ι → K,
      (∀ i ∈ poles, a i ≠ 0) ∧ (∑ i ∈ poles, a i) = 0 ∧
      ∀ z, (∀ i ∈ poles, z ≠ t i) →
        (∑ i ∈ poles, a i / (z - t i)) =
          (scale * ∏ j ∈ clocks, (z - x j)) / ∏ i ∈ poles, (z - t i) := by
  let P : K[X] := C scale * Lagrange.nodal clocks x
  let a (i : ι) := P.eval (t i) / ∏ j ∈ poles.erase i, (t i - t j)
  have hpc : P.degree = (clocks.card : WithBot ℕ) := by
    rw [P, degree_C_mul hscale, Lagrange.degree_nodal]
  have hp : P.degree < (poles.card : WithBot ℕ) := by
    rw [hpc]
    exact WithBot.coe_lt_coe.mpr (lt_trans (Nat.lt_succ_self _) hcard)
  have hp' : P.degree < ((poles.card - 1 : ℕ) : WithBot ℕ) := by
    rw [hpc]
    exact WithBot.coe_lt_coe.mpr (by omega)
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i hi
    have hprod : (∏ j ∈ poles.erase i, (t i - t j)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      exact fun heq => hne (ht hj hi heq.symm)
    exact div_ne_zero (by
      rw [P, eval_mul, eval_C]
      exact mul_ne_zero hscale (Lagrange.eval_nodal_not_at_node (hdisjoint i hi))) hprod
  · change (∑ i ∈ poles, P.eval (t i) / ∏ j ∈ poles.erase i, (t i - t j)) = 0
    rw [← Lagrange.coeff_eq_sum ht hp]
    exact coeff_eq_zero_of_degree_lt hp'
  · intro z hz
    have hzprod : (∏ i ∈ poles, (z - t i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hz i hi)
    apply (eq_div_iff hzprod).mpr
    rw [mul_comm, ← Lagrange.eval_nodal]
    rw [show scale * ∏ j ∈ clocks, (z - x j) = P.eval z by
      simp [P, Lagrange.eval_nodal]]
    rw [Lagrange.eq_interpolate ht hp, Lagrange.eval_interpolate_not_at_node _ hz]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [a, Lagrange.nodalWeight, ← Finset.prod_inv_distrib, div_eq_mul_inv]
    ac_rfl

end D5.S3.Analytic.GoldenTomography.EqualResidueClockCollision
