/- GID: D5/S3/VertexAlgebra/Modules/TwistedCommutatorSecondDifference
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Modules/TwistedCommutatorSecondDifference
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.RingTheory.Binomial]
   utility: none
   digest: Fixed-total-index second differences of fractional twisted mode commutators. -/

import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.End
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Lean.Util.CollectAxioms

/-!
The source products and rationally indexed action are separate linear maps.
The twisted commutator formula is a hypothesis on this one action; no twisted
module or VOA is constructed here. Truncation comes from the source products,
not from vanishing of fractional binomial coefficients.

proof_shape: content for binomial_transform_second_difference (two Pascal
differences and a symbolic finite-sum shift), and for
fixed_total_commutator_second_difference (source-support projection and
the operator-valued transform at fixed total index).
admission_basis: escape-witness. The scalar stencil and support projection
are consumed on the live proof path. No frozen D5 dependency is used.
utility: none: these are identities for arbitrary vectors, rational indices
and symbolic cutoffs, with no bounded search or certified numeric instance.
The generalized binomial interface is pinned Mathlib's Ring.choose.
-/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.Modules.TwistedCommutatorSecondDifference

open scoped BigOperators

noncomputable section

private theorem choose_second_difference (z : ℂ) (j : ℕ) :
    Ring.choose (z + 1) (j + 2) + Ring.choose (z - 1) (j + 2) -
      2 * Ring.choose z (j + 2) = Ring.choose (z - 1) j := by
  have h₁ := Ring.choose_succ_succ z (j + 1)
  have h₂ := Ring.choose_succ_succ (z - 1) (j + 1)
  have h₃ := Ring.choose_succ_succ (z - 1) j
  simp only [sub_add_cancel] at h₂ h₃
  linear_combination h₁ - h₂ + h₃

/-- A centered difference deletes the first two channels of any finite
generalized-binomial transform, including the empty residual cutoff. -/
theorem binomial_transform_second_difference
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (q : ℕ → E) (N : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range (N + 2), Ring.choose (z + 1) j • q j) +
      (∑ j ∈ Finset.range (N + 2), Ring.choose (z - 1) j • q j) -
      (2 : ℂ) • (∑ j ∈ Finset.range (N + 2), Ring.choose z j • q j) =
      ∑ j ∈ Finset.range N, Ring.choose (z - 1) j • q (j + 2) := by
  classical
  rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp_rw [smul_smul, ← add_smul, ← sub_smul]
  rw [show N + 2 = 2 + N by omega, Finset.sum_range_add]
  have low : ∑ j ∈ Finset.range 2,
      (Ring.choose (z + 1) j + Ring.choose (z - 1) j -
        2 * Ring.choose z j) • q j = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Ring.choose_zero_right, Ring.choose_one_right]
    module
  rw [low, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_comm 2 j, choose_second_difference]

/-- The source-truncated twisted commutator formula, on one rational coset,
projects as an identity of actual endomorphisms. Only the shifts -1, 0, 1
are needed; the same action and the same total mode index occur in all three. -/
theorem fixed_total_commutator_second_difference
    {W M : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]
    (mu : ℤ → W →ₗ[ℂ] W →ₗ[ℂ] W)
    (nu : ℚ → W →ₗ[ℂ] Module.End ℂ M)
    (a b : W) (m n : ℚ) (N : ℕ)
    (tail : ∀ j : ℕ, N + 2 ≤ j → mu (j : ℤ) b a = 0)
    (comm : ∀ k : ℤ,
      nu (m + (k : ℚ)) b * nu (n - (k : ℚ)) a -
        nu (n - (k : ℚ)) a * nu (m + (k : ℚ)) b =
      ∑ᶠ j : ℕ, Ring.choose ((m : ℂ) + (k : ℂ)) j •
        nu (m + n - (j : ℚ)) (mu (j : ℤ) b a)) :
    ((nu (m + 1) b * nu (n - 1) a -
        nu (n - 1) a * nu (m + 1) b) +
      (nu (m - 1) b * nu (n + 1) a -
        nu (n + 1) a * nu (m - 1) b)) -
      (2 : ℂ) • (nu m b * nu n a - nu n a * nu m b) =
      ∑ j ∈ Finset.range N, Ring.choose ((m : ℂ) - 1) j •
        nu (m + n - (j : ℚ) - 2) (mu ((j : ℤ) + 2) b a) := by
  classical
  have finite_comm (k : ℤ) :
      nu (m + (k : ℚ)) b * nu (n - (k : ℚ)) a -
        nu (n - (k : ℚ)) a * nu (m + (k : ℚ)) b =
      ∑ j ∈ Finset.range (N + 2), Ring.choose ((m : ℂ) + (k : ℂ)) j •
        nu (m + n - (j : ℚ)) (mu (j : ℤ) b a) := by
    rw [comm k]
    apply finsum_eq_sum_of_support_subset
    intro j hj
    change j ∈ Finset.range (N + 2)
    by_contra h
    have ht : N + 2 ≤ j := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using h)
    have hz : Ring.choose ((m : ℂ) + (k : ℂ)) j •
        nu (m + n - (j : ℚ)) (mu (j : ℤ) b a) = 0 := by
      rw [tail j ht, map_zero, smul_zero]
    exact hj hz
  have hp := finite_comm 1
  have hm := finite_comm (-1)
  have h₀ := finite_comm 0
  simp only [Int.cast_one, Int.cast_neg, Int.cast_zero, add_zero, sub_zero,
    ← sub_eq_add_neg, sub_neg_eq_add] at hp hm h₀
  rw [hp, hm, h₀]
  rw [binomial_transform_second_difference]
  apply Finset.sum_congr rfl
  intro j _
  have index : m + n - ((j + 2 : ℕ) : ℚ) = m + n - (j : ℚ) - 2 := by
    push_cast
    ring
  rw [index]
  push_cast
  rfl

#print axioms binomial_transform_second_difference
#print axioms fixed_total_commutator_second_difference

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``binomial_transform_second_difference,
      ``fixed_total_commutator_second_difference] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end

end D5.S3.VertexAlgebra.Modules.TwistedCommutatorSecondDifference
