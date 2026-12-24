/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9SignedCutMass
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9SignedCutMass
   mirror-E: none(waiver:kernel-checked-signed-cut-mass)
   anchors: []
   utility: none
   digest: Coherent signed rows give an exact mass identity and force repeated incidences. -/

import Mathlib.Tactic

/-! Omega original. Absolute mass across signed eigenvector rows measures the
coface multiplicities needed at a rank cut. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.SignCancellation.Q9SignedCutMass

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The unoccupied rows cancel. At an occupied row, both contributions
have the switching sign and their absolute values sum to the eigenvalue. -/
theorem signed_cut_mass (active : Finset I) (lower upper phase : I → ℤ) (eigenvalue : ℤ)
    (hrow : ∀ i, lower i + upper i = if i ∈ active then eigenvalue * phase i else 0)
    (hphase : ∀ i ∈ active, phase i = 1 ∨ phase i = -1)
    (hcoherent : ∀ i ∈ active, 0 ≤ phase i * lower i)
    (hdegree : ∀ i ∈ active, |lower i| ≤ eigenvalue) :
    (∑ i, |upper i|) + 2 * (∑ i ∈ active, |lower i|) =
      (∑ i, |lower i|) + eigenvalue * (active.card : ℤ) := by
  have hpoint (i : I) :
      |upper i| + 2 * (if i ∈ active then |lower i| else 0) =
        |lower i| + (if i ∈ active then eigenvalue else 0) := by
    by_cases hi : i ∈ active
    · have he := hrow i
      simp only [hi, ↓reduceIte] at he ⊢
      have hc := hcoherent i hi
      have hd := hdegree i hi
      rcases hphase i hi with hp | hp
      · rw [hp, mul_one] at he
        rw [hp, one_mul] at hc
        rw [abs_of_nonneg hc] at hd ⊢
        rw [abs_of_nonneg (show 0 ≤ upper i by omega)]
        omega
      · rw [hp, mul_neg_one] at he
        rw [hp, neg_one_mul] at hc
        have hn : lower i ≤ 0 := by omega
        rw [abs_of_nonpos hn] at hd ⊢
        rw [abs_of_nonpos (show upper i ≤ 0 by omega)]
        omega
    · have he : lower i + upper i = 0 := by simpa [hi] using hrow i
      have hneg : upper i = -lower i := by omega
      simp [hi, hneg]
  have hsum :
      (∑ i, (|upper i| + 2 * (if i ∈ active then |lower i| else 0))) =
        ∑ i, (|lower i| + (if i ∈ active then eigenvalue else 0)) :=
    Finset.sum_congr rfl fun i _ => hpoint i
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem_eq,
    Finset.sum_const, nsmul_eq_mul, mul_comm (active.card : ℤ) eigenvalue] using hsum

/-- The gap between squared and absolute mass supplies a lower bound for
the repeated signed incidences in the lower contribution. -/
theorem collision_lower_bound (active : Finset I) (lower upper phase : I → ℤ)
    (eigenvalue capacity : ℤ)
    (hrow : ∀ i, lower i + upper i = if i ∈ active then eigenvalue * phase i else 0)
    (hphase : ∀ i ∈ active, phase i = 1 ∨ phase i = -1)
    (hcoherent : ∀ i ∈ active, 0 ≤ phase i * lower i)
    (hdegree : ∀ i ∈ active, |lower i| ≤ eigenvalue)
    (hcapacity : (∑ i, |upper i|) ≤ capacity) :
    (∑ i, lower i ^ 2) + eigenvalue * (active.card : ℤ) -
        2 * (∑ i ∈ active, |lower i|) - capacity ≤
      ∑ i, |lower i| * (|lower i| - 1) := by
  have hmass := signed_cut_mass active lower upper phase eigenvalue hrow hphase hcoherent hdegree
  have hgap (i : I) : |lower i| * (|lower i| - 1) = lower i ^ 2 - |lower i| := by
    rw [mul_sub, mul_one, ← pow_two, sq_abs]
  rw [Finset.sum_congr rfl (fun i _ => hgap i), Finset.sum_sub_distrib]
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.SignCancellation.Q9SignedCutMass
