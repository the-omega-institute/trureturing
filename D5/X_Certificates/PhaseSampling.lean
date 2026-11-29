/- GID: D5/X_Certificates/PhaseSampling
   generality: G
   mirror-B: D5/B/X_Certificates/PhaseSampling
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: Active phase count characterizes strict positivity at equally spaced sampling times. -/

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace D5.X_Certificates.PhaseSampling

open Polynomial
open scoped BigOperators

/-- Distinct sampled nodes which carry a positive weight. -/
noncomputable def activeNodes {J : Type*} [Fintype J] (w : J → ℝ) (q : J → ℂ) : Finset ℂ := by
  classical
  exact (Finset.univ.filter fun j => 0 < w j).image q

/-- Energy of a polynomial evaluated by weighted phase sampling. -/
noncomputable def energy {J : Type*} [Fintype J] (w : J → ℝ) (q : J → ℂ)
    (p : ℂ[X]) : ℝ := ∑ j, w j * Complex.normSq (p.eval (q j))

/-- A zero-energy polynomial vanishes precisely on every node carrying positive weight. -/
theorem energy_eq_zero_iff {J : Type*} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (q : J → ℂ) (p : ℂ[X]) : energy w q p = 0 ↔ ∀ z ∈ activeNodes w q, p.eval z = 0 := by
  classical
  rw [energy, Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hw j) (Complex.normSq_nonneg _))]
  constructor
  · intro h z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    have hpos := (Finset.mem_filter.mp hj).2
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp (h j (Finset.mem_univ j))).resolve_left
      (ne_of_gt hpos))
  · intro h j _
    by_cases hj : 0 < w j
    · have hmem : q j ∈ activeNodes w q :=
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
      simp [h (q j) hmem]
    · simp [le_antisymm (le_of_not_gt hj) (hw j)]

/-- Every nonzero polynomial of degree below the sample dimension has positive energy exactly
when the number of distinct positive-weight nodes reaches that dimension. -/
theorem strict_iff_card {J : Type*} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (q : J → ℂ) (n : ℕ) :
    (∀ p : ℂ[X], p ≠ 0 → p.natDegree < n → 0 < energy w q p) ↔ n ≤ (activeNodes w q).card := by
  classical
  let s := activeNodes w q
  constructor
  · intro h
    by_contra! hsmall
    let a : ℂ[X] := ∏ z ∈ s, (X - C z)
    have ha : a ≠ 0 := (monic_prod_X_sub_C id s).ne_zero
    have hdeg : a.natDegree = s.card := natDegree_finsetProd_X_sub_C_eq_card s id
    have hnull : energy w q a = 0 := by
      apply (energy_eq_zero_iff w hw q a).2
      intro z hz
      change eval z (∏ u ∈ s, (X - C u)) = 0
      rw [eval_prod]
      exact Finset.prod_eq_zero hz (by simp)
    exact (ne_of_gt (h a ha (hdeg.trans_lt hsmall))) hnull
  · intro hcard p hp hdeg
    have hnonneg : 0 ≤ energy w q p :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (Complex.normSq_nonneg _)
    apply lt_of_le_of_ne hnonneg
    intro h
    exact hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s
      ((energy_eq_zero_iff w hw q p).1 h.symm) (lt_of_lt_of_le hdeg hcard))

/-- Polynomial evaluation at the one-step node sums the centered exponential samples on the
integer time grid against the polynomial coefficients. -/
theorem grid_response (p : ℂ[X]) (z : ℂ) (step : ℝ) :
    p.eval (Complex.exp ((step : ℂ) * (z - 1 / 2))) =
      ∑ k ∈ p.support, p.coeff k * Complex.exp (((k : ℂ) * step) * (z - 1 / 2)) := by
  rw [eval_eq_sum, sum_def]
  simp only [mul_assoc, Complex.exp_nat_mul]

/-- Under classical RH, a nontrivial zeta zero gives a unit-modulus one-step sampling node. -/
theorem zeta_node_norm (rh : RiemannHypothesis) {z : ℂ} (hz : riemannZeta z = 0)
    (htriv : ¬ ∃ k : ℕ, z = -2 * (k + 1)) (hone : z ≠ 1) (step : ℝ) :
    ‖Complex.exp ((step : ℂ) * (z - 1 / 2))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re, rh z hz htriv hone]

/-- Under classical RH, the sampled zeta nodes are unit phases, and the finite response is
strictly positive in dimension n exactly at the active-node threshold. -/
theorem zeta_sampling_certificate (rh : RiemannHypothesis) {J : Type*} [Fintype J]
    (z : J → ℂ) (hzero : ∀ j, riemannZeta (z j) = 0)
    (htriv : ∀ j, ¬ ∃ k : ℕ, z j = -2 * (k + 1)) (hone : ∀ j, z j ≠ 1)
    (step : ℝ) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (n : ℕ) :
    let q := fun j => Complex.exp ((step : ℂ) * (z j - 1 / 2))
    (∀ j, ‖q j‖ = 1) ∧
      ((∀ p : ℂ[X], p ≠ 0 → p.natDegree < n → 0 < energy w q p) ↔
        n ≤ (activeNodes w q).card) :=
  ⟨fun j => zeta_node_norm rh (hzero j) (htriv j) (hone j) step, strict_iff_card w hw _ n⟩

end D5.X_Certificates.PhaseSampling
