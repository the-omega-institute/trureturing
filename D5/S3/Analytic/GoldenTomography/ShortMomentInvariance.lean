/- GID: D5/S3/Analytic/GoldenTomography/ShortMomentInvariance
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/ShortMomentInvariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A nonempty finite moment window shorter than its distinct node count has a kernel
           vector that escapes under diagonal node multiplication. -/


import D5.S3.Analytic.GoldenTomography.FiniteVandermondeTomography
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S3.Analytic.GoldenTomography.ShortMomentInvariance

open D5.S3.Analytic.GoldenTomography.FiniteVandermondeTomography

universe u

variable {K : Type u} [Field K]

/-- The linear map of the first finite scalar moments. -/
def window {n m : ℕ} (nodes : Fin n → K) :
    (Fin n → K) →ₗ[K] (Fin m → K) where
  toFun weights := fun k => ∑ i, weights i * nodes i ^ (k : ℕ)
  map_add' left right := by
    ext k
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a weights := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc]

/-- One diagonal multiplication by the phase nodes. -/
def rotate {n : ℕ} (nodes weights : Fin n → K) : Fin n → K :=
  fun i => weights i * nodes i

private theorem nonzero_kernel {n m : ℕ} (nodes : Fin n → K) (hmn : m < n) :
    ∃ weights : Fin n → K, weights ≠ 0 ∧ window (m := m) nodes weights = 0 := by
  by_contra! noKernel
  have injective : Function.Injective (window (m := m) nodes) := by
    intro a b hab
    have h : window (m := m) nodes (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    apply sub_eq_zero.mp
    by_contra hn
    exact noKernel (a - b) hn h
  have hdim := LinearMap.finrank_le_finrank_of_injective injective
  simpa using (not_le_of_gt hmn (by simpa using hdim))

/-- A finite field-valued moment window with its prescribed phase nodes. -/
structure MomentProblem where
  K : Type u
  field : Field K
  n : ℕ
  m : ℕ
  nodes : Fin n → K

/-- Evaluate the truncated moment map for the given problem. -/
def readout (p : MomentProblem.{u}) (weights : Fin p.n → p.K) : Fin p.m → p.K :=
  letI := p.field
  window p.nodes weights

/-- Every nonempty short moment window has a kernel vector that leaves it under one shift. -/
theorem short_moment_escape :
    let observe : (p : MomentProblem.{u}) → (Fin p.n → p.K) → (Fin p.m → p.K) := readout
    ∀ p : MomentProblem.{u}, Function.Injective p.nodes → 0 < p.m → p.m < p.n →
      letI := p.field
      ∃ v : Fin p.n → p.K, observe p v = 0 ∧ observe p (rotate p.nodes v) ≠ 0 := by
  intro observe p hd hm hmn
  let _ : Field p.K := p.field
  let nodes := p.nodes
  let n := p.n
  let m := p.m
  change ∃ v : Fin n → p.K,
    window (m := m) nodes v = 0 ∧ window (m := m) nodes (rotate nodes v) ≠ 0
  let readout := window (m := m) nodes
  change ∃ v : Fin n → p.K, readout v = 0 ∧ readout (rotate nodes v) ≠ 0
  by_contra! invariant
  obtain ⟨weights, hweights, hzero⟩ := nonzero_kernel nodes hmn
  let orbit (j : ℕ) : Fin n → p.K := fun i => weights i * nodes i ^ j
  have horbit (j : ℕ) : readout (orbit j) = 0 := by
    induction j with
    | zero => simpa [orbit] using hzero
    | succ j ih =>
      have hrot : rotate nodes (orbit j) = orbit (j + 1) := by
        ext i
        simp [rotate, orbit, pow_succ, mul_assoc]
      rw [← hrot]
      exact invariant _ ih
  have hall : finiteMomentReadout nodes weights = finiteMomentReadout nodes 0 := by
    ext k
    rw [finite_moment_readout_apply, finite_moment_readout_apply]
    have h := congrFun (horbit k.val) (⟨0, hm⟩ : Fin m)
    change (∑ i : Fin n, orbit k.val i * nodes i ^ (0 : ℕ)) = 0 at h
    simpa [orbit] using h
  exact hweights (finite_moment_readout_injective hd hall)

end D5.S3.Analytic.GoldenTomography.ShortMomentInvariance
