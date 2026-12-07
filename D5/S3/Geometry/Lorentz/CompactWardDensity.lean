/- GID: D5/S3/Geometry/Lorentz/CompactWardDensity
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/CompactWardDensity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A compact signed density has a symmetric conserved completion exactly when its spatial mass and first moments vanish. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

open scoped BigOperators
open MvPolynomial

namespace D5.S3.Geometry.Lorentz.CompactWardDensity

noncomputable section

variable {ι R : Type*} [Fintype ι] [CommRing R]

private def edge (i : ι) : MvPolynomial ι R := X i - 1

private def mass (P : MvPolynomial ι R) : R := eval (fun _ => 1) P

private def moment (i : ι) (P : MvPolynomial ι R) : R :=
  eval (fun _ => 1) (pderiv i P)

private def linearPart (P : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ i, C (moment i P) * edge i

private def quadraticIdeal : Ideal (MvPolynomial ι R) :=
  Ideal.span (Set.range (fun ij : ι × ι => edge ij.1 * edge ij.2))

omit [Fintype ι] in
private theorem edge_mul_mem (i j : ι) : edge i * edge j ∈ (quadraticIdeal : Ideal (MvPolynomial ι R)) :=
  Ideal.subset_span ⟨(i,j), rfl⟩

omit [Fintype ι] in
private theorem mass_mul_X (P : MvPolynomial ι R) (k : ι) :
    mass (P * X k) = mass P := by simp [mass]

omit [Fintype ι] in
private theorem moment_mul_X [DecidableEq ι] (P : MvPolynomial ι R) (k i : ι) :
    moment i (P * X k) = moment i P + if i = k then mass P else 0 := by
  by_cases h : i = k
  · subst k
    simp [moment, mass, add_comm]
  · have h' : k ≠ i := Ne.symm h
    simp [moment, pderiv_X_of_ne h', h]

private theorem linear_mul_X (P : MvPolynomial ι R) (k : ι) :
    linearPart (P * X k) = linearPart P + C (mass P) * edge k := by
  classical
  simp only [linearPart, moment_mul_X, map_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [hik]
  · simp

private theorem remainder_mem (P : MvPolynomial ι R) :
    P - (C (mass P) + linearPart P) ∈ quadraticIdeal := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [mass, linearPart, moment]
  | add P Q hP hQ =>
    have hL : linearPart (P + Q) = linearPart P + linearPart Q := by
      simp [linearPart, moment, add_mul, Finset.sum_add_distrib]
    have hM : mass (P + Q) = mass P + mass Q := by simp [mass]
    rw [hL, hM, map_add]
    convert Ideal.add_mem quadraticIdeal hP hQ using 1
    ring
  | mul_X P k hP =>
    have hQ : edge k * linearPart P ∈ quadraticIdeal := by
      rw [linearPart, Finset.mul_sum]
      apply Submodule.sum_mem
      intro j _
      convert Ideal.mul_mem_left quadraticIdeal (C (moment j P)) (edge_mul_mem k j) using 1
      ring
    rw [mass_mul_X, linear_mul_X]
    convert Ideal.add_mem quadraticIdeal (Ideal.mul_mem_left quadraticIdeal (X k) hP) hQ using 1
    simp only [edge]
    ring

/-- A finitely supported polynomial density has a compact double-current potential iff
its zeroth and first moments vanish at the all-ones Fourier point. -/
private theorem density_iff (P : MvPolynomial ι R) :
    (eval (fun _ => 1) P = 0 ∧ ∀ i, eval (fun _ => 1) (pderiv i P) = 0) ↔
    ∃ H : ι → ι → MvPolynomial ι R,
      P = ∑ i, ∑ j, (X i - 1) * (X j - 1) * H i j := by
  classical
  constructor
  · rintro ⟨hM, hD⟩
    have hP : P ∈ quadraticIdeal := by
      simpa [mass, linearPart, moment, hM, hD] using remainder_mem P
    obtain ⟨H, hH⟩ := Ideal.mem_span_range_iff_exists_fun.mp hP
    refine ⟨fun i j => H (i,j), ?_⟩
    rw [Fintype.sum_prod_type] at hH
    simpa only [edge, mul_comm (H _)] using hH.symm
  · rintro ⟨H, rfl⟩
    constructor
    · simp
    · intro i
      simp

local notation "P" => MvPolynomial ι R

/-- Compact forward spatial shifts with a regular coefficient marking the time step. -/
theorem ward_completion_iff [IsDomain R] (k half : R) (hk : k ≠ 0) (hhalf : half + half = 1)
    (rho : P) :
    (eval (fun _ => 1) rho = 0 ∧ ∀ i, eval (fun _ => 1) (pderiv i rho) = 0) ↔
      ∃ J : ι → P, ∃ S : ι → ι → P, (∀ i j, S i j = S j i) ∧
        C k * rho + ∑ i, (X i - 1) * J i = 0 ∧
        ∀ j, C k * J j + ∑ i, (X i - 1) * S i j = 0 := by
  classical
  let delta : ι → P := fun i => X i - 1
  change _ ↔ ∃ J : ι → P, ∃ S : ι → ι → P, (∀ i j, S i j = S j i) ∧
    C k * rho + ∑ i, delta i * J i = 0 ∧
    ∀ j, C k * J j + ∑ i, delta i * S i j = 0
  constructor
  · intro hmom
    obtain ⟨Q, hQ⟩ := (density_iff rho).mp hmom
    change rho = ∑ i, ∑ j, delta i * delta j * Q i j at hQ
    let U : ι → ι → P := fun i j => C half * (Q i j + Q j i)
    have hU : ∀ i j, U i j = U j i := by intro i j; simp [U, add_comm]
    have hUsum : (∑ i, ∑ j, delta i * delta j * U i j) = rho := by
      have hswap : (∑ i, ∑ j, delta i * delta j * Q j i) =
          ∑ i, ∑ j, delta i * delta j * Q i j := by
        rw [Finset.sum_comm]
        simp only [mul_comm (delta _) (delta _)]
      calc
        _ = C half * (∑ i, ∑ j, delta i * delta j * Q i j) +
            C half * (∑ i, ∑ j, delta i * delta j * Q j i) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, U]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = rho := by
          rw [hswap, ← add_mul, ← map_add, hhalf, map_one, one_mul, ← hQ]
    let J : ι → P := fun j => -(C k * ∑ i, delta i * U j i)
    let S : ι → ι → P := fun i j => C k * C k * U i j
    refine ⟨J, S, fun i j => by simp only [S, hU i j], ?_, ?_⟩
    · have hJE : (∑ i, delta i * J i) =
          -(C k * (∑ i, ∑ j, delta i * delta j * U i j)) := by
        simp only [J, mul_neg, Finset.sum_neg_distrib, neg_inj]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hJE, hUsum, add_neg_cancel]
    · intro j
      simp only [J, S, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      rw [hU j i]
      ring
  · rintro ⟨J, S, _, hE, hM⟩
    have hE' : C k * rho = -(∑ i, delta i * J i) := eq_neg_of_add_eq_zero_left hE
    have hM' (j : ι) : C k * J j = -(∑ i, delta i * S i j) :=
      eq_neg_of_add_eq_zero_left (hM j)
    have hsecond : C (k * k) * rho = ∑ j, ∑ i, delta j * delta i * S i j := by
      calc
        _ = C k * (C k * rho) := by rw [map_mul, mul_assoc]
        _ = -(∑ j, delta j * (C k * J j)) := by
          rw [hE', mul_neg, Finset.mul_sum]
          apply congrArg Neg.neg
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by simp only [hM', mul_neg, Finset.sum_neg_distrib, neg_neg,
          Finset.mul_sum, mul_assoc]
    have hf := (density_iff (C (k * k) * rho)).2 ⟨fun i j => S j i, hsecond⟩
    have hkk := mul_ne_zero hk hk
    constructor
    · exact (mul_eq_zero.mp (by simpa using hf.1)).resolve_left hkk
    · intro i
      exact (mul_eq_zero.mp (by simpa [pderiv_C_mul] using hf.2 i)).resolve_left hkk

end

end D5.S3.Geometry.Lorentz.CompactWardDensity
