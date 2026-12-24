/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/RealLinearPatterns
   generality: G
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational representatives of finite real linear zero patterns. -/

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
Omega original.

A finite collection of rational linear forms selects a zero pattern at a real
vector. Their rational common kernel contains a point avoiding every remaining
zero hyperplane. This transfers the pattern to rational coordinates.
-/

open Finset

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealLinearPatterns

private theorem avoid_rational_hyperplanes {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    (S : Submodule ℚ V) (forms : ι → V →ₗ[ℚ] ℚ) (indices : Finset ι)
    (proper : ∀ i ∈ indices, ∃ v ∈ S, forms i v ≠ 0) :
    ∃ v ∈ S, ∀ i ∈ indices, forms i v ≠ 0 := by
  classical
  induction indices using Finset.induction_on with
  | empty => exact ⟨0,S.zero_mem,by simp⟩
  | @insert index rest fresh ih =>
    obtain ⟨v,hv,avoids⟩ := ih (fun i hi => proper i (mem_insert_of_mem hi))
    obtain ⟨w,hw,nonzero⟩ := proper index (mem_insert_self _ _)
    let roots := (insert index rest).image (fun i => -(forms i v)/(forms i w))
    letI : Infinite ℚ := Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective
    obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset roots
    refine ⟨v+c • w,S.add_mem hv (S.smul_mem c hw),fun i hi => ?_⟩
    rw [map_add,map_smul,smul_eq_mul]
    by_cases hwi : forms i w = 0
    · have hi' : i ∈ rest := by
        rcases mem_insert.mp hi with h | h
        · subst i
          exact (nonzero hwi).elim
        · exact h
      simpa only [hwi,mul_zero,add_zero] using avoids i hi'
    · intro hz
      apply hc
      apply mem_image.mpr
      refine ⟨i,hi,?_⟩
      apply (div_eq_iff hwi).2
      linarith only [hz]

private def rowForm {n : ℕ} (row : Fin n → ℚ) : (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun := fun v => ∑ i, row i * v i
  map_add' x y := by simp [Finset.sum_add_distrib,mul_add]
  map_smul' a v := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private def realRow {n : ℕ} (row : Fin n → ℚ) (v : Fin n → ℝ) : ℝ :=
  ∑ i, (row i : ℝ)*v i

private theorem row_kernel_transfer {n : ℕ} {ι : Type*} [Fintype ι]
    (rows : ι → Fin n → ℚ) (target : Fin n → ℚ)
    (premise : ∀ v : Fin n → ℚ, (∀ i, rowForm (rows i) v = 0) → rowForm target v = 0)
    (v : Fin n → ℝ) (zeroRows : ∀ i, realRow (rows i) v = 0) : realRow target v = 0 := by
  have h : (⨅ i, LinearMap.ker (rowForm (rows i))) ≤ LinearMap.ker (rowForm target) := by
    intro x hx
    apply premise
    exact fun i => (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx i))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker h)
  have rowsEq (j : Fin n) : (∑ i, c i * rows i j) = target j := by
    classical
    have hj := congrArg (fun F : (Fin n → ℚ) →ₗ[ℚ] ℚ => F (Pi.single j 1)) hc
    simpa [rowForm,LinearMap.sum_apply,LinearMap.smul_apply,Pi.single_apply,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq] using hj
  unfold realRow
  calc
    _ = ∑ j, (∑ i, ((c i : ℚ) : ℝ) * (rows i j : ℝ)) * v j := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      exact_mod_cast (rowsEq j).symm
    _ = ∑ i, (c i : ℝ) * realRow (rows i) v := by
      simp only [Finset.sum_mul, mul_assoc,realRow,Finset.mul_sum]
      exact Finset.sum_comm
    _ = 0 := by simp [zeroRows]

/-- A finite family of rational homogeneous linear tests has the same zero pattern at some
rational vector as at any given real vector. -/
theorem rational_real_linear_zero_pattern {ι : Type*} [Fintype ι] {n : ℕ}
    (rows : ι → Fin n → ℚ) (v : Fin n → ℝ) :
    ∃ w : Fin n → ℚ, ∀ i, rowForm (rows i) w = 0 ↔ realRow (rows i) v = 0 := by
  classical
  let Z := {i : ι // realRow (rows i) v = 0}
  let S := ⨅ i : Z, LinearMap.ker (rowForm (rows i.1))
  let nonzeros := univ.filter fun i : ι => realRow (rows i) v ≠ 0
  have proper (i : ι) (hi : i ∈ nonzeros) : ∃ w ∈ S, rowForm (rows i) w ≠ 0 := by
    by_contra hn
    push Not at hn
    have premise (w : Fin n → ℚ) (hw : ∀ j : Z, rowForm (rows j.1) w = 0) : rowForm (rows i) w = 0 :=
      hn w ((Submodule.mem_iInf _).mpr hw)
    exact (mem_filter.mp hi).2 (row_kernel_transfer (fun j : Z => rows j.1) (rows i) premise v fun j => j.2)
  obtain ⟨w,hw,hne⟩ := avoid_rational_hyperplanes S (fun i => rowForm (rows i)) nonzeros proper
  refine ⟨w,fun i => ?_⟩
  by_cases h : realRow (rows i) v = 0
  · exact ⟨fun _ => h,fun _ => (Submodule.mem_iInf _).mp hw ⟨i,h⟩⟩
  · exact ⟨fun hz => (hne i (mem_filter.mpr ⟨mem_univ _,h⟩) hz).elim,fun hz => (h hz).elim⟩

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealLinearPatterns
