/- GID: D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation
   generality: I
   mirror-B: D5/B/S3/Arith/PrimeIdeals/EstajiProblem61Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.claim; result=D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.result; claim=D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.claim
   digest: A single prime ideal of C(ℝ, ℝ) refutes Estaji Problem 6.1 at all positive absorption orders. -/

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Estaji Problem 6.1

A prime ideal in the ring of continuous real functions on the real line
obstructs every finite representation in the question.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Topology
open Set Filter Function

namespace D5.S3.Arith.PrimeIdeals.EstajiProblem61Refutation

noncomputable section

/-- The zero set of a continuous real-valued function.
连续实值函数的零点集。 -/
def zeroSet {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) : Set X :=
  {x | f x = 0}

/-- Membership in a z-ideal persists when the zero set grows.
若零点集扩大，函数仍属于同一个 z-理想。 -/
def IsZIdeal {X : Type*} [TopologicalSpace X] (Q : Ideal C(X, ℝ)) : Prop :=
  ∀ ⦃g f : C(X, ℝ)⦄, g ∈ Q → zeroSet g ⊆ zeroSet f → f ∈ Q

/-- A proper ideal is n-absorbing if a factor can be omitted from every
product of n + 1 factors in the ideal while preserving membership.
若任意属于该真理想的 n + 1 项乘积都能删去一项且仍属于该理想，
则该理想为 n-吸收理想。 -/
def IsNAbsorbing {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) : Prop :=
  I ≠ ⊤ ∧
    ∀ a : Fin (n + 1) → R, (∏ i, a i) ∈ I →
      ∃ j : Fin (n + 1), (∏ i : Fin n, a (j.succAbove i)) ∈ I

/-- Some positive order satisfies the universal representation of
Estaji Problem 6.1. The family of principal ideals may be empty.
存在正吸收阶数使 Estaji 问题 6.1 的表示对所有 Tychonoff 空间成立，
其中允许主理想族为空。 -/
def claim : Prop :=
  ∃ n : ℕ, 0 < n ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X]
        (I : Ideal C(X, ℝ)),
      IsNAbsorbing I n → ¬ IsZIdeal I →
        ∃ (k : ℕ) (Q : Ideal C(X, ℝ)),
          IsNAbsorbing Q n ∧ IsZIdeal Q ∧
            ∃ f : Fin k → C(X, ℝ), I = Q ⊓ ⨅ i, Ideal.span ({f i} : Set C(X, ℝ))

local notation "Cfun" => C(ℝ, ℝ)

private def absMap : Cfun := ⟨abs, continuous_abs⟩

private def flatMap : Cfun :=
  ⟨fun x => expNegInvGlue |x|,
    (expNegInvGlue.contDiff (n := 0)).continuous.comp continuous_abs⟩

private theorem zeroSet_flat : zeroSet flatMap = zeroSet absMap := by
  ext x
  change expNegInvGlue |x| = 0 ↔ |x| = 0
  rw [expNegInvGlue.zero_iff_nonpos]
  exact ⟨fun h => le_antisymm h (abs_nonneg _), Eq.le⟩

private theorem flat_pos {x : ℝ} (hx : x ≠ 0) : 0 < flatMap x :=
  expNegInvGlue.pos_of_pos (abs_pos.mpr hx)

private theorem abs_pow_not_mem (n : ℕ) : absMap ^ n ∉ Ideal.span ({flatMap} : Set Cfun) := by
  intro hn
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hn
  have ht : Tendsto (fun x : ℝ => Real.exp x⁻¹ / (x⁻¹) ^ n) (𝓝[>] 0) atTop :=
    (Real.tendsto_exp_div_pow_atTop n).comp tendsto_inv_nhdsGT_zero
  have hgTop : Tendsto (fun x : ℝ => g x) (𝓝[>] 0) atTop := by
    refine ht.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioi (0 : ℝ), self_mem_nhdsWithin, ?_⟩)
    intro x hx
    have hx' : 0 < x := hx
    have hval := DFunLike.congr_fun hg x
    simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply] at hval
    change g x * expNegInvGlue |x| = |x| ^ n at hval
    rw [abs_of_pos hx', expNegInvGlue, ite_eq_right (not_le.mpr hx'), Real.exp_neg] at hval
    change Real.exp x⁻¹ / (x⁻¹) ^ n = g x
    rw [inv_pow, div_inv_eq_mul, ← hval, ← mul_assoc,
      mul_comm (Real.exp x⁻¹) (g x), mul_assoc,
      mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]
  exact not_tendsto_atTop_of_tendsto_nhds
    (g.continuous.continuousWithinAt : ContinuousWithinAt g (Ioi 0) 0) hgTop

private theorem flat_ideal_disjoint :
    Disjoint (↑(Ideal.span ({flatMap} : Set Cfun)) : Set Cfun) (Submonoid.powers absMap) := by
  rw [Set.disjoint_left]
  intro x hx hp
  obtain ⟨n, rfl⟩ := hp
  exact abs_pow_not_mem n hx

private theorem omitted_product_eq {n : ℕ} (a : Fin (n + 1) → Cfun)
    (j : Fin (n + 1)) :
    (∏ i ∈ Finset.univ.erase j, a i) = ∏ i : Fin n, a (j.succAbove i) := by
  rw [Fin.univ_succAbove n j, Finset.erase_cons, Finset.prod_map]
  rfl

private theorem prime_absorbing {P : Ideal Cfun} (hP : P.IsPrime) {n : ℕ}
    (hn : 0 < n) : IsNAbsorbing P n := by
  let _ : P.IsPrime := hP
  refine ⟨hP.ne_top, fun a ha => ?_⟩
  obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp ha
  have hcard : 1 < Fintype.card (Fin (n + 1)) := by simpa using hn
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hcard i
  have hmem : (∏ l ∈ Finset.univ.erase j, a l) ∈ P :=
    P.prod_mem (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ i⟩) hi
  exact ⟨j, omitted_product_eq a j ▸ hmem⟩

private theorem prime_containing_flat_not_principal {P : Ideal Cfun}
    (hP : P.IsPrime) (hflat : flatMap ∈ P) (f : Cfun) : P ≠ Ideal.span ({f} : Set Cfun) := by
  intro hf
  subst P
  have hf0 : f 0 = 0 := by
    by_contra h
    have hu := (ContinuousMap.isUnit_iff_forall_ne_zero f).mpr (fun x hx => by
      have hx0 : x ≠ 0 := fun he => h (he ▸ hx)
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hflat
      have hval := DFunLike.congr_fun hg x
      rw [ContinuousMap.mul_apply, hx, mul_zero] at hval
      exact (flat_pos hx0).ne' hval.symm)
    exact hP.ne_top ((Ideal.span ({f} : Set Cfun)).eq_top_of_isUnit_mem
      (Ideal.mem_span_singleton_self f) hu)
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hflat
  have hf_ne {x : ℝ} (hx : x ≠ 0) : f x ≠ 0 := by
    intro h
    have hval := DFunLike.congr_fun hg x
    rw [ContinuousMap.mul_apply, h, mul_zero] at hval
    exact (flat_pos hx).ne' hval.symm
  let s : Cfun := ⟨fun x => Real.sqrt |f x|, Real.continuous_sqrt.comp f.continuous.abs⟩
  have hs4 : s ^ 4 = f ^ 2 := by
    ext x
    simp only [ContinuousMap.pow_apply]
    change (Real.sqrt |f x|) ^ 4 = f x ^ 2
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (abs_nonneg _), sq_abs]
  have hs : s ∈ Ideal.span ({f} : Set Cfun) := hP.mem_of_pow_mem 4
    (hs4 ▸ (Ideal.span ({f} : Set Cfun)).pow_mem_of_mem (Ideal.mem_span_singleton_self f) 2 (by decide) :
      s ^ 4 ∈ Ideal.span ({f} : Set Cfun))
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp hs
  have hEq : EqOn (fun x : ℝ => (m x) ^ 2 * |f x|) (fun _ => (1 : ℝ)) ({0}ᶜ : Set ℝ) := by
    intro x hx
    have hfx : f x ≠ 0 := hf_ne hx
    have hval := DFunLike.congr_fun hm x
    rw [ContinuousMap.mul_apply] at hval
    change m x * f x = Real.sqrt |f x| at hval
    have hsq := congrArg (fun t : ℝ => t ^ 2) hval
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← sq_abs (f x)] at hsq
    apply mul_right_cancel₀ (abs_ne_zero.mpr hfx)
    simpa only [one_mul, mul_assoc, ← pow_two] using hsq
  have hident := (m.continuous.pow 2 |>.mul f.continuous.abs).ext_on
    (dense_compl_singleton (0 : ℝ)) continuous_const hEq
  have hzero := congrFun hident 0
  simp [hf0] at hzero

private theorem prime_no_representation {P : Ideal Cfun} (hP : P.IsPrime)
    (hflat : flatMap ∈ P) (habs : absMap ∉ P) {k : ℕ}
    (Q : Ideal Cfun) (hQ : IsZIdeal Q) (f : Fin k → Cfun) :
    P ≠ Q ⊓ ⨅ i, Ideal.span ({f i} : Set Cfun) := by
  let _ : P.IsPrime := hP
  intro h
  have hPQ : P ≤ Q := h ▸ inf_le_left
  have hPf (i : Fin k) : P ≤ Ideal.span ({f i} : Set Cfun) :=
    h ▸ inf_le_right.trans (iInf_le _ i)
  have hfa (i : Fin k) : f i ∉ P := by
    intro hi
    exact prime_containing_flat_not_principal hP hflat (f i)
      (le_antisymm (hPf i) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hi)))
  let p : Cfun := ∏ i, f i
  have hp : p ∉ P := by
    intro hp
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hp
    exact hfa i hi
  have habsQ : absMap ∈ Q := hQ (hPQ hflat) zeroSet_flat.le
  have hmem : p * absMap ∈ Q ⊓ ⨅ i, Ideal.span ({f i} : Set Cfun) := by
    refine Ideal.mem_inf.mpr ⟨Q.mul_mem_left p habsQ, Ideal.mem_iInf.mpr fun i => ?_⟩
    exact (Ideal.span ({f i} : Set Cfun)).mul_mem_right absMap
      ((Ideal.span ({f i} : Set Cfun)).prod_mem (Finset.mem_univ i) (Ideal.mem_span_singleton_self _))
  exact (hP.mem_or_mem (h ▸ hmem)).elim hp habs

/-- One prime ideal works for every positive order and every finite family. -/
private theorem real_counterexample :
    ∃ P : Ideal Cfun,
      P.IsPrime ∧ ¬ IsZIdeal P ∧
      (∀ n : ℕ, 0 < n → IsNAbsorbing P n) ∧
      (∀ k : ℕ, ∀ Q : Ideal Cfun, IsZIdeal Q →
        ∀ f : Fin k → Cfun, P ≠ Q ⊓ ⨅ i, Ideal.span ({f i} : Set Cfun)) := by
  obtain ⟨P, hP, hle, hd⟩ :=
    Ideal.exists_le_prime_disjoint (Ideal.span ({flatMap} : Set Cfun))
      (Submonoid.powers absMap) flat_ideal_disjoint
  have hflat : flatMap ∈ P := hle (Ideal.mem_span_singleton_self _)
  have habs : absMap ∉ P := fun ha =>
    Set.disjoint_left.mp hd ha (Submonoid.mem_powers _)
  exact ⟨P, hP, fun h => habs (h hflat zeroSet_flat.le),
    fun _ hn => prime_absorbing hP hn,
    fun _ Q hQ f => prime_no_representation hP hflat habs Q hQ f⟩

/-- No positive order satisfies the universal representation in Estaji Problem 6.1.
Estaji 问题 6.1 所问的普遍表示在每个正吸收阶数均不成立。 -/
theorem result : ¬ claim := by
  obtain ⟨P, _, hz, ha, hrep⟩ := real_counterexample
  rintro ⟨n, hn, h⟩
  obtain ⟨k, Q, _, hQ, f, hEq⟩ := h ℝ P (ha n hn) hz
  exact hrep k Q hQ f hEq

end

end D5.S3.Arith.PrimeIdeals.EstajiProblem61Refutation
