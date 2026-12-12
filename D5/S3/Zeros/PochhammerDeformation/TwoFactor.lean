/- GID: D5/S3/Zeros/PochhammerDeformation/TwoFactor
   generality: G
   mirror-B: D5/B/S3/Zeros/PochhammerDeformation/TwoFactor
   mirror-E: none(waiver:general-theorems-no-computational-artifact)
   anchors: []
   utility: none
   digest: Closed interval root preservation under multiplication for the Pochhammer transform. -/

import D5.S3.Zeros.PochhammerDeformation.ProductIdentity
import D5.S3.Zeros.PochhammerDeformation.NegativeKernel
import D5.S3.Zeros.PochhammerDeformation.HalfPlanePolarization
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.LinearAlgebra.Basis.SMul

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Zeros.PochhammerDeformation.TwoFactor

open Polynomial QuadraticInterval
open scoped BigOperators Nat

local notation "D[" k "]" => ((Polynomial.derivative : _ → _)^[k])
local notation "ιℂ" => (algebraMap ℝ ℂ)

private theorem lOp_injective (a : ℝ) (ha : 0 < a) : Function.Injective (lOp a) := by
  let w (k : ℕ) := (ascPochhammer ℝ k).eval a
  have hw (k : ℕ) : IsUnit (w k) :=
    isUnit_iff_ne_zero.mpr (ascPochhammer_pos k a ha).ne'
  let b := (basisMonomials ℝ).isUnitSMul hw
  unfold lOp
  suffices h : ∀ falling : Module.Basis ℕ ℝ ℝ[X],
      Function.Injective (falling.constr ℝ (fun k => w k • (X : ℝ[X]) ^ k)) by
    exact h _
  intro falling
  have heq : (falling.equiv b (Equiv.refl ℕ)).toLinearMap =
      falling.constr ℝ (fun k => w k • (X : ℝ[X]) ^ k) := by
    apply falling.ext
    intro k
    simp [b, Module.Basis.isUnitSMul_apply, X_pow_eq_monomial]
  rw [← heq]
  exact (falling.equiv b (Equiv.refl ℕ)).injective

private theorem esymm_cons_succ (x : ℂ) (s : Multiset ℂ) (k : ℕ) :
    (x ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + x * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_apply, Multiset.prod_cons]
  congr 1
  simpa only [Multiset.map_map, Function.comp_def, AddMonoidHom.coe_mulLeft] using
    ((AddMonoidHom.mulLeft x).map_multiset_sum
      ((s.powersetCard k).map Multiset.prod)).symm

private theorem coeff_prod_one_add (s : Multiset ℂ) (k : ℕ) :
    ((s.map fun u => 1 + C u * X).prod).coeff k = s.esymm k := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k => simp [Multiset.esymm_of_card_lt (s := (0 : Multiset ℂ)) (by simp : (0 : Multiset ℂ).card < k + 1), coeff_one]
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, add_mul, one_mul, mul_assoc,
      coeff_add, coeff_C_mul, ih]
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul, ih, esymm_cons_succ]

-- Shift to t and scale the indeterminate by b before taking the coefficient.
private theorem scaled_derivative (p : ℂ[X]) (t b : ℂ) (ht : p.eval t ≠ 0) (k : ℕ) :
    b ^ k * (D[k] p).eval t =
      (k.factorial : ℂ) * p.eval t * (p.roots.map (fun r => b / (t - r))).esymm k := by
  have hs : p.Splits := IsAlgClosed.splits p
  let q : ℂ[X] := C b * X + C t
  have hfactor (r : ℂ) (hr : r ∈ p.roots) :
      (X - C r).comp q = C (t - r) * (1 + C (b / (t - r)) * X) := by
    have htr : t - r ≠ 0 := sub_ne_zero.mpr fun h => ht (h ▸ (isRoot_of_mem_roots hr : p.eval r = 0))
    rw [sub_comp, X_comp, C_comp, mul_add, mul_one, ← mul_assoc, ← map_mul,
      ← mul_div_assoc, mul_div_cancel_left₀ b htr, map_sub]
    dsimp [q]
    ring
  have hcomp : p.comp q =
      C (p.eval t) * ((p.roots.map (fun r => b / (t - r))).map
        (fun u => 1 + C u * X)).prod := by
    conv_lhs => rw [hs.eq_prod_roots]
    rw [mul_comp, C_comp]
    change C p.leadingCoeff * compRingHom q ((p.roots.map (X - C ·)).prod) = _
    rw [map_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, coe_compRingHom_apply]
    have hmap : p.roots.map (fun r => (X - C r).comp q) =
        p.roots.map (fun r => C (t - r) * (1 + C (b / (t - r)) * X)) :=
      Multiset.map_congr rfl hfactor
    rw [hmap, Multiset.prod_map_mul, ← mul_assoc]
    have hC : (p.roots.map (fun r => C (t - r))).prod =
        C ((p.roots.map (t - ·)).prod) := by
      rw [map_multiset_prod, Multiset.map_map]
      rfl
    rw [hC, ← map_mul, ← hs.eval_eq_prod_roots, Multiset.map_map]
    rfl
  have hcoeff := congrArg (fun p : ℂ[X] => p.coeff k) hcomp
  change (p.comp q).coeff k = _ at hcoeff
  have hshift : p.comp q = (p.taylor t).comp (C b * X) := by
    rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp]
  rw [hshift, comp_C_mul_X_coeff, taylor_coeff, coeff_C_mul, coeff_prod_one_add] at hcoeff
  rw [← factorial_smul_hasseDeriv]
  rw [LinearMap.smul_apply, eval_smul, nsmul_eq_mul]
  linear_combination (k.factorial : ℂ) * hcoeff

private theorem sqrt_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < z.sqrt.re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  apply Real.sqrt_pos_of_pos
  rcases Complex.mem_slitPlane_iff.mp hz with hre | him
  · positivity
  · have h := Complex.abs_re_lt_norm.mpr him
    linarith [neg_abs_le z.re]

private theorem exists_scale (t : ℂ) (ht : ¬ (t.im = 0 ∧ t.re ∈ Set.Icc (-1) 0)) :
    ∃ b : ℂ, b ^ 2 = t * (1 + t) ∧
      ∀ r : ℂ, r.im = 0 → r.re ∈ Set.Icc (-1) 0 → 0 < (b / (t - r)).re := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ht (by norm_num)
  let w := 1 + t⁻¹
  have hw : w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases him : t.im = 0
    · left
      have htReal : t = (t.re : ℂ) := Complex.ext rfl (by simpa using him)
      have hinterval : ¬ t.re ∈ Set.Icc (-1) 0 := fun h => ht ⟨him, h⟩
      change 0 < (1 + t⁻¹).re
      rw [htReal]
      simp only [← Complex.ofReal_inv, Complex.add_re, Complex.one_re, Complex.ofReal_re]
      by_cases hpos : 0 < t.re
      · positivity
      · have hneg : t.re < -1 := lt_of_not_ge fun h => hinterval ⟨h, le_of_not_gt hpos⟩
        have hfrac : 1 + t.re⁻¹ = (t.re + 1) / t.re := by
          field_simp [show t.re ≠ 0 by linarith]
        rw [hfrac]
        exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · right
      simpa [w, Complex.add_im, Complex.inv_im, (Complex.normSq_pos.mpr ht0).ne'] using him
  let h := w.sqrt
  have hh : 0 < h.re := sqrt_re_pos hw
  have hh0 : h ≠ 0 := fun he => by simp [he] at hh
  have hsq : h ^ 2 = 1 + t⁻¹ := by simp [h, w, Complex.sqrt]
  have hsq_mul : h ^ 2 * t = t + 1 := by
    rw [hsq, add_mul, one_mul, inv_mul_cancel₀ ht0]
  refine ⟨t * h, ?_, ?_⟩
  · rw [mul_pow, pow_two t, mul_assoc, mul_comm t (h ^ 2), hsq_mul, add_comm t 1]
  · intro r hrim hr
    have htSub : t - r ≠ 0 := sub_ne_zero.mpr fun e => ht (e ▸ ⟨hrim, hr⟩)
    have hhInv : 0 < h⁻¹.re := by
      rw [Complex.inv_re]
      exact div_pos hh (Complex.normSq_pos.mpr hh0)
    have heq : (t - r) / (t * h) = (1 + r) * h⁻¹ - r * h := by
      apply (div_eq_iff (mul_ne_zero ht0 hh0)).2
      rw [sub_mul, mul_mul_mul_comm, inv_mul_cancel₀ hh0, mul_one]
      have heq' : r * h * (t * h) = r * (h ^ 2 * t) := by ring
      rw [heq', hsq_mul]
      ring
    have hpos : 0 < ((t - r) / (t * h)).re := by
      rw [heq, Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.add_re,
        Complex.add_im, Complex.one_re, Complex.one_im, hrim]
      simp only [add_zero, zero_mul, sub_zero]
      rcases eq_or_lt_of_le hr.1 with hleft | hinterior
      · rw [← hleft]
        linarith
      · exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hr.2 hh.le)
          (mul_pos (by linarith) hhInv))
    rw [← inv_div, Complex.inv_re]
    exact div_pos hpos (Complex.normSq_pos.mpr (div_ne_zero htSub (mul_ne_zero ht0 hh0)))

private def kernelWeight (a : ℝ) (k : ℕ) : ℂ :=
  ιℂ ((k.factorial : ℝ) / (ascPochhammer ℝ k).eval a)

private theorem diagonal_eq_kernel (a : ℝ) (d e : ℕ) :
    HalfPlanePolarization.diagonal d (fun k => kernelWeight a k * (e.choose k : ℂ)) =
      (NegativeKernel.H a d e).map ιℂ := by
  unfold HalfPlanePolarization.diagonal NegativeKernel.H
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X]
  calc
    _ = ∑ k ∈ Finset.range (min d e + 1),
        monomial k (kernelWeight a k * (e.choose k : ℂ) * (d.choose k : ℂ)) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left d e)))
      intro k hk hkm
      have hkd := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hke : e < k := by
        by_contra! h
        exact hkm (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hkd h)))
      simp [Nat.choose_eq_zero_of_lt hke]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← C_mul_X_pow_eq_monomial]
      simp only [kernelWeight, map_mul, map_natCast]
      ring

private theorem diagonal_roots (a : ℝ) (ha : 0 < a) (d e : ℕ) (t : ℂ)
    (ht : (HalfPlanePolarization.diagonal d (fun k =>
      kernelWeight a k * (e.choose k : ℂ))).eval t = 0) :
    t.im = 0 ∧ t.re ≤ 0 := by
  have hcoeff : (HalfPlanePolarization.diagonal d (fun k =>
      kernelWeight a k * (e.choose k : ℂ))).coeff 0 = 1 := by
    simp [HalfPlanePolarization.coeff_diagonal, kernelWeight]
  rw [diagonal_eq_kernel] at ht hcoeff
  have hne : (NegativeKernel.H a d e).map ιℂ ≠ 0 := by
    intro hzero
    rw [hzero, coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  have hroot := (mem_roots hne).mpr ht
  obtain ⟨him, hre⟩ := NegativeKernel.roots_H a d e ha t hroot
  exact ⟨him, hre.le⟩

private theorem weight_factorials (a : ℝ) (ha : 0 < a) (k : ℕ) :
    ιℂ (ProductIdentity.weight a k) * (k.factorial : ℂ) * (k.factorial : ℂ) =
      kernelWeight a k := by
  have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hpoch := (ascPochhammer_pos k a ha).ne'
  simp only [← map_natCast ιℂ, ← map_mul, kernelWeight]
  congr 1
  unfold ProductIdentity.weight
  field_simp

/-- Vishnyakova, arXiv:2608.03723v1, Open Problem 1.9.
Multiplication preserves the closed Newton root interval for every positive
Pochhammer parameter. Nonzero constants are allowed, with an empty multiset of
roots. The transformed product is nonzero. -/
theorem lOp_mul_preserves_unit_interval (a : ℝ) (ha : 0 < a) (f g : ℝ[X])
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hF : RealRootsInUnitInterval (lOp a f)) (hG : RealRootsInUnitInterval (lOp a g)) :
    lOp a (f * g) ≠ 0 ∧ RealRootsInUnitInterval (lOp a (f * g)) := by
  have hn (p : ℝ[X]) (hp : p ≠ 0) : lOp a p ≠ 0 := by
    intro h
    apply hp
    exact lOp_injective a ha (h.trans ((lOp a).map_zero).symm)
  have hprod := hn (f * g) (mul_ne_zero hf hg)
  refine ⟨hprod, ?_⟩
  intro t ht
  by_contra hout
  obtain ⟨b, hb, hscale⟩ := exists_scale t hout
  let P := (lOp a f).map ιℂ
  let Q := (lOp a g).map ιℂ
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr (hn f hf)
  have hQ : Q ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr (hn g hg)
  have hp : P.eval t ≠ 0 := fun h => hout (hF t ((mem_roots hP).mpr h))
  have hq : Q.eval t ≠ 0 := fun h => hout (hG t ((mem_roots hQ).mpr h))
  let u := P.roots.map (fun r => b / (t - r))
  let v := Q.roots.map (fun r => b / (t - r))
  have hu : ∀ z ∈ u, 0 < z.re := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hz
    exact hscale r (hF r hr).1 (hF r hr).2
  have hv : ∀ z ∈ v, 0 < z.re := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hz
    exact hscale r (hG r hr).1 (hG r hr).2
  have huCard : u.card = (lOp a f).natDegree := by
    rw [Multiset.card_map, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
    exact natDegree_map_eq_of_injective Complex.ofReal_injective _
  have hvCard : v.card = (lOp a g).natDegree := by
    rw [Multiset.card_map, ← (IsAlgClosed.splits Q).natDegree_eq_card_roots]
    exact natDegree_map_eq_of_injective Complex.ofReal_injective _
  have hsum := HalfPlanePolarization.sum_mul_esymm_ne_zero_of_nonpos_real_roots
    (kernelWeight a) hu hv (diagonal_roots a ha u.card v.card)
  have heval : ((lOp a (f * g)).map ιℂ).eval t =
      (P.eval t * Q.eval t) * ∑ k ∈ Finset.range (min u.card v.card + 1),
        kernelWeight a k * u.esymm k * v.esymm k := by
    rw [ProductIdentity.lOp_mul a ha, ProductIdentity.star_eq_sum_min,
      huCard, hvCard, Finset.mul_sum]
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, eval_finsetSum, eval_mul,
      eval_pow, eval_add, eval_C, eval_X, eval_one, ← iterate_derivative_map]
    apply Finset.sum_congr rfl
    intro k _
    change ιℂ (ProductIdentity.weight a k) * (t * (1 + t)) ^ k *
      (D[k] P).eval t * (D[k] Q).eval t = _
    rw [← hb, pow_two b, mul_pow]
    calc
      _ = ιℂ (ProductIdentity.weight a k) * (b ^ k * (D[k] P).eval t) *
          (b ^ k * (D[k] Q).eval t) := by ring
      _ = _ := by
        rw [scaled_derivative P t b hp, scaled_derivative Q t b hq]
        change ιℂ (ProductIdentity.weight a k) *
          ((k.factorial : ℂ) * P.eval t * u.esymm k) *
          ((k.factorial : ℂ) * Q.eval t * v.esymm k) = _
        linear_combination (P.eval t * Q.eval t * u.esymm k * v.esymm k) *
          weight_factorials a ha k
  have htzero := isRoot_of_mem_roots ht
  exact (mul_ne_zero (mul_ne_zero hp hq) hsum) (heval.symm.trans htzero)

end D5.S3.Zeros.PochhammerDeformation.TwoFactor
