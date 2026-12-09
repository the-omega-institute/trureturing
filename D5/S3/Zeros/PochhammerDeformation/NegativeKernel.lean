/- GID: D5/S3/Zeros/PochhammerDeformation/NegativeKernel
   generality: G
   mirror-B: D5/B/S3/Zeros/PochhammerDeformation/NegativeKernel
   mirror-E: none(waiver:general-theorems-no-computational-artifact)
   anchors: []
   utility: none
   digest: Strictly negative zeros of the Pochhammer product kernel. -/

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

namespace D5.S3.Zeros.PochhammerDeformation.NegativeKernel

open Finset Polynomial
open scoped Topology
open Set (Ioo Icc Ioo_subset_Icc_self)

/-- The coefficient kernel with rising factorial denominator `(a)_k`. -/
def H (a : ℝ) (d e : ℕ) : ℝ[X] :=
  ∑ k ∈ range (min d e + 1),
    C ((k.factorial : ℝ) / (ascPochhammer ℝ k).eval a * d.choose k * e.choose k) * X ^ k

private theorem H_comm (a : ℝ) (d e : ℕ) : H a d e = H a e d := by
  unfold H
  rw [min_comm d e]
  apply sum_congr rfl
  intro k _
  rw [mul_right_comm (_ / _) (d.choose k : ℝ) (e.choose k : ℝ)]

@[simp] private theorem H_zero_left (a : ℝ) (e : ℕ) : H a 0 e = 1 := by
  simp [H]

@[simp] private theorem H_zero_right (a : ℝ) (d : ℕ) : H a d 0 = 1 := by
  rw [H_comm, H_zero_left]

private theorem coeff_H (a : ℝ) (d e k : ℕ) :
    (H a d e).coeff k =
      if k ≤ min d e then
        (k.factorial : ℝ) / (ascPochhammer ℝ k).eval a * d.choose k * e.choose k
      else 0 := by
  classical
  rw [H, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private theorem H_ne_zero (a : ℝ) (d e : ℕ) : H a d e ≠ 0 := by
  intro h
  have hc := congrArg (fun p : ℝ[X] => p.coeff 0) h
  simp [coeff_H] at hc

/-- The degree is the smaller index, including when one index is zero. -/
private theorem natDegree_H (a : ℝ) (d e : ℕ) (ha : 0 < a) :
    (H a d e).natDegree = min d e := by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk =>
      by simp [coeff_H, not_le.mpr hk]
  · apply le_natDegree_of_ne_zero
    rw [coeff_H, ite_eq_left le_rfl]
    have := ascPochhammer_pos (min d e) a ha
    have hd := Nat.choose_pos (min_le_left d e)
    have he := Nat.choose_pos (min_le_right d e)
    positivity

/-- The smooth expression used by Rolle before the last derivative. -/
private def seed (s : ℝ) (e : ℕ) (x : ℝ) : ℝ := (1 - x) ^ e * x ^ s

private theorem iteratedDeriv_rpow (s : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (fun y : ℝ => y ^ s) x =
      (descPochhammer ℝ n).eval s * x ^ (s - (n : ℝ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hEq : iteratedDeriv n (fun y : ℝ => y ^ s) =ᶠ[𝓝 x]
        (fun y => (descPochhammer ℝ n).eval s * y ^ (s - (n : ℝ))) :=
      (lt_mem_nhds hx).mono fun _ hy => ih hy
    have hDeriv :=
      (Real.hasDerivAt_rpow_const (p := s - (n : ℝ)) (Or.inl hx.ne')).const_mul
        ((descPochhammer ℝ n).eval s)
    rw [hEq.deriv_eq, hDeriv.deriv, descPochhammer_succ_eval, Nat.cast_succ]
    rw [show s - ((n : ℝ) + 1) = s - n - 1 by ring, mul_assoc]

/-- The Leibniz sum also defines the endpoint values at orders below `d`. -/
private def derivativeExtension (s : ℝ) (e j : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (j + 1),
    (j.choose k : ℝ) * ((-1 : ℝ) ^ k * (e.descFactorial k : ℝ) * (1 - x) ^ (e - k)) *
      ((descPochhammer ℝ (j - k)).eval s * x ^ (s - ((j - k : ℕ) : ℝ)))

private theorem iteratedDeriv_seed (s : ℝ) (e j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (seed s e) x = derivativeExtension s e j x := by
  have h₁ : ContDiffAt ℝ j (fun y : ℝ => (1 - y) ^ e) x := by fun_prop
  have h₂ : ContDiffAt ℝ j (fun y : ℝ => y ^ s) x :=
    Real.contDiffAt_rpow_const (Or.inl hx.ne')
  unfold seed derivativeExtension
  rw [iteratedDeriv_fun_mul h₁ h₂]
  apply sum_congr rfl
  intro k _
  rw [iteratedDeriv_rpow _ _ hx]
  congr 2
  rw [iteratedDeriv_comp_const_sub (s := (1 : ℝ)) (f := fun y : ℝ => y ^ e)]
  simp [iteratedDeriv_pow, smul_eq_mul, mul_assoc]

private theorem extension_endpoints {s : ℝ} {e j : ℕ} (hs : (j : ℝ) < s) (hj : j < e) :
    Continuous (derivativeExtension s e j) ∧
    derivativeExtension s e j 0 = 0 ∧ derivativeExtension s e j 1 = 0 := by
  have hexp (k : ℕ) : 0 < s - ((j - k : ℕ) : ℝ) :=
    sub_pos.mpr (lt_of_le_of_lt (by exact_mod_cast Nat.sub_le j k) hs)
  refine ⟨continuous_finsetSum _ (fun k _ => ?_), ?_, ?_⟩
  · exact (continuous_const.mul (continuous_const.mul ((continuous_const.sub continuous_id).pow _))).mul
      (continuous_const.mul (Real.continuous_rpow_const (hexp k).le))
  · exact sum_eq_zero fun k _ => by simp [Real.zero_rpow (hexp k).ne']
  · apply sum_eq_zero
    intro k hk
    have hklt := Finset.mem_range.mp hk
    have hke : e - k ≠ 0 := by omega
    simp [hke]

/-- A finite set of interior zeros grows by at least one when both endpoints are zeros. -/
private theorem rolle_step {f g : ℝ → ℝ} (hfc : Continuous f) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g x) x)
    (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ Ioo (0 : ℝ) 1 ∧ f x = 0) :
    ∃ T : Finset ℝ, S.card + 1 ≤ T.card ∧
      ∀ x ∈ T, x ∈ Ioo (0 : ℝ) 1 ∧ g x = 0 := by
  classical
  let endpoints := insert (0 : ℝ) (insert 1 S)
  have hend (x : ℝ) (hx : x ∈ endpoints) : x ∈ Icc (0 : ℝ) 1 ∧ f x = 0 := by
    simp only [endpoints, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨⟨le_rfl, zero_le_one⟩, h0⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, h1⟩
    · exact ⟨Ioo_subset_Icc_self (hS x hx).1, (hS x hx).2⟩
  let pairs := (endpoints ×ˢ endpoints).filter fun p => p.1 < p.2
  have between (p : ℝ × ℝ) (hp : p ∈ pairs) :
      ∃ z ∈ Ioo p.1 p.2, g z = 0 := by
    obtain ⟨hp', hlt⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp'
    have hx' := hend _ hx
    have hy' := hend _ hy
    exact exists_hasDerivAt_eq_zero hlt hfc.continuousOn (hx'.2.trans hy'.2.symm)
      (fun _ hz => hderiv _ ⟨hx'.1.1.trans_lt hz.1, hz.2.trans_le hy'.1.2⟩)
  let T := pairs.attach.image fun p => (between p.val p.property).choose
  have hcard : endpoints.card ≤ T.card + 1 := by
    apply card_le_of_interleaved
    intro x hx y hy hxy _
    let p : {p // p ∈ pairs} := ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hxy⟩⟩
    exact ⟨(between p.val p.property).choose,
      mem_image.mpr ⟨p, mem_attach _ _, rfl⟩, (between p.val p.property).choose_spec.1⟩
  have hzero : (0 : ℝ) ∉ S := fun h => (lt_irrefl _) (hS _ h).1.1
  have hone : (1 : ℝ) ∉ S := fun h => (lt_irrefl _) (hS _ h).1.2
  have hendcard : endpoints.card = S.card + 2 := by simp [endpoints, hzero, hone]
  refine ⟨T, by omega, ?_⟩
  intro z hz
  obtain ⟨p, _, rfl⟩ := mem_image.mp hz
  obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp p.property).1
  obtain ⟨hz, hg⟩ := (between p.val p.property).choose_spec
  exact ⟨⟨(hend _ hx).1.1.trans_lt hz.1, hz.2.trans_le (hend _ hy).1.2⟩, hg⟩

private theorem exists_derivative_zeros (a : ℝ) (d e : ℕ) (ha : 0 < a) (hde : d ≤ e)
    (j : ℕ) (hj : j ≤ d) :
    ∃ S : Finset ℝ, j ≤ S.card ∧ ∀ x ∈ S, x ∈ Ioo (0 : ℝ) 1 ∧
      iteratedDeriv j (seed (a + (d : ℝ) - 1) e) x = 0 := by
  induction j with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ j ih =>
    have hjd : j < d := by omega
    have hjr : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show j + 1 ≤ d from hj)
    let s : ℝ := a + (d : ℝ) - 1
    obtain ⟨hc, h0, h1⟩ := extension_endpoints (s := s) (e := e)
      (show (j : ℝ) < s by dsimp [s]; linarith) (hjd.trans_le hde)
    obtain ⟨S, hcard, hS⟩ := ih hjd.le
    have hEq (x : ℝ) (hx : 0 < x) :
        iteratedDeriv j (seed s e) x = derivativeExtension s e j x :=
      iteratedDeriv_seed s e j hx
    have hderiv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt (derivativeExtension s e j) (iteratedDeriv (j + 1) (seed s e) x) x := by
      have hsm : ContDiffAt ℝ (j + 1 : ℕ) (seed s e) x := by
        exact (show ContDiffAt ℝ (j + 1 : ℕ) (fun y : ℝ => (1 - y) ^ e) x by fun_prop).mul
          (Real.contDiffAt_rpow_const (Or.inl hx.1.ne'))
      have heq : iteratedDeriv j (seed s e) =ᶠ[𝓝 x] derivativeExtension s e j :=
        (lt_mem_nhds hx.1).mono fun y hy => hEq y hy
      rw [iteratedDeriv_succ]
      have hlt := Nat.cast_lt (α := WithTop ℕ∞) |>.mpr (Nat.lt_succ_self j)
      have hdiff := ContDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
        (hsm.contDiffWithinAt (s := Set.univ)) hlt (by simp)
      rw [iteratedDerivWithin_univ, differentiableWithinAt_univ] at hdiff
      exact hdiff.hasDerivAt.congr_of_eventuallyEq heq.symm
    obtain ⟨T, hT, hzeros⟩ := rolle_step hc h0 h1 hderiv S fun x hx => by
      obtain ⟨hx, hz⟩ := hS x hx
      exact ⟨hx, (hEq x hx.1).symm.trans hz⟩
    exact ⟨T, by omega, hzeros⟩

private theorem rodrigues (a : ℝ) (d e : ℕ) (ha : 0 < a) (hde : d ≤ e)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv d (seed (a + (d : ℝ) - 1) e) x =
      (ascPochhammer ℝ d).eval a * x ^ (a - 1) * (1 - x) ^ e *
        (H a d e).eval (-x / (1 - x)) := by
  rw [iteratedDeriv_seed _ _ _ hx.1, derivativeExtension]
  simp only [H, min_eq_left hde, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkd := Nat.le_of_lt_succ (mem_range.mp hk)
  have hke := hkd.trans hde
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hcast : ((d - k : ℕ) : ℝ) = (d : ℝ) - k := Nat.cast_sub hkd
  have hs : a + (d : ℝ) - 1 - ((d - k : ℕ) : ℝ) = a + k - 1 := by rw [hcast]; ring
  have hP : (ascPochhammer ℝ k).eval a *
      (descPochhammer ℝ (d - k)).eval (a + (d : ℝ) - 1) = (ascPochhammer ℝ d).eval a := by
    rw [descPochhammer_eval_eq_ascPochhammer, show a + (d : ℝ) - 1 - ((d - k : ℕ) : ℝ) + 1 =
      a + k by rw [hs]; ring]
    have h := congrArg (fun p : ℝ[X] => p.eval a) (ascPochhammer_mul ℝ k (d - k))
    simpa [eval_comp, Nat.add_sub_of_le hkd] using h
  have hP0 := (ascPochhammer_pos k a ha).ne'
  have hr : x ^ (a + (d : ℝ) - 1 - ((d - k : ℕ) : ℝ)) = x ^ (a - 1) * x ^ k := by
    rw [hs, show a + (k : ℝ) - 1 = a - 1 + k by ring, Real.rpow_add_natCast hx.1.ne']
  have hp : (1 - x) ^ e = (1 - x) ^ (e - k) * (1 - x) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hke]
  have hdesc : (descPochhammer ℝ (d - k)).eval (a + (d : ℝ) - 1) =
      (ascPochhammer ℝ d).eval a / (ascPochhammer ℝ k).eval a :=
    (eq_div_iff hP0).mpr (by simpa only [mul_comm] using hP)
  rw [hr, hp, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_pow, neg_pow, hdesc]
  field_simp [hP0, hx1.ne']
  ring

private theorem negative_real_roots (a : ℝ) (d e : ℕ) (ha : 0 < a) (hde : d ≤ e) :
    (H a d e).roots.card = (H a d e).natDegree ∧ ∀ x ∈ (H a d e).roots, x < 0 := by
  classical
  let p := H a d e
  have hp : p ≠ 0 := H_ne_zero a d e
  have hd : p.natDegree = d := by simpa [p, min_eq_left hde] using natDegree_H a d e ha
  obtain ⟨S, hS, hz⟩ := exists_derivative_zeros a d e ha hde d le_rfl
  let transform : ℝ → ℝ := fun x => -x / (1 - x)
  let T := S.image transform
  have hTneg (y : ℝ) (hy : y ∈ T) : y < 0 := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hx' := (hz x hx).1
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hx'.1) (sub_pos.mpr hx'.2)
  have hsub : T ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hx, hxz⟩ := hz x hx
    rw [rodrigues a d e ha hde hx] at hxz
    have hfactor : (ascPochhammer ℝ d).eval a * x ^ (a - 1) * (1 - x) ^ e ≠ 0 :=
      (mul_pos (mul_pos (ascPochhammer_pos d a ha) (Real.rpow_pos_of_pos hx.1 _))
        (pow_pos (sub_pos.mpr hx.2) _)).ne'
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr
      ((mul_eq_zero.mp hxz).resolve_left hfactor))
  have hcard : T.card = S.card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    have hx' : 1 - x ≠ 0 := (sub_pos.mpr (hz x hx).1.2).ne'
    have hy' : 1 - y ≠ 0 := (sub_pos.mpr (hz y hy).1.2).ne'
    change -x / (1 - x) = -y / (1 - y) at hxy
    have h := (div_eq_div_iff hx' hy').mp hxy
    linarith only [show -x = -y by linear_combination h]
  have hcount := Finset.card_le_card hsub
  have hmult := Multiset.toFinset_card_le p.roots
  have hbound := Polynomial.card_roots' p
  have hfull : T = p.roots.toFinset := eq_of_subset_of_card_le hsub (by omega)
  change p.roots.card = p.natDegree ∧ _
  exact ⟨by omega, fun y hy => hTneg y (hfull ▸ Multiset.mem_toFinset.mpr hy)⟩

/-- Every complex root of the kernel is real and strictly negative. -/
theorem roots_H (a : ℝ) (d e : ℕ) (ha : 0 < a) :
    ∀ z ∈ ((H a d e).map (algebraMap ℝ ℂ)).roots, z.im = 0 ∧ z.re < 0 := by
  wlog hde : d ≤ e generalizing d e
  · rw [H_comm a d e]
    exact this e d (le_of_not_ge hde)
  obtain ⟨hcard, hneg⟩ := negative_real_roots a d e ha hde
  rw [← roots_map_of_injective_of_card_eq_natDegree
    (f := algebraMap ℝ ℂ) Complex.ofReal_injective hcard]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
  exact ⟨by simp, by simpa using hneg x hx⟩

end D5.S3.Zeros.PochhammerDeformation.NegativeKernel
