/- GID: D5/S3/Zeros/PochhammerDeformation/HalfPlanePolarization
   generality: G
   mirror-B: D5/B/S3/Zeros/PochhammerDeformation/HalfPlanePolarization
   mirror-E: none(waiver:general-theorems-no-computational-artifact)
   anchors: []
   utility: none
   digest: Polarization and elementary symmetric sums in the right half-plane. -/

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Polarization in the open right half-plane -/

open scoped BigOperators
open Polynomial Complex

namespace D5.S3.Zeros.PochhammerDeformation.HalfPlanePolarization

/-- A complex polynomial is nonvanishing in the open right half-plane. -/
private def RightStable (p : ℂ[X]) : Prop :=
  ∀ z : ℂ, 0 < z.re → p.eval z ≠ 0

/-- Substitute one coordinate of a polarization of arity `n`. -/
private noncomputable def step (n : ℕ) (w : ℂ) (p : ℂ[X]) : ℂ[X] :=
  p + (C w - X) * (C ((n : ℂ)⁻¹) * p.derivative)

private theorem eval_step (n : ℕ) (w z : ℂ) (p : ℂ[X]) :
    (step n w p).eval z = p.eval z + (w - z) * p.derivative.eval z / (n : ℂ) := by
  simp only [step, eval_add, eval_mul, eval_sub, eval_C, eval_X, div_eq_mul_inv]
  ring

private theorem re_eq_normSq_mul_re_inv (z : ℂ) (hz : z ≠ 0) :
    z.re = normSq z * z⁻¹.re := by
  rw [Complex.inv_re]
  field_simp [(Complex.normSq_pos.mpr hz).ne']

private theorem normSq_sum_le {ι : Type*} (s : Finset ι) (u : ι → ℂ) :
    normSq (∑ i ∈ s, u i) ≤ (s.card : ℝ) * ∑ i ∈ s, normSq (u i) := by
  simp only [Complex.normSq_apply, Complex.re_sum, Complex.im_sum, ← pow_two,
    Finset.sum_add_distrib, mul_add]
  exact add_le_add (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => (u i).re))
    (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => (u i).im))

private theorem re_mul_inv_sum_ge {ι : Type*} (s : Finset ι) (u : ι → ℂ)
    {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (hn : s.card ≤ n)
    (hu : ∀ i ∈ s, a * normSq (u i) ≤ (u i).re)
    (hs : (∑ i ∈ s, u i) ≠ 0) :
    a ≤ ((n : ℂ) * (∑ i ∈ s, u i)⁻¹).re := by
  let v : ℂ := ∑ i ∈ s, u i
  have hv : v ≠ 0 := hs
  have hnorm : normSq v ≤ (n : ℝ) * ∑ i ∈ s, normSq (u i) :=
    (normSq_sum_le s u).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
        (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (u i)))
  have hsum : a * (∑ i ∈ s, normSq (u i)) ≤ v.re := by
    rw [Finset.mul_sum, show v.re = ∑ i ∈ s, (u i).re from Complex.re_sum _ _]
    exact Finset.sum_le_sum hu
  have hbound : a * normSq v ≤ (n : ℝ) * v.re := calc
    a * normSq v ≤ a * ((n : ℝ) * ∑ i ∈ s, normSq (u i)) :=
      mul_le_mul_of_nonneg_left hnorm ha
    _ = (n : ℝ) * (a * ∑ i ∈ s, normSq (u i)) := by ring
    _ ≤ (n : ℝ) * v.re := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
  change a ≤ ((n : ℂ) * v⁻¹).re
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.inv_re]
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (Complex.normSq_pos.mpr hv)).2 hbound

private theorem eval_derivative_rootProduct (z : ℂ) (m : Multiset ℂ)
    (h : ∀ r ∈ m, z - r ≠ 0) :
    ((m.map (fun r => X - C r)).prod : ℂ[X]).derivative.eval z =
      ((m.map (fun r => X - C r)).prod : ℂ[X]).eval z *
        (m.map (fun r => (z - r)⁻¹)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons r m ih =>
    have hr := h r (Multiset.mem_cons_self _ _)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, derivative_mul,
      derivative_X_sub_C, eval_add, eval_mul, eval_sub, eval_X, eval_C, one_mul,
      ih (fun t ht => h t (Multiset.mem_cons_of_mem ht))]
    rw [mul_add, mul_right_comm (z - r) _ ((z - r)⁻¹), mul_inv_cancel₀ hr, one_mul]
    rw [mul_assoc]

private theorem eval_derivative_eq_eval_mul_sum {p : ℂ[X]} {z : ℂ}
    (h : ∀ r ∈ p.roots, z - r ≠ 0) :
    p.derivative.eval z = p.eval z * (p.roots.map (fun r => (z - r)⁻¹)).sum := by
  have hfactor := (IsAlgClosed.splits p).eq_prod_roots
  conv_lhs => rw [hfactor]
  conv_rhs => lhs; rw [hfactor]
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C,
    eval_derivative_rootProduct z p.roots h, mul_assoc]

/-- Partial polarization preserves right-half-plane nonvanishing when the arity
is positive and bounds the degree. -/
private theorem RightStable.step {n : ℕ} {w : ℂ} {p : ℂ[X]} (hp : RightStable p)
    (hn : 0 < n) (hd : p.natDegree ≤ n) (hw : 0 < w.re) :
    RightStable (step n w p) := by
  intro z hz
  have hpz := hp z hz
  have hp0 : p ≠ 0 := by
    intro h
    exact hpz (by simp [h])
  have hroot (r : ℂ) (hr : r ∈ p.roots) : r.re ≤ 0 :=
    le_of_not_gt fun h => hp r h ((mem_roots hp0).mp hr)
  have hdiff (r : ℂ) (hr : r ∈ p.roots) : z - r ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.zero_re] at he
    linarith [hroot r hr]
  classical
  let s := p.roots.toEnumFinset
  let u : ℂ × ℕ → ℂ := fun i => (z - i.1)⁻¹
  let v : ℂ := ∑ i ∈ s, u i
  have hderiv : p.derivative.eval z = p.eval z * v := by
    rw [eval_derivative_eq_eval_mul_sum hdiff, Multiset.sum_map_eq_sum_toEnumFinset]
  have hu (i : ℂ × ℕ) (hi : i ∈ s) : z.re * normSq (u i) ≤ (u i).re := by
    have hr := p.roots.mem_of_mem_toEnumFinset hi
    have h := re_eq_normSq_mul_re_inv (u i) (inv_ne_zero (hdiff i.1 hr))
    rw [show (u i)⁻¹ = z - i.1 by simp [u], Complex.sub_re] at h
    rw [h, mul_comm z.re]
    exact mul_le_mul_of_nonneg_left (by linarith [hroot i.1 hr]) (Complex.normSq_nonneg _)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  intro hzero
  rw [eval_step, hderiv, div_eq_mul_inv] at hzero
  have hcancel : 1 + (w - z) * (n : ℂ)⁻¹ * v = 0 := by
    apply (mul_eq_zero.mp (show p.eval z * (1 + (w - z) * (n : ℂ)⁻¹ * v) = 0 by
      linear_combination hzero)).resolve_left hpz
  have hv : v ≠ 0 := by
    intro h
    simp [h] at hcancel
  have hbound : z.re ≤ ((n : ℂ) * v⁻¹).re := by
    exact re_mul_inv_sum_ge s u hz.le
      ((Multiset.card_toEnumFinset _).le.trans ((card_roots' p).trans hd)) hu hv
  have heq : w = z - (n : ℂ) * v⁻¹ := by
    field_simp [hn0, hv] at hcancel ⊢
    linear_combination hcancel
  rw [heq, Complex.sub_re] at hw
  linarith

/-- The diagonal of the linear combination of elementary symmetric polynomials
of arity `n` with weights `c`. -/
noncomputable def diagonal (n : ℕ) (c : ℕ → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), monomial k (c k * (n.choose k : ℂ))

private theorem eval_diagonal (n : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    (diagonal n c).eval z =
      ∑ k ∈ Finset.range (n + 1), c k * (n.choose k : ℂ) * z ^ k := by
  simp [diagonal, eval_finsetSum]

theorem coeff_diagonal (n : ℕ) (c : ℕ → ℂ) (k : ℕ) :
    (diagonal n c).coeff k = c k * (n.choose k : ℂ) := by
  classical
  simp only [diagonal, finsetSum_coeff, coeff_monomial]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hkj : k ≠ j := by
      intro h
      subst j
      exact hk (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    simp [Ne.symm hkj]

private theorem natDegree_diagonal_le (n : ℕ) (c : ℕ → ℂ) :
    (diagonal n c).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp [coeff_diagonal, Nat.choose_eq_zero_of_lt hk]

private theorem step_diagonal (n : ℕ) (w : ℂ) (c : ℕ → ℂ) :
    step (n + 1) w (diagonal (n + 1) c) =
      diagonal n (fun k => c k + w * c (k + 1)) := by
  have hn : (↑(n + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hchoose (k : ℕ) :
      (↑(n + 1) : ℂ) * (n.choose k : ℂ) =
        ((n + 1).choose (k + 1) : ℂ) * (↑(k + 1) : ℂ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  ext k
  rw [step, coeff_add, sub_mul, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_diagonal,
    coeff_derivative, coeff_diagonal, coeff_diagonal]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, sub_zero, Nat.zero_add,
      Nat.choose_one_right]
    field_simp [hn]
    ring
  | succ k =>
    rw [coeff_X_mul, coeff_C_mul, coeff_derivative, coeff_diagonal]
    push_cast
    have hPascal : ((n + 1).choose (k + 1) : ℂ) =
        (n.choose k : ℂ) + (n.choose (k + 1) : ℂ) := by
      exact_mod_cast Nat.choose_succ_succ' n k
    have hleft := hchoose k
    have hright := hchoose (k + 1)
    push_cast at hn hleft hright
    field_simp [hn]
    linear_combination c (k + 1) * (n + 1 : ℂ) * hPascal +
      c (k + 1) * hleft - w * c (k + 2) * hright

private theorem esymm_cons_succ (w : ℂ) (m : Multiset ℂ) (k : ℕ) :
    (w ::ₘ m).esymm (k + 1) = m.esymm (k + 1) + w * m.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_apply, Multiset.prod_cons]
  congr 1
  simpa only [Multiset.map_map, Function.comp_def, AddMonoidHom.coe_mulLeft] using
    ((AddMonoidHom.mulLeft w).map_multiset_sum
      ((m.powersetCard k).map Multiset.prod)).symm

/-- A weighted sum of elementary symmetric polynomials is nonzero at
right-half-plane inputs if its diagonal is nonvanishing there. The multiset
records the arity and all multiplicities. -/
private theorem sum_esymm_ne_zero_of_diagonal {m : Multiset ℂ} (c : ℕ → ℂ)
    (hm : ∀ w ∈ m, 0 < w.re) (hc : RightStable (diagonal m.card c)) :
    (∑ k ∈ Finset.range (m.card + 1), c k * m.esymm k) ≠ 0 := by
  induction m using Multiset.induction_on generalizing c with
  | empty =>
    simpa [eval_diagonal] using hc 1 (by simp)
  | cons w m ih =>
    have hw := hm w (Multiset.mem_cons_self _ _)
    have htail (z : ℂ) (hz : z ∈ m) := hm z (Multiset.mem_cons_of_mem hz)
    have hd : RightStable (diagonal (m.card + 1) c) := by simpa using hc
    have hs := hd.step (Nat.succ_pos _) (natDegree_diagonal_le _ _) hw
    rw [step_diagonal] at hs
    have hi := ih (fun k => c k + w * c (k + 1)) htail hs
    have htop : m.esymm (m.card + 1) = 0 :=
      Multiset.esymm_of_card_lt (Nat.lt_succ_self _)
    simp only [Multiset.card_cons]
    rw [Finset.sum_range_succ', Multiset.esymm_zero, mul_one]
    simp_rw [esymm_cons_succ, mul_add]
    rw [Finset.sum_add_distrib]
    have hshift :
        (∑ k ∈ Finset.range (m.card + 1), c (k + 1) * m.esymm (k + 1)) + c 0 =
          ∑ k ∈ Finset.range (m.card + 1), c k * m.esymm k := by
      calc
        _ = ∑ k ∈ Finset.range (m.card + 2), c k * m.esymm k := by
          rw [Finset.sum_range_succ' (fun k => c k * m.esymm k), Multiset.esymm_zero, mul_one]
        _ = _ := by rw [Finset.sum_range_succ, htop, mul_zero, add_zero]
    rw [add_right_comm, hshift]
    convert hi using 1
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring

private theorem sum_range_eq_of_support_le (f : ℕ → ℂ) {m n : ℕ} (hmn : m ≤ n)
    (hf : ∀ k, m < k → f k = 0) :
    (∑ k ∈ Finset.range (m + 1), f k) = ∑ k ∈ Finset.range (n + 1), f k := by
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn))
  intro k _ hk
  exact hf k (by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hk)

private theorem sum_esymm_ne_zero_of_diagonal_range {m : Multiset ℂ} {N : ℕ}
    (hN : m.card ≤ N) (c : ℕ → ℂ) (hm : ∀ w ∈ m, 0 < w.re)
    (hc : ∀ z : ℂ, 0 < z.re →
      (∑ k ∈ Finset.range (N + 1), c k * (m.card.choose k : ℂ) * z ^ k) ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), c k * m.esymm k) ≠ 0 := by
  rw [← sum_range_eq_of_support_le _ hN (fun k hk => by
    rw [Multiset.esymm_of_card_lt hk, mul_zero])]
  apply sum_esymm_ne_zero_of_diagonal c hm
  intro z hz
  rw [eval_diagonal, sum_range_eq_of_support_le _ hN (fun k hk => by
    simp [Nat.choose_eq_zero_of_lt hk])]
  exact hc z hz

/-- Polarize two groups of variables independently. Each group can have any
size, including zero. -/
private theorem sum_mul_esymm_ne_zero_of_diagonal {u v : Multiset ℂ} (c : ℕ → ℂ)
    (hu : ∀ z ∈ u, 0 < z.re) (hv : ∀ w ∈ v, 0 < w.re)
    (hc : ∀ z w : ℂ, 0 < z.re → 0 < w.re →
      (diagonal u.card (fun k => c k * (v.card.choose k : ℂ))).eval (z * w) ≠ 0) :
    (∑ k ∈ Finset.range (min u.card v.card + 1), c k * u.esymm k * v.esymm k) ≠ 0 := by
  let N := max u.card v.card
  have huN : u.card ≤ N := le_max_left _ _
  have hvN : v.card ≤ N := le_max_right _ _
  have hcut (k : ℕ) (hk : min u.card v.card < k) :
      c k * u.esymm k * v.esymm k = 0 := by
    rcases min_lt_iff.mp hk with hk | hk
    · rw [Multiset.esymm_of_card_lt hk, mul_zero, zero_mul]
    · rw [Multiset.esymm_of_card_lt hk, mul_zero]
  rw [sum_range_eq_of_support_le _ ((min_le_left _ _).trans huN) hcut]
  apply sum_esymm_ne_zero_of_diagonal_range hvN (fun k => c k * u.esymm k) hv
  intro w hw
  have hfirst := sum_esymm_ne_zero_of_diagonal_range huN
    (fun k => c k * (v.card.choose k : ℂ) * w ^ k) hu (by
      intro z hz
      have h := hc z w hz hw
      rw [eval_diagonal, sum_range_eq_of_support_le _ huN (fun k hk => by
        simp [Nat.choose_eq_zero_of_lt hk])] at h
      simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using h)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hfirst

private theorem mul_ne_of_real_nonpos {z w t : ℂ} (hz : 0 < z.re) (hw : 0 < w.re)
    (ht_im : t.im = 0) (ht_re : t.re ≤ 0) :
    z * w ≠ t := by
  intro h
  have hz0 : z ≠ 0 := by
    intro he
    simp [he] at hz
  have hw_eq : w = t * z⁻¹ := by
    rw [← h, mul_right_comm, mul_inv_cancel₀ hz0, one_mul]
  have hinv : 0 < z⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hz (Complex.normSq_pos.mpr hz0)
  rw [hw_eq, Complex.mul_re, ht_im, zero_mul, sub_zero] at hw
  exact hw.not_ge (mul_nonpos_of_nonpos_of_nonneg ht_re hinv.le)

/-- Root exclusion for the two groups of elementary symmetric sums in the
Wagner product formula. The collapsed polynomial has coefficients
`c k * (u.card.choose k) * (v.card.choose k)`. -/
theorem sum_mul_esymm_ne_zero_of_nonpos_real_roots {u v : Multiset ℂ} (c : ℕ → ℂ)
    (hu : ∀ z ∈ u, 0 < z.re) (hv : ∀ w ∈ v, 0 < w.re)
    (hroots : ∀ t : ℂ,
      (diagonal u.card (fun k => c k * (v.card.choose k : ℂ))).eval t = 0 →
        t.im = 0 ∧ t.re ≤ 0) :
    (∑ k ∈ Finset.range (min u.card v.card + 1), c k * u.esymm k * v.esymm k) ≠ 0 := by
  apply sum_mul_esymm_ne_zero_of_diagonal c hu hv
  intro z w hz hw hzero
  obtain ⟨him, hre⟩ := hroots (z * w) hzero
  exact mul_ne_of_real_nonpos hz hw him hre rfl

end D5.S3.Zeros.PochhammerDeformation.HalfPlanePolarization
