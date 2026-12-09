/- GID: D5/S3/Zeros/PochhammerDeformation/Numerator
   generality: G
   mirror-B: D5/B/S3/Zeros/PochhammerDeformation/Numerator
   mirror-E: none(waiver:general-theorems-no-computational-artifact)
   anchors: []
   utility: none
   digest: Generating numerator root transport and multiplication for generalized f-Eulerian polynomials. -/

import D5.S3.Zeros.PochhammerDeformation.TwoFactor
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Algebra.Polynomial.Reverse

noncomputable section

namespace D5.S3.Zeros.PochhammerDeformation.Numerator
open Polynomial Finset
open D5.S3.Zeros.PochhammerDeformation.QuadraticInterval

def weight (a : ℝ) (k : ℕ) : ℝ := (ascPochhammer ℝ k).eval a

private theorem lOp_falling (a : ℝ) (ha : 0 < a) (k : ℕ) :
    lOp a (descPochhammer ℝ k) = weight a k • X ^ k := by
  have h := congrArg (fun p : ℝ[X] => weight a k • p) (lOp_definition a ha k)
  simpa only [weight, ← smul_eq_C_mul, map_smul, smul_smul,
    mul_inv_cancel₀ (ne_of_gt (ascPochhammer_pos k a ha)), one_smul] using h

private def falling : Polynomial.Sequence ℝ where
  elems' := descPochhammer ℝ
  degree_eq' k := by rw [degree_eq_natDegree (monic_descPochhammer ℝ k).ne_zero,
                          descPochhammer_natDegree]

private theorem exists_falling_expansion (f : ℝ[X]) (d : ℕ) (hd : f.natDegree ≤ d) :
    ∃ c : ℕ → ℝ, ∑ k ∈ range (d+1), c k • descPochhammer ℝ k = f := by
  have hu : ∀ i ≤ d, IsUnit (falling i).leadingCoeff := fun i _ => by
    change IsUnit (descPochhammer ℝ i).leadingCoeff
    simp [(monic_descPochhammer ℝ i).leadingCoeff]
  have hm : f ∈ Submodule.span ℝ (falling '' Set.Iic d) := by
    rw [falling.span_degreeLE hu]
    exact Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hd)
  have he : (Set.Iic d : Set ℕ) = ↑(range (d+1)) := by ext k; simp
  rw [he] at hm
  exact (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hm

private theorem lOp_expansion (a : ℝ) (ha : 0 < a) (d : ℕ) (c : ℕ → ℝ) :
    lOp a (∑ k ∈ range (d+1), c k • descPochhammer ℝ k) =
      ∑ k ∈ range (d+1), C (c k * weight a k) * X ^ k := by
  simp only [map_sum, map_smul, lOp_falling a ha, smul_smul]
  simp only [smul_eq_C_mul]

private theorem lOp_degree (a : ℝ) (ha : 0 < a) (f : ℝ[X]) (hf : f ≠ 0) :
    (lOp a f).natDegree = f.natDegree ∧
      (lOp a f).coeff f.natDegree = weight a f.natDegree * f.leadingCoeff := by
  let d := f.natDegree
  obtain ⟨c, hc⟩ := exists_falling_expansion f d (le_refl _)
  have htop : f.coeff d = c d := by
    rw [← hc, finsetSum_coeff]
    rw [Finset.sum_eq_single d]
    · rw [coeff_smul, show (descPochhammer ℝ d).coeff d = 1 by
        convert (monic_descPochhammer ℝ d).coeff_natDegree using 1; simp [descPochhammer_natDegree]]
      simp
    · intro k hk hne
      have hk' : k < d := by simp at hk; omega
      rw [coeff_smul, coeff_eq_zero_of_natDegree_lt (by simpa [descPochhammer_natDegree] using hk')]
      simp
    · simp
  have hq := lOp_expansion a ha d c
  rw [hc] at hq
  have hqd : (lOp a f).natDegree ≤ d := by
    rw [hq]
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa using Nat.lt_succ_iff.mp (mem_range.mp hk))
  have hqc : (lOp a f).coeff d = weight a d * f.leadingCoeff := by
    rw [hq, finsetSum_coeff, Finset.sum_eq_single d]
    · rw [coeff_C_mul_X_pow]
      simp only [ite_true, ← htop, d, coeff_natDegree, mul_comm]
    · intro k hk hne
      rw [coeff_C_mul_X_pow]
      split_ifs <;> simp_all
    · simp
  have hn : (lOp a f).coeff d ≠ 0 := by
    rw [hqc]
    exact mul_ne_zero (ne_of_gt (ascPochhammer_pos d a ha)) (leadingCoeff_ne_zero.mpr hf)
  exact ⟨natDegree_eq_of_le_of_coeff_ne_zero hqd hn, hqc⟩

def homogeneous (d : ℕ) (q : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ range (d+1), C (q.coeff k) * X ^ k * (1-X) ^ (d-k)

def numerator (a : ℝ) (f : ℝ[X]) : ℝ[X] := homogeneous f.natDegree (lOp a f)

private theorem homogeneous_eval₂ (d : ℕ) (q : ℝ[X]) (hdeg : q.natDegree ≤ d)
    {K : Type*} [Field K] (i : ℝ →+* K) (z : K) (hz : z ≠ 1) :
    (homogeneous d q).eval₂ i z =
      (1-z)^d * q.eval₂ i (z/(1-z)) := by
  have h1 : 1-z ≠ 0 := sub_ne_zero.mpr hz.symm
  conv_rhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hdeg)]
  simp only [homogeneous, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
    eval₂_sub, eval₂_one, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [div_pow, show d = (d-k)+k from (Nat.sub_add_cancel hkd).symm] at *
  rw [pow_add]
  simp only [Nat.add_sub_cancel]
  field_simp

private theorem homogeneous_eval (d : ℕ) (q : ℝ[X]) (hdeg : q.natDegree ≤ d)
    (z : ℂ) (hz : z ≠ 1) :
    (homogeneous d q).eval₂ (algebraMap ℝ ℂ) z =
      (1-z)^d * q.eval₂ (algebraMap ℝ ℂ) (z/(1-z)) :=
  homogeneous_eval₂ d q hdeg (algebraMap ℝ ℂ) z hz

private theorem homogeneous_one (d : ℕ) (q : ℝ[X]) :
    (homogeneous d q).eval 1 = q.coeff d := by
  simp only [homogeneous, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    eval_sub, eval_one, sub_self, one_pow, mul_one]
  rw [Finset.sum_eq_single d]
  · simp
  · intro k hk hne
    have hk' : 0 < d-k := by have := mem_range.mp hk; omega
    simp [zero_pow (ne_of_gt hk')]
  · simp

theorem numerator_one (a : ℝ) (ha : 0 < a) (f : ℝ[X]) (hf : f ≠ 0) :
    (numerator a f).eval 1 = weight a f.natDegree * f.leadingCoeff := by
  rw [numerator, homogeneous_one, (lOp_degree a ha f hf).2]

theorem numerator_ne_zero (a : ℝ) (ha : 0 < a) (f : ℝ[X]) (hf : f ≠ 0) :
    numerator a f ≠ 0 := by
  intro h
  have he := numerator_one a ha f hf
  rw [h, eval_zero] at he
  exact (mul_ne_zero (ne_of_gt (ascPochhammer_pos _ a ha))
    (leadingCoeff_ne_zero.mpr hf)) he.symm

def StrictNegative (p : ℝ[X]) : Prop :=
  ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, z.im = 0 ∧ z.re < 0

private theorem root_iff (p : ℝ[X]) (hp : p ≠ 0) (z : ℂ) :
    z ∈ (p.map (algebraMap ℝ ℂ)).roots ↔ p.eval₂ (algebraMap ℝ ℂ) z = 0 := by
  rw [mem_roots (map_ne_zero hp), IsRoot, eval_map]

theorem numerator_root_iff (a : ℝ) (ha : 0 < a) (f : ℝ[X]) (hf : f ≠ 0)
    (z : ℂ) (hz : z ≠ 1) :
    z ∈ ((numerator a f).map (algebraMap ℝ ℂ)).roots ↔
      z/(1-z) ∈ ((lOp a f).map (algebraMap ℝ ℂ)).roots := by
  have hq : lOp a f ≠ 0 := by
    intro h
    have hc := (lOp_degree a ha f hf).2
    rw [h, coeff_zero] at hc
    exact (mul_ne_zero (ne_of_gt (ascPochhammer_pos _ a ha))
      (leadingCoeff_ne_zero.mpr hf)) hc.symm
  rw [root_iff _ (numerator_ne_zero a ha f hf), root_iff _ hq,
    numerator, homogeneous_eval _ _ (le_of_eq (lOp_degree a ha f hf).1) _ hz]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hz.symm))
  · intro h
    rw [h, mul_zero]

private theorem real_of_im_zero (z : ℂ) (h : z.im = 0) : (z.re : ℂ) = z := by
  apply Complex.ext <;> simp [h]

theorem strictNegative_iff (a : ℝ) (ha : 0 < a) (f : ℝ[X]) (hf : f ≠ 0) :
    StrictNegative (numerator a f) ↔
      RealRootsInUnitInterval (lOp a f) ∧ (numerator a f).eval 0 ≠ 0 := by
  have hw := numerator_ne_zero a ha f hf
  have hrootzero : (0 : ℂ) ∈ ((numerator a f).map (algebraMap ℝ ℂ)).roots ↔
      (numerator a f).eval 0 = 0 := by
    rw [root_iff _ hw]
    simp [coeff_zero_eq_eval_zero]
  constructor
  · intro h
    refine ⟨?_, fun hz => by have hh := h 0 (hrootzero.mpr hz); simpa using hh.2⟩
    intro t ht
    by_cases ht1 : t = -1
    · subst t; simp
    have hn : 1+t ≠ 0 := by intro he; apply ht1; linear_combination he
    let z := t/(1+t)
    have hz : z ≠ 1 := by
      intro h
      have he := (div_eq_iff hn).mp h
      have hh : (0 : ℂ) = 1 := by linear_combination he
      exact zero_ne_one hh
    have hinv : z/(1-z) = t := by dsimp [z]; field_simp; ring
    have hzroot := (numerator_root_iff a ha f hf z hz).mpr (by rwa [hinv])
    obtain ⟨him, hneg⟩ := h z hzroot
    have ht_eq : t = ((z.re / (1-z.re) : ℝ) : ℂ) := by
      rw [← hinv, ← real_of_im_zero z him]
      push_cast
      simp
    rw [ht_eq]
    simp only [Complex.ofReal_im, Complex.ofReal_re, Set.mem_Icc, true_and]
    constructor
    · apply (le_div_iff₀ (by linarith : 0 < 1-z.re)).mpr
      linarith
    · exact div_nonpos_of_nonpos_of_nonneg hneg.le (by linarith)
  · rintro ⟨h, hzero⟩ z hzroot
    have hz : z ≠ 1 := by
      intro he
      subst z
      have heval := (root_iff _ hw 1).mp hzroot
      have h1 := numerator_one a ha f hf
      have hn : (numerator a f).eval 1 ≠ 0 := by
        rw [h1]
        exact mul_ne_zero (ne_of_gt (ascPochhammer_pos _ a ha)) (leadingCoeff_ne_zero.mpr hf)
      apply hn
      simpa using heval
    let t := z/(1-z)
    have ht := (numerator_root_iff a ha f hf z hz).mp hzroot
    obtain ⟨him, hlo, hhi⟩ := h t ht
    have hn : 1-z ≠ 0 := sub_ne_zero.mpr hz.symm
    have ht1 : t ≠ -1 := by
      intro he
      have he' : z = -1*(1-z) := (div_eq_iff hn).mp he
      have hh : (0 : ℂ) = -1 := by linear_combination he'
      exact (by norm_num : (0 : ℂ) ≠ -1) hh
    have ht0 : t ≠ 0 := by
      intro he
      have he' : z = 0 := (div_eq_zero_iff.mp he).resolve_right hn
      exact hzero (hrootzero.mp (he' ▸ hzroot))
    have hlow : -1 < t.re := lt_of_le_of_ne hlo (by
      intro he; apply ht1; rw [← real_of_im_zero t him, ← he]; norm_num)
    have hhigh : t.re < 0 := lt_of_le_of_ne hhi (by
      intro he; apply ht0; rw [← real_of_im_zero t him, he]; norm_num)
    have htden : 1+t ≠ 0 := by intro he; apply ht1; linear_combination he
    have hinv : z = t/(1+t) := by dsimp [t]; field_simp; ring
    have hz_eq : z = ((t.re/(1+t.re) : ℝ) : ℂ) := by
      rw [hinv, ← real_of_im_zero t him]
      push_cast
      simp
    rw [hz_eq]
    simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
    exact div_neg_of_neg_of_pos hhigh (by linarith)

/-- Formal series for (1-X)^(-a), including arbitrary real exponents. -/
def binomial (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.rescale (-1) (PowerSeries.binomialSeries ℝ (-a))

theorem binomial_coeff (a : ℝ) (n : ℕ) :
    PowerSeries.coeff n (binomial a) = weight a n / n.factorial := by
  simp only [binomial, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff,
    smul_eq_mul, mul_one, Ring.choose_eq_smul, descPochhammer_smeval_eq_ascPochhammer,
    ascPochhammer_smeval_eq_eval, ← descPochhammer_eval_eq_ascPochhammer]
  calc
    (-1 : ℝ)^n * ((n.factorial : ℝ)⁻¹ * (descPochhammer ℝ n).eval (-a)) =
        ((-1)^n * (descPochhammer ℝ n).eval (-a)) * (n.factorial : ℝ)⁻¹ := by ring
    _ = _ := by rw [← ascPochhammer_eval_neg_eq_descPochhammer, neg_neg, weight, div_eq_mul_inv]

private theorem binomial_add (a b : ℝ) :
    binomial (a+b) = binomial a * binomial b := by
  simp only [binomial, neg_add, PowerSeries.binomialSeries_add, map_mul]

private theorem binomial_neg_nat (k : ℕ) :
    binomial (-(k : ℝ)) = (1 - PowerSeries.X : PowerSeries ℝ)^k := by
  simp [binomial, PowerSeries.rescale_X, sub_eq_add_neg]

private theorem binomial_zero : binomial 0 = 1 := by simp [binomial]

private theorem binomial_cancel (a : ℝ) (d k : ℕ) (hk : k ≤ d) :
    (1-PowerSeries.X : PowerSeries ℝ)^(d-k) * binomial (a+d) =
      binomial (a+k) := by
  rw [← binomial_neg_nat, ← binomial_add, Nat.cast_sub hk]
  congr 1
  ring

private theorem weight_add (a : ℝ) (k m : ℕ) :
    weight a (k+m) = weight a k * weight (a+k) m := by
  unfold weight
  rw [← ascPochhammer_mul, eval_mul, eval_comp]
  simp

private theorem falling_weight_coeff (a : ℝ) (n k : ℕ) :
    (descPochhammer ℝ k).eval (n : ℝ) * (weight a n / n.factorial) =
      PowerSeries.coeff n
        (PowerSeries.C (weight a k) * PowerSeries.X^k * binomial (a+k)) := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases h : k ≤ n
  · rw [ite_eq_left h, binomial_coeff, descPochhammer_eval_eq_descFactorial]
    have hw := weight_add a k (n-k)
    rw [Nat.add_sub_of_le h] at hw
    rw [hw]
    have hf : ((n-k).factorial : ℝ) * (n.descFactorial k : ℝ) = n.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial h
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hm : ((n-k).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination (weight a k * weight (a+k) (n-k)) * hf
  · have hh : n < k := by omega
    rw [ite_eq_right h, descPochhammer_eval_coe_nat_of_lt hh, zero_mul, mul_zero]

private theorem homogeneous_expansion (a : ℝ) (ha : 0 < a) (d : ℕ) (c : ℕ → ℝ) :
    homogeneous d (lOp a (∑ k ∈ range (d+1), c k • descPochhammer ℝ k)) =
      ∑ k ∈ range (d+1), C (c k * weight a k) * X^k * (1-X)^(d-k) := by
  rw [lOp_expansion a ha]
  unfold homogeneous
  apply sum_congr rfl
  intro k hk
  have h : (∑ j ∈ range (d+1), C (c j * weight a j) * X^j : ℝ[X]).coeff k =
      c k * weight a k := by
    rw [finsetSum_coeff, Finset.sum_eq_single k]
    · simp only [coeff_C_mul_X_pow, ite_true]
    · intro j hj hne
      rw [coeff_C_mul_X_pow]
      split_ifs <;> simp_all
    · exact fun hn => (hn hk).elim
  rw [h]

def weightedSeries (a : ℝ) (f : ℝ[X]) : PowerSeries ℝ :=
  PowerSeries.mk fun n => f.eval (n : ℝ) * (weight a n / n.factorial)

theorem numerator_series (a : ℝ) (ha : 0 < a) (f : ℝ[X]) :
    weightedSeries a f = (numerator a f : PowerSeries ℝ) *
      binomial (a+f.natDegree) := by
  let d := f.natDegree
  obtain ⟨c, hc⟩ := exists_falling_expansion f d (le_refl _)
  have hw : numerator a f =
      ∑ k ∈ range (d+1), C (c k * weight a k) * X^k * (1-X)^(d-k) := by
    change homogeneous d (lOp a f) = _
    rw [← hc, homogeneous_expansion a ha]
  rw [hw]
  change weightedSeries a f = (Polynomial.coeToPowerSeries.ringHom
    (∑ k ∈ range (d+1), C (c k * weight a k) * X^k * (1-X)^(d-k))) * binomial (a+d)
  rw [map_sum, Finset.sum_mul]
  have hterm (k : ℕ) (hk : k ∈ range (d+1)) :
      Polynomial.coeToPowerSeries.ringHom
        (C (c k * weight a k) * X^k * (1-X)^(d-k)) * binomial (a+d) =
      PowerSeries.C (c k * weight a k) * PowerSeries.X^k * binomial (a+k) := by
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X, mul_assoc]
    rw [binomial_cancel a d k (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  rw [Finset.sum_congr rfl hterm]
  ext n
  simp only [weightedSeries, PowerSeries.coeff_mk, map_sum]
  rw [← hc, eval_finsetSum, Finset.sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [eval_smul, smul_eq_mul, mul_assoc, falling_weight_coeff]
  simp only [mul_assoc, PowerSeries.coeff_C_mul]

theorem numerator_unique (a : ℝ) (ha : 0 < a) (f p : ℝ[X]) :
    weightedSeries a f = (p : PowerSeries ℝ) * binomial (a+f.natDegree) ↔
      p = numerator a f := by
  rw [numerator_series a ha f]
  constructor
  · intro h
    have he := congrArg (fun q : PowerSeries ℝ => q * binomial (-(a+f.natDegree))) h
    simp only [mul_assoc, ← binomial_add, add_neg_cancel, binomial_zero, mul_one] at he
    exact Polynomial.coe_injective ℝ he.symm
  · rintro rfl; rfl

/-- Translation followed by reversal explains the exact degree lost at the Newton endpoint. -/
private theorem homogeneous_eq_reverse (q : ℝ[X]) :
    homogeneous q.natDegree q =
      (q.comp (X + C (-1))).reverse.comp (1-X) := by
  let r := q.comp (X + C (-1))
  let d := q.natDegree
  have hrd : r.natDegree = d := by
    change (q.comp (X + C (-1))).natDegree = q.natDegree
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.finite_singleton (1 : ℝ)).infinite_compl).mono
  intro x hx
  have hx1 : x ≠ 1 := by simpa using hx
  have hn : 1-x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hi : (1-x)⁻¹ ≠ 0 := inv_ne_zero hn
  let : Invertible ((1-x)⁻¹) := invertibleOfNonzero hi
  have hr := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℝ) ((1-x)⁻¹) r.natDegree r (le_refl _)
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, ← reverse, hrd, inv_pow] at hr
  have he := homogeneous_eval₂ d q (le_refl _) (RingHom.id ℝ) x hx1
  simp only [eval₂_id] at he
  change (homogeneous d q).eval x = (r.reverse.comp (1-X)).eval x
  rw [he, eval_comp, eval_sub, eval_one, eval_X]
  have heval : r.eval ((1-x)⁻¹) = q.eval (x/(1-x)) := by
    simp only [r, eval_comp, eval_add, eval_X, eval_C]
    congr 1
    field_simp
    ring
  rw [heval] at hr
  field_simp at hr
  linear_combination -hr

theorem numerator_degree_drop (a : ℝ) (ha : 0 < a) (f : ℝ[X]) (hf : f ≠ 0) :
    (numerator a f).natDegree =
      f.natDegree - (lOp a f).rootMultiplicity (-1) := by
  have hd := (lOp_degree a ha f hf).1
  unfold numerator
  rw [← hd, homogeneous_eq_reverse, natDegree_comp, reverse_natDegree,
    rootMultiplicity_eq_natTrailingDegree]
  have hlin : (1-X : ℝ[X]).natDegree = 1 := by
    rw [show (1-X : ℝ[X]) = -(X-C 1) by simp]
    rw [natDegree_neg, natDegree_X_sub_C]
  rw [hlin, mul_one]
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem numerator_zero (a : ℝ) (ha : 0 < a) (f : ℝ[X]) :
    (numerator a f).eval 0 = f.eval 0 := by
  have h := congrArg (PowerSeries.coeff 0) (numerator_series a ha f)
  have hb : PowerSeries.constantCoeff (binomial (a+f.natDegree)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, binomial_coeff]
    simp [weight]
  simpa [weightedSeries, weight, coeff_zero_eq_eval_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hb] using h.symm

/-- The closed Newton-interval product theorem implies the published Open Problem 2. -/
private theorem openProblem2_of_interval_product (a : ℝ) (ha : 0 < a)
    (f g : ℝ[X]) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfRoots : StrictNegative (numerator a f))
    (hgRoots : StrictNegative (numerator a g))
    (hproduct : RealRootsInUnitInterval (lOp a f) →
      RealRootsInUnitInterval (lOp a g) →
      RealRootsInUnitInterval (lOp a (f*g))) :
    StrictNegative (numerator a (f*g)) := by
  obtain ⟨hfI, hf0⟩ := (strictNegative_iff a ha f hf).mp hfRoots
  obtain ⟨hgI, hg0⟩ := (strictNegative_iff a ha g hg).mp hgRoots
  apply (strictNegative_iff a ha (f*g) (mul_ne_zero hf hg)).mpr
  refine ⟨hproduct hfI hgI, ?_⟩
  rw [numerator_zero a ha] at hf0 hg0 ⊢
  rw [eval_mul]
  exact mul_ne_zero hf0 hg0

/-- The original generating-series formulation of Karp and Vishnyakova,
arXiv:2509.13897v1, Open Problem 2. The three numerator polynomials are
identified by their defining series, with the product denominator exponent
equal to the sum of the two degrees plus the parameter. -/
theorem openProblem2 (a : ℝ) (ha : 0 < a)
    (f g wf wg wfg : ℝ[X]) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfSeries : weightedSeries a f = (wf : PowerSeries ℝ) * binomial (a + f.natDegree))
    (hgSeries : weightedSeries a g = (wg : PowerSeries ℝ) * binomial (a + g.natDegree))
    (hfgSeries : weightedSeries a (f * g) =
      (wfg : PowerSeries ℝ) * binomial (a + f.natDegree + g.natDegree))
    (hfRoots : StrictNegative wf) (hgRoots : StrictNegative wg) :
    wfg ≠ 0 ∧ StrictNegative wfg := by
  have hdeg : (f * g).natDegree = f.natDegree + g.natDegree :=
    natDegree_mul hf hg
  have hfgSeries' : weightedSeries a (f * g) =
      (wfg : PowerSeries ℝ) * binomial (a + (f * g).natDegree) := by
    rw [hdeg, Nat.cast_add, ← add_assoc]
    exact hfgSeries
  have hwf := (numerator_unique a ha f wf).mp hfSeries
  have hwg := (numerator_unique a ha g wg).mp hgSeries
  have hwfg := (numerator_unique a ha (f * g) wfg).mp hfgSeries'
  rw [hwf] at hfRoots
  rw [hwg] at hgRoots
  rw [hwfg]
  exact ⟨numerator_ne_zero a ha (f * g) (mul_ne_zero hf hg),
    openProblem2_of_interval_product a ha f g hf hg hfRoots hgRoots
      (fun hF hG => (TwoFactor.lOp_mul_preserves_unit_interval a ha f g hf hg hF hG).2)⟩

end D5.S3.Zeros.PochhammerDeformation.Numerator
