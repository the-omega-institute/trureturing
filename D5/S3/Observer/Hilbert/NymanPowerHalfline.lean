/- GID: D5/S3/Observer/Hilbert/NymanPowerHalfline
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanPowerHalfline
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: Power-supported Nyman synthesis has a uniform half-line lower bound with coefficient weights 1/n. -/

import D5.S3.Observer.Hilbert.NymanTailCentering
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translated reciprocal windows control the half-line energy of coefficients
supported on powers of an integer base. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.NymanPowerHalfline

open Set MeasureTheory

private theorem window_pointwise (F : ℝ → ℂ) (R : ℂ) {q t : ℝ}
    (hq : 0 < q) (ht : t ∈ Ioo (q / 2) q)
    (hd : F (t + q) - F t = (q : ℂ) * R) :
    q ^ 2 * ‖R‖ ^ 2 ≤ 5 * q ^ 2 *
      (‖F t‖ ^ 2 / t ^ 2 + ‖F (t + q)‖ ^ 2 / (t + q) ^ 2) := by
  have ht0 : 0 < t := lt_trans (by positivity) ht.1
  have hs0 : 0 < t + q := add_pos ht0 hq
  let u := ‖F t‖ / t
  let v := ‖F (t + q)‖ / (t + q)
  have hu : t * u = ‖F t‖ := by
    unfold u
    field_simp
  have hv : (t + q) * v = ‖F (t + q)‖ := by
    unfold v
    field_simp
  have htriangle : q * ‖R‖ ≤ t * u + (t + q) * v := by
    rw [hu, hv, add_comm]
    have h := norm_sub_le (F (t + q)) (F t)
    rwa [hd, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le] at h
  have hcs :
      (t * u + (t + q) * v) ^ 2 ≤ (t ^ 2 + (t + q) ^ 2) * (u ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (t * v - (t + q) * u)]
  have hscale : t ^ 2 + (t + q) ^ 2 ≤ 5 * q ^ 2 := by
    have h1 : t ^ 2 ≤ q ^ 2 := by gcongr; exact ht.2.le
    have h2 : (t + q) ^ 2 ≤ (2 * q) ^ 2 := by
      gcongr
      linarith [ht.2]
    nlinarith
  calc
    q ^ 2 * ‖R‖ ^ 2 = (q * ‖R‖) ^ 2 := (mul_pow q ‖R‖ 2).symm
    _ ≤ (t * u + (t + q) * v) ^ 2 := (sq_le_sq₀
      (mul_nonneg hq.le (norm_nonneg R))
      ((mul_nonneg hq.le (norm_nonneg R)).trans htriangle)).mpr htriangle
    _ ≤ (t ^ 2 + (t + q) ^ 2) * (u ^ 2 + v ^ 2) := hcs
    _ ≤ 5 * q ^ 2 * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = _ := by simp only [u, v, div_pow]

private theorem window_bound (F : ℝ → ℂ) (R : ℂ) {q : ℝ} (hq : 0 < q)
    (hd : ∀ t ∈ Ioo (q / 2) q, F (t + q) - F t = (q : ℂ) * R)
    (hE : IntegrableOn (fun t => ‖F t‖ ^ 2 / t ^ 2) (Ioi (0 : ℝ))) :
    q * ‖R‖ ^ 2 ≤ 10 *
      ((∫ t in Ioo (q / 2) q, ‖F t‖ ^ 2 / t ^ 2) +
        ∫ t in Ioo (q / 2 + q) (q + q), ‖F t‖ ^ 2 / t ^ 2) := by
  let E (t : ℝ) := ‖F t‖ ^ 2 / t ^ 2
  let a := q / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ q := by dsimp [a]; linarith
  have hshiftOrder : a + q ≤ q + q := by linarith
  have hlocal : IntegrableOn E (Ioo a q) :=
    hE.mono_set fun _ ht => ha.trans ht.1
  have hshiftInterval : IntervalIntegrable E volume (a+q) (q+q) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hshiftOrder).2
    exact hE.mono_set fun _ ht => (add_pos ha hq).trans ht.1
  have hshift : IntervalIntegrable (fun t => E (t+q)) volume a q :=
    (IntervalIntegrable.comp_add_right_iff (c := q) (f := E)).mpr hshiftInterval
  have hshiftIoo : IntegrableOn (fun t => E (t+q)) (Ioo a q) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hshift).mono_set Ioo_subset_Ioc_self
  have hconst : IntegrableOn (fun _ : ℝ => q ^ 2 * ‖R‖ ^ 2) (Ioo a q) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hmono := setIntegral_mono_on hconst ((hlocal.add hshiftIoo).const_mul (5 * q^2))
    measurableSet_Ioo fun t ht => window_pointwise F R hq ht (hd t ht)
  have hshiftEq : (∫ t in Ioo a q, E (t+q)) = ∫ t in Ioo (a+q) (q+q), E t := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_of_le hshiftOrder, integral_Ioc_eq_integral_Ioo]
  simp only [Pi.add_apply] at hmono
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul, integral_const_mul,
    integral_add hlocal hshiftIoo, hshiftEq] at hmono
  have hq2 : 0 < q ^ 2 := by positivity
  change q * ‖R‖ ^ 2 ≤ 10 * ((∫ t in Ioo a q, E t) + ∫ t in Ioo (a+q) (q+q), E t)
  apply (mul_le_mul_iff_right₀ hq2).mp
  dsimp only [a] at hmono
  linarith [hmono]

open Set MeasureTheory
open scoped BigOperators

private theorem disjoint_windows {p k : ℝ} (hp : 2 ≤ p) (hk : 0 < k)
    {α β : ℝ} (hα : 0 < α) (hβ : β ≤ 2 * α) :
    Pairwise (fun i j : ℕ =>
      Disjoint (Ioo (α * (k * p^i)) (β * (k * p^i)))
        (Ioo (α * (k * p^j)) (β * (k * p^j)))) := by
  have hinc {a b : ℕ} (hab : a < b) : β * (k * p^a) ≤ α * (k * p^b) := by
    have hp0 : 0 < p := by linarith
    have hpow := pow_le_pow_right₀ (show 1 ≤ p by linarith) hab
    rw [pow_succ] at hpow
    have hp2 : 2 * p^a ≤ p^a*p := by nlinarith [pow_nonneg hp0.le a]
    have hq : 0 ≤ k * p^a := by positivity
    calc
      _ ≤ (2 * α) * (k * p^a) := mul_le_mul_of_nonneg_right hβ hq
      _ = α * (k * (2 * p^a)) := by ring
      _ ≤ α * (k * p^b) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hp2.trans hpow) hk.le) hα.le
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disjoint_left.mpr fun _ hx hy => (not_lt_of_ge (hinc h)) (hy.1.trans hx.2)
  · exact disjoint_left.mpr fun _ hx hy => (not_lt_of_ge (hinc h)) (hx.1.trans hy.2)

private theorem sum_window_bound {p k : ℝ} (hp : 2 ≤ p) (hk : 0 < k)
    {α β : ℝ} (hα : 0 < α) (hβ : β ≤ 2 * α)
    (E : ℝ → ℝ) (hE : IntegrableOn E (Ioi 0)) (hpos : ∀ t, 0 ≤ E t) (M : ℕ) :
    (∑ a ∈ Finset.range M, ∫ t in Ioo (α * (k * p^a)) (β * (k * p^a)), E t) ≤
      ∫ t in Ioi (0 : ℝ), E t := by
  let I (a : ℕ) := Ioo (α * (k * p^a)) (β * (k * p^a))
  have hsub (a : ℕ) : I a ⊆ Ioi (0 : ℝ) := by
    have hp0 : 0 < p := by linarith
    intro t ht
    exact lt_trans (by positivity : 0 < α * (k * p^a)) ht.1
  rw [← integral_biUnion_finset (Finset.range M) (s := I)
    (fun _ _ => measurableSet_Ioo) ((disjoint_windows hp hk hα hβ).set_pairwise ↑(Finset.range M))
    (fun a _ => hE.mono_set (hsub a))]
  apply setIntegral_mono_set hE (Filter.Eventually.of_forall hpos)
  exact Filter.Eventually.of_forall (iUnion₂_subset fun a _ => hsub a)

open scoped BigOperators

private theorem recovery_bound {p : ℝ} (hp : 2 ≤ p) (M : ℕ)
    (b tail : ℕ → ℂ) (hrec : ∀ a < M, b a = tail a - tail (a + 1))
    {E : ℝ} (hzero : ‖tail 0‖ ^ 2 ≤ E)
    (hrest : (∑ a ∈ Finset.range M, p ^ (a + 1) * ‖tail (a + 1)‖ ^ 2) ≤ 60 * E) :
    (∑ a ∈ Finset.range M, p ^ a * ‖b a‖ ^ 2) ≤ 182 * E := by
  have hp0 : 0 ≤ p := by linarith
  let f (a : ℕ) := p ^ a * ‖tail a‖ ^ 2
  have hpoint (a : ℕ) (ha : a ∈ Finset.range M) :
      p ^ a * ‖b a‖ ^ 2 ≤ 2 * f a + f (a + 1) := by
    have htriangle : ‖b a‖ ≤ ‖tail a‖ + ‖tail (a + 1)‖ := by
      rw [hrec a (Finset.mem_range.mp ha)]
      exact norm_sub_le _ _
    have hs : ‖b a‖ ^ 2 ≤ 2 * (‖tail a‖ ^ 2 + ‖tail (a + 1)‖ ^ 2) := by
      calc
        _ ≤ (‖tail a‖ + ‖tail (a + 1)‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htriangle
        _ ≤ _ := by nlinarith [sq_nonneg (‖tail a‖ - ‖tail (a + 1)‖)]
    calc
      _ ≤ p ^ a * (2 * (‖tail a‖ ^ 2 + ‖tail (a + 1)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hs (pow_nonneg hp0 _)
      _ = 2 * f a + 2 * (p ^ a * ‖tail (a + 1)‖ ^ 2) := by unfold f; ring
      _ ≤ _ := by
        apply add_le_add_right
        change _ ≤ p ^ (a + 1) * ‖tail (a + 1)‖ ^ 2
        calc
          _ ≤ p * (p ^ a * ‖tail (a + 1)‖ ^ 2) := mul_le_mul_of_nonneg_right hp
            (mul_nonneg (pow_nonneg hp0 a) (sq_nonneg _))
          _ = _ := by rw [pow_succ p a]; ring
  have hshift : (∑ a ∈ Finset.range M, f a) ≤
      f 0 + ∑ a ∈ Finset.range M, f (a + 1) := by
    have h := Finset.sum_range_succ' f M
    rw [Finset.sum_range_succ] at h
    linarith [show 0 ≤ f M by exact mul_nonneg (pow_nonneg hp0 _) (sq_nonneg _)]
  have hf0 : f 0 ≤ E := by simpa [f] using hzero
  have hfs : (∑ a ∈ Finset.range M, f (a + 1)) ≤ 60 * E := hrest
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith


private theorem translated_term (p k a e : ℕ) (hp : 2 ≤ p) (hk : 0 < k) (hkp : 2*k ≤ p)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t < (k : ℝ) * (p : ℝ)^a) :
    (p : ℝ)^e * Int.fract ((t + (k : ℝ) * (p : ℝ)^a) / (p : ℝ)^e) -
      (p : ℝ)^e * Int.fract (t / (p : ℝ)^e) =
        if a < e then (k : ℝ) * (p : ℝ)^a else 0 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp' : 2 * (k : ℝ) ≤ p := by exact_mod_cast hkp
  have he0 : 0 < (p : ℝ)^e := pow_pos hp0 e
  by_cases h : e ≤ a
  · rw [ite_eq_right (Nat.not_lt.mpr h)]
    have hpower : (p : ℝ)^a = (p : ℝ)^e * (p : ℝ)^(a-e) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    have hl : (t + (k : ℝ)*(p : ℝ)^a) / (p : ℝ)^e =
        t / (p : ℝ)^e + ↑(k * p^(a-e)) := by
      rw [hpower, add_div]
      push_cast
      field_simp
    rw [hl, Int.fract_add_natCast, sub_self]
  · have hlt : a < e := Nat.lt_of_not_ge h
    rw [ite_eq_left hlt]
    have hpow : (p : ℝ)^(a+1) ≤ (p : ℝ)^e :=
      pow_le_pow_right₀ (by linarith) hlt
    rw [pow_succ] at hpow
    have hbound : t + (k : ℝ)*(p : ℝ)^a < (p : ℝ)^e := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hkp') (pow_nonneg hp0.le a)]
    have htself := Int.fract_eq_self.mpr
      ⟨div_nonneg ht he0.le, (div_lt_one he0).mpr (by nlinarith [mul_pos hk0 (pow_pos hp0 a)])⟩
    have hzself := Int.fract_eq_self.mpr
      ⟨div_nonneg (by positivity) he0.le, (div_lt_one he0).mpr hbound⟩
    rw [htself, hzself]
    field_simp
    ring

private theorem window_tail_bound (p k M : ℕ) (hp : 2 ≤ p) (hk : 0 < k)
    (hpk : p ≤ 3 * k) (F : ℝ → ℂ) (tail : ℕ → ℂ)
    (hE : IntegrableOn (fun t => ‖F t‖ ^ 2 / t ^ 2) (Ioi (0 : ℝ)))
    (htrans : ∀ a ∈ Finset.range M, ∀ t ∈ Ioo ((k : ℝ) * (p : ℝ) ^ a / 2)
      ((k : ℝ) * (p : ℝ) ^ a),
        F (t + (k : ℝ) * (p : ℝ) ^ a) - F t = ((k : ℂ) * (p : ℂ) ^ a) * tail (a + 1)) :
    (∑ a ∈ Finset.range M, (p : ℝ) ^ (a + 1) * ‖tail (a + 1)‖ ^ 2) ≤
      60 * ∫ t in Ioi (0 : ℝ), ‖F t‖ ^ 2 / t ^ 2 := by
  let E (t : ℝ) : ℝ := ‖F t‖ ^ 2 / t ^ 2
  let q (a : ℕ) : ℝ := k * (p : ℝ) ^ a
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpk' : (p : ℝ) ≤ 3 * k := by exact_mod_cast hpk
  have hpos (t : ℝ) : 0 ≤ E t := by positivity
  have hq (a : ℕ) : 0 < q a := by
    have hp0 : (0 : ℝ) < p := by linarith
    exact mul_pos hk' (pow_pos hp0 _)
  let U (a : ℕ) := ∫ t in Ioo ((1 / 2) * q a) (1 * q a), E t
  let V (a : ℕ) := ∫ t in Ioo ((3 / 2) * q a) (2 * q a), E t
  have hU : (∑ a ∈ Finset.range M, U a) ≤ ∫ t in Ioi (0 : ℝ), E t :=
    sum_window_bound hp' hk' (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 : ℝ) ≤ 2 * (1 / 2)) E hE hpos M
  have hV : (∑ a ∈ Finset.range M, V a) ≤ ∫ t in Ioi (0 : ℝ), E t :=
    sum_window_bound hp' hk' (by norm_num : (0 : ℝ) < 3 / 2)
      (by norm_num : (2 : ℝ) ≤ 2 * (3 / 2)) E hE hpos M
  have hlocal (a : ℕ) (ha : a ∈ Finset.range M) :
      (p : ℝ) ^ (a + 1) * ‖tail (a + 1)‖ ^ 2 ≤ 30 * (U a + V a) := by
    have hd (t : ℝ) (ht : t ∈ Ioo (q a / 2) (q a)) :
        F (t + q a) - F t = (q a : ℂ) * tail (a + 1) := by
      push_cast [q]
      exact htrans a ha t ht
    have hw := window_bound F (tail (a + 1)) (hq a) hd hE
    have h₁ : q a / 2 = (1 / 2) * q a := by ring
    have h₂ : (1 / 2) * q a + q a = (3 / 2) * q a := by ring
    have h₃ : q a + q a = 2 * q a := by ring
    rw [h₁, h₂, h₃] at hw
    have hscale : (p : ℝ) ^ (a + 1) ≤ 3 * q a := by
      rw [pow_succ p.cast a, mul_comm ((p : ℝ) ^ a)]
      have hp0 : (0 : ℝ) ≤ p := by linarith
      simpa only [mul_assoc, q] using
        mul_le_mul_of_nonneg_right hpk' (pow_nonneg hp0 a)
    calc
      _ ≤ (3 * q a) * ‖tail (a + 1)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
      _ = 3 * (q a * ‖tail (a + 1)‖ ^ 2) := by ring
      _ ≤ _ := by
        have hlocal' : q a * ‖tail (a + 1)‖ ^ 2 ≤ 10 * (U a + V a) := by
          simpa only [one_mul, U, V, E] using hw
        linarith only [hlocal']
  have hsum := Finset.sum_le_sum hlocal
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  linarith

private theorem power_energy_bound (p M : ℕ) (hp : 2 ≤ p) (b : ℕ → ℂ)
    (F : ℝ → ℂ)
    (hF : ∀ t, F t = ∑ a ∈ Finset.range M,
      b a * ↑((p : ℝ) ^ a * Int.fract (t / (p : ℝ) ^ a)))
    (hE : IntegrableOn (fun t => ‖F t‖ ^ 2 / t ^ 2) (Ioi (0 : ℝ))) :
    (∑ a ∈ Finset.range M, (p : ℝ) ^ a * ‖b a‖ ^ 2) ≤
      182 * ∫ t in Ioi (0 : ℝ), ‖F t‖ ^ 2 / t ^ 2 := by
  let k := p / 2
  have hk : 0 < k := by dsimp [k]; omega
  have hkp : 2 * k ≤ p := by dsimp [k]; omega
  have hpk : p ≤ 3 * k := by dsimp [k]; omega
  let tail (a : ℕ) := ∑ e ∈ Finset.range M, if a ≤ e then b e else 0
  let E (t : ℝ) := ‖F t‖ ^ 2 / t ^ 2
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have htrans (a : ℕ) (_ : a ∈ Finset.range M) (t : ℝ)
      (ht : t ∈ Ioo ((k : ℝ) * (p : ℝ) ^ a / 2) ((k : ℝ) * (p : ℝ) ^ a)) :
      F (t + (k : ℝ) * (p : ℝ) ^ a) - F t = (k : ℂ) * (p : ℂ) ^ a * tail (a + 1) := by
    have hq : 0 < (k : ℝ) * (p : ℝ) ^ a := mul_pos (by exact_mod_cast hk) (pow_pos hp0 a)
    have ht0 : 0 ≤ t := le_of_lt ((by linarith : 0 < (k : ℝ) * (p : ℝ) ^ a / 2).trans ht.1)
    rw [hF, hF, ← Finset.sum_sub_distrib]
    dsimp only [tail]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [← mul_sub, ← Complex.ofReal_sub, translated_term p k a e hp hk hkp t ht0 ht.2]
    by_cases he : a < e
    · have he' : a + 1 ≤ e := he
      simp [he, he', mul_comm]
    · have he' : ¬ a + 1 ≤ e := he
      simp [he, he']
  have hrec (a : ℕ) (ha : a < M) : b a = tail a - tail (a + 1) := by
    simp only [tail, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single a]
    · simp
    · intro e _ hne
      by_cases he : a < e
      · simp [he.le, he]
      · have hn : ¬ a ≤ e := by omega
        simp [hn, he]
    · simp [ha]
  have hzero : ‖tail 0‖ ^ 2 ≤ ∫ t in Ioi (0 : ℝ), E t := by
    have hvalue : ∀ t ∈ Ioo (0 : ℝ) 1, E t = ‖tail 0‖ ^ 2 := by
      intro t ht
      have ht0 : (0 : ℝ) < t := ht.1
      have hf : F t = (t : ℂ) * tail 0 := by
        rw [hF]
        dsimp only [tail]
        rw [Finset.mul_sum]
        simp only [Nat.zero_le, ite_true]
        apply Finset.sum_congr rfl
        intro a _
        have hpa : 1 ≤ (p : ℝ) ^ a := one_le_pow₀ (by linarith)
        have hpa0 : 0 < (p : ℝ) ^ a := pow_pos hp0 _
        rw [Int.fract_eq_self.mpr ⟨div_nonneg ht0.le hpa0.le,
          (div_lt_one hpa0).mpr (ht.2.trans_le hpa)⟩, mul_div_cancel₀ _ hpa0.ne']
        exact mul_comm _ _
      dsimp only [E]
      rw [hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, mul_pow]
      field_simp [ht0.ne']
    have hmono := setIntegral_mono_set hE (Filter.Eventually.of_forall
        (show ∀ t, 0 ≤ E t from fun _ => by dsimp [E]; positivity))
      (Filter.Eventually.of_forall (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0))
    rwa [setIntegral_congr_fun measurableSet_Ioo hvalue, setIntegral_const,
      Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1), sub_zero, one_smul] at hmono
  exact recovery_bound hp' M b tail hrec hzero (window_tail_bound p k M hp hk hpk F tail hE htrans)


open MeasureTheory Set
open D5.S3.Observer.Hilbert.NymanTailCentering
open D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open scoped BigOperators

private theorem reciprocal_integral (g : ℝ → ℝ) :
    (∫ t in Ioi (0 : ℝ), g t⁻¹ / t ^ 2) = ∫ x in Ioi (0 : ℝ), g x := by
  rw [← integral_comp_rpow_Ioi g (p := -1) (by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  change g t⁻¹ / t ^ (2 : ℕ) = (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • g (t ^ (-1 : ℝ))
  have hpower : t ^ ((-1 : ℝ) - 1) = (t ^ (2 : ℕ))⁻¹ := by
    rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg ht0, Real.rpow_two]
  rw [hpower, Real.rpow_neg_one]
  norm_num [smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem synthesis_reciprocal_norm (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    ‖synthesis N c‖ ^ 2 =
      ∫ t in Ioi (0 : ℝ),
        ‖∑ i : Fin N, c i * ((Int.fract (t / ((i.val + 1 : ℕ) : ℝ)) : ℝ) : ℂ)‖ ^ 2 / t ^ 2 := by
  let f (x : ℝ) : ℂ :=
    ∑ i : Fin N, c i * ((Int.fract (1 / (((i.val + 1 : ℕ) : ℝ) * x)) : ℝ) : ℂ)
  rw [squared_norm_integral]
  calc
    _ = ∫ x in Ioi (0 : ℝ), ‖f x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [synthesis_representative N c] with x hx
      change ‖(synthesis N c : ℝ → ℂ) x‖ ^ 2 = ‖f x‖ ^ 2
      rw [hx]
    _ = ∫ t in Ioi (0 : ℝ), ‖f t⁻¹‖ ^ 2 / t ^ 2 :=
      (reciprocal_integral (fun x => ‖f x‖ ^ 2)).symm
    _ = ∫ t in Ioi (0 : ℝ),
      ‖∑ i : Fin N, c i * ((Int.fract (t / ((i.val + 1 : ℕ) : ℝ)) : ℝ) : ℂ)‖ ^ 2 / t ^ 2 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have hpos : (0 : ℝ) < t := ht
      have hvalue : f t⁻¹ =
          ∑ i : Fin N, c i * ((Int.fract (t / ((i.val + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
        dsimp only [f]
        apply Finset.sum_congr rfl
        intro i _
        have hi : (((i.val + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        have hquot : 1 / (((i.val + 1 : ℕ) : ℝ) * t⁻¹) = t / ((i.val + 1 : ℕ) : ℝ) := by
          field_simp [hi, ne_of_gt hpos]
        rw [hquot]
      change ‖f t⁻¹‖ ^ 2 / t ^ 2 = _
      rw [hvalue]

open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct

private theorem reciprocal_integrable (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun t => g t⁻¹ / t ^ (2 : ℕ)) (Ioi 0) := by
  refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp
    ((integrableOn_Ioi_comp_rpow_iff g (p := -1) (by norm_num)).mpr hg)
  intro t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have hpower : t ^ ((-1 : ℝ) - 1) = (t ^ (2 : ℕ))⁻¹ := by
    rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg ht0, Real.rpow_two]
  dsimp only
  rw [hpower, Real.rpow_neg_one]
  norm_num [smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem synthesis_reciprocal_integrable (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    IntegrableOn (fun t => ‖∑ i : Fin N, c i *
      ((Int.fract (t / ((i.val + 1 : ℕ) : ℝ)) : ℝ) : ℂ)‖ ^ 2 / t ^ 2) (Ioi (0 : ℝ)) := by
  let f (x : ℝ) : ℂ := ∑ i : Fin N, c i *
    ((Int.fract (1 / (((i.val + 1 : ℕ) : ℝ) * x)) : ℝ) : ℂ)
  have hsource : (synthesis N c : ℝ → ℂ) =ᵐ[positiveMeasure] f :=
    synthesis_representative N c
  have hLp : MemLp f 2 positiveMeasure := (Lp.memLp (synthesis N c)).ae_eq hsource
  have hnorm : IntegrableOn (fun x => ‖f x‖ ^ 2) (Ioi (0 : ℝ)) :=
    hLp.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have heq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : f t⁻¹ =
      ∑ i : Fin N, c i * ((Int.fract (t / ((i.val + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    have ht0 : (0 : ℝ) < t := ht
    unfold f
    apply Finset.sum_congr rfl
    intro i _
    have hi : (((i.val + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hquot : 1 / (((i.val + 1 : ℕ) : ℝ) * t⁻¹) = t / ((i.val + 1 : ℕ) : ℝ) := by
      field_simp [hi, ne_of_gt ht0]
    rw [hquot]
  have hweight := reciprocal_integrable (fun x => ‖f x‖ ^ 2) hnorm
  refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp hweight
  intro t ht
  dsimp only
  rw [heq t ht]

/-- A single integer base suffices for the half-line synthesis lower bound,
uniformly in the cutoff and in the base. -/
theorem power_synthesis_lower {N p : ℕ} (hp : 2 ≤ p)
    (c : EuclideanSpace ℂ (Fin N))
    (support : ∀ i, c i ≠ 0 → ∃ a : ℕ, i.val + 1 = p ^ a) :
    (1 / 182 : ℝ) * (∑ i : Fin N, ‖c i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) ≤
      ‖synthesis N c‖ ^ 2 := by
  classical
  by_cases hN : N = 0
  · subst N
    simp
  let M := Nat.log p N + 1
  have hp1 : 1 < p := by omega
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hbound (a : ℕ) (ha : a < M) : p ^ a ≤ N :=
    ((pow_right_strictMono₀ hp1).monotone (Nat.le_of_lt_succ ha)).trans (Nat.pow_log_le_self p hN)
  let f (a : Fin M) : Fin N := ⟨p ^ a.val - 1, by
    have h := hbound a.val a.isLt
    have hpos := pow_pos (show 0 < p by omega) a.val
    omega⟩
  have hf (a : Fin M) : (f a).val + 1 = p ^ a.val := by
    dsimp [f]
    have hpos := pow_pos (show 0 < p by omega) a.val
    omega
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    apply (pow_right_strictMono₀ hp1).injective
    change p ^ a.val = p ^ b.val
    rw [← hf a, ← hf b, hab]
  have hzero (i : Fin N) (hi : i ∉ Finset.univ.image f) : c i = 0 := by
    by_contra hn
    obtain ⟨a, ha⟩ := support i hn
    have ham : a < M := Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp1 (by omega))
    have he := hf ⟨a, ham⟩
    apply hi
    refine Finset.mem_image.mpr ⟨⟨a, ham⟩, Finset.mem_univ _, Fin.ext ?_⟩
    change (f ⟨a, ham⟩).val + 1 = p ^ a at he
    omega
  have hreindex {V : Type} [AddCommMonoid V] (g : Fin N → V)
      (hvanish : ∀ i, c i = 0 → g i = 0) : (∑ i, g i) = ∑ a, g (f a) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
      (fun i _ hi => hvanish i (hzero i hi)), Finset.sum_image (fun _ _ _ _ h => hfinj h)]
  let b (a : ℕ) : ℂ := if ha : a < M then c (f ⟨a, ha⟩) / ((p : ℂ) ^ a) else 0
  let F (t : ℝ) : ℂ := ∑ i : Fin N,
    c i * ((Int.fract (t / ((i.val + 1 : ℕ) : ℝ)) : ℝ) : ℂ)
  have hF (t : ℝ) : F t = ∑ a ∈ Finset.range M, b a *
      ↑((p : ℝ) ^ a * Int.fract (t / (p : ℝ) ^ a)) := by
    dsimp only [F]
    rw [hreindex _ (fun i hi => by simp [hi])]
    rw [← Fin.sum_univ_eq_sum_range (fun a => b a *
      (↑((p : ℝ) ^ a * Int.fract (t / (p : ℝ) ^ a)) : ℂ))]
    apply Finset.sum_congr rfl
    intro a ha
    have hv : ((p : ℂ) ^ a.val) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp'.ne')
    rw [hf]
    simp only [b, dite_eq_left a.isLt]
    push_cast
    field_simp [hv]
  have hweight : (∑ i : Fin N, ‖c i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) =
      ∑ a ∈ Finset.range M, (p : ℝ) ^ a * ‖b a‖ ^ 2 := by
    rw [hreindex _ (fun i hi => by simp [hi])]
    rw [← Fin.sum_univ_eq_sum_range (fun a => (p : ℝ) ^ a * ‖b a‖ ^ 2)]
    apply Finset.sum_congr rfl
    intro a _
    have hpow : 0 < (p : ℝ) ^ a.val := pow_pos hp' _
    rw [hf]
    simp only [b, dite_eq_left a.isLt, norm_div, norm_pow, Complex.norm_natCast]
    push_cast
    field_simp [hpow.ne']
  have henergy := power_energy_bound p M hp b F hF (synthesis_reciprocal_integrable N c)
  change (∑ a ∈ Finset.range M, (p : ℝ) ^ a * ‖b a‖ ^ 2) ≤
    182 * (∫ t in Ioi (0 : ℝ), ‖F t‖ ^ 2 / t ^ 2) at henergy
  have hnorm := synthesis_reciprocal_norm N c
  change ‖synthesis N c‖ ^ 2 = ∫ t in Ioi (0 : ℝ), ‖F t‖ ^ 2 / t ^ 2 at hnorm
  rw [hweight]
  linarith
end D5.S3.Observer.Hilbert.NymanPowerHalfline
