/- GID: D5/S3/Arith/ShortIntervals/BalaA105751Sparsity
   generality: I
   mirror-B: D5/B/S3/Arith/ShortIntervals/BalaA105751Sparsity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Counts the indices with a linear valuation excess in OEIS A105751. -/

import D5.S3.Arith.ShortIntervals.BalaA105751TwoIndex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.RingTheory.Int.Basic

/-!
# Sparse valuation excess in Bala's sequence

The norm of the initial product controls its common content. The two-index
bound then separates exceptional indices in each dyadic interval.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

namespace D5.S3.Arith.ShortIntervals.BalaA105751Sparsity

open BalaA105751TwoIndex

private def valuation (p n : ℕ) : ℕ :=
  padicValInt p (intervalProduct 0 n).im

private def contentValuation (p n : ℕ) : ℕ :=
  padicValNat p (Int.gcd (intervalProduct 0 n).re (intervalProduct 0 n).im)

private theorem valuation_gap {p n m : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hnm : n < m) (hm : m ≤ 2 * n) :
    (min (valuation p n) (valuation p m) : ℝ) * Real.log p ≤
      (contentValuation p n : ℝ) * Real.log p +
        ((m - n : ℕ) : ℝ) * Real.log (2 * (n : ℝ) + 1) := by
  let y := (intervalProduct 0 n).im
  let w := (intervalProduct 0 m).im
  let e := min (valuation p n) (valuation p m)
  let d := Int.gcd y w
  have he₁ : p ^ e ∣ y.natAbs :=
    (pow_dvd_pow _ (min_le_left _ _)).trans pow_padicValNat_dvd
  have he₂ : p ^ e ∣ w.natAbs :=
    (pow_dvd_pow _ (min_le_right _ _)).trans pow_padicValNat_dvd
  have hb := (twoIndexBound p n m hp hn hnm hm).2.2.2
  have hd : d ≠ 0 := by
    intro hz
    obtain ⟨hy, hw⟩ := Int.gcd_eq_zero_iff.mp hz
    have hprod : intervalProduct 0 n * intervalProduct n m = intervalProduct 0 m :=
      Finset.prod_Ioc_consecutive _ (Nat.zero_le _) hnm.le
    have hcoord := (congrArg (fun z : GaussianInt => z.im) hprod)
    change (intervalProduct 0 n).re * (intervalProduct n m).im +
      y * (intervalProduct n m).re = w at hcoord
    rw [hy, hw, zero_mul, add_zero] at hcoord
    have hx := (mul_eq_zero.mp hcoord).resolve_right (twoIndexBound p n m hp hn hnm hm).1
    have hne : intervalProduct 0 n ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k _ hz
      have h := congrArg (fun z : GaussianInt => z.re) hz
      norm_num at h
    exact hne (Zsqrtd.ext (by simpa using hx) (by simpa using hy))
  have he : e ≤ padicValNat p d :=
    (padicValNat_dvd_iff_le_of_ne_one hp.ne_one hd).mp (Nat.dvd_gcd he₁ he₂)
  have hnat := (Nat.pow_le_pow_right hp.pos he).trans hb
  have hreal : (p : ℝ) ^ e ≤ (p : ℝ) ^ contentValuation p n *
      (2 * (n : ℝ) + 1) ^ (m - n) := by
    exact_mod_cast hnat
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hlog := Real.log_le_log (pow_pos hp₀ _) hreal
  rw [Real.log_mul (pow_ne_zero _ hp₀.ne') (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
    at hlog
  simpa [e] using hlog

private theorem two_residues {p j : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hj : 0 < j) {a b : ℤ} (ha : (p : ℤ) ^ j ∣ a ^ 2 + 1)
    (hb : (p : ℤ) ^ j ∣ b ^ 2 + 1) :
    (p : ℤ) ^ j ∣ b - a ∨ (p : ℤ) ^ j ∣ b + a := by
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have hpd : (p : ℤ) ∣ (p : ℤ) ^ j := dvd_pow_self _ hj.ne'
  have hd : (p : ℤ) ^ j ∣ (b - a) * (b + a) := by
    convert dvd_sub hb ha using 1
    ring
  have hna : ¬ (p : ℤ) ∣ a := by
    intro h
    apply hpZ.not_dvd_one
    convert dvd_sub (hpd.trans ha) (h.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) using 1
    ring
  have hntwo : ¬ (p : ℤ) ∣ (2 : ℤ) := by
    intro h
    have h' : p ∣ 2 := by exact_mod_cast h
    exact (not_le_of_gt hodd) (Nat.le_of_dvd (by decide) h')
  have hnboth : ¬ ((p : ℤ) ∣ b - a ∧ (p : ℤ) ∣ b + a) := by
    rintro ⟨h₁, h₂⟩
    have h : (p : ℤ) ∣ 2 * a := by
      convert dvd_sub h₂ h₁ using 1
      ring
    exact (hpZ.dvd_mul.mp h).elim hntwo hna
  rcases hpZ.dvd_mul.mp (hpd.trans hd) with h | h
  · exact Or.inl (hpZ.pow_dvd_of_dvd_mul_right j (fun h' => hnboth ⟨h, h'⟩) hd)
  · exact Or.inr (hpZ.pow_dvd_of_dvd_mul_left j (fun h' => hnboth ⟨h', h⟩) hd)

private theorem residue_card_le (n q : ℕ) (a : ℤ) :
    ((Ioc 0 n).filter fun k : ℕ => (k : ℤ) ≡ a [ZMOD (q : ℤ)]).card ≤ n / q + 1 := by
  rw [← Finset.card_range (n / q + 1)]
  apply card_le_card_of_injOn (fun k => k / q)
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Ioc.mp (mem_filter.mp hk).1).2))
  · intro x hx y hy hdiv
    change x / q = y / q at hdiv
    have hmod := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hmod' : x % q = y % q := by
      exact_mod_cast hmod
    calc
      x = x % q + q * (x / q) := (Nat.mod_add_div _ _).symm
      _ = y % q + q * (y / q) := by rw [hmod', hdiv]
      _ = y := Nat.mod_add_div _ _

private def normFactor (k : ℕ) : ℕ := k ^ 2 + 1

private theorem roots_card_le {p j : ℕ} (hp : p.Prime) (hodd : 2 < p) (hj : 0 < j)
    (n : ℕ) :
    ((Ioc 0 n).filter fun k => p ^ j ∣ normFactor k).card ≤ 2 * (n / p ^ j + 1) := by
  let roots := (Ioc 0 n).filter fun k => p ^ j ∣ normFactor k
  change roots.card ≤ _
  by_cases hne : roots.Nonempty
  · obtain ⟨a, ha⟩ := hne
    have ha' : (p : ℤ) ^ j ∣ (a : ℤ) ^ 2 + 1 := by
      exact_mod_cast (mem_filter.mp ha).2
    let left := (Ioc 0 n).filter fun k : ℕ => (k : ℤ) ≡ (a : ℤ) [ZMOD (p ^ j : ℕ)]
    let right := (Ioc 0 n).filter fun k : ℕ => (k : ℤ) ≡ -(a : ℤ) [ZMOD (p ^ j : ℕ)]
    have hsub : roots ⊆ left ∪ right := by
      intro b hb
      have hbm := mem_filter.mp hb
      have hb' : (p : ℤ) ^ j ∣ (b : ℤ) ^ 2 + 1 := by exact_mod_cast hbm.2
      rcases two_residues hp hodd hj ha' hb' with h | h
      · apply mem_union.mpr
        exact Or.inl (mem_filter.mpr ⟨hbm.1, Int.modEq_iff_dvd.mpr (by
          simpa [Int.natCast_pow] using dvd_neg.mpr h)⟩)
      · apply mem_union.mpr
        exact Or.inr (mem_filter.mpr ⟨hbm.1, Int.modEq_iff_dvd.mpr (by
          simpa [Int.natCast_pow, neg_add, sub_eq_add_neg, add_comm] using dvd_neg.mpr h)⟩)
    calc
      roots.card ≤ (left ∪ right).card := card_le_card hsub
      _ ≤ left.card + right.card := card_union_le _ _
      _ ≤ _ := by
        rw [two_mul]
        exact Nat.add_le_add (residue_card_le n (p ^ j) a) (residue_card_le n (p ^ j) (-a))
  · simp [not_nonempty_iff_eq_empty.mp hne]

private theorem val_norm_eq_sum (p : ℕ) [Fact p.Prime] (s : Finset ℕ) :
    padicValNat p (∏ k ∈ s, normFactor k) = ∑ k ∈ s, padicValNat p (normFactor k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [prod_insert hk, sum_insert hk, padicValNat.mul, ih]
    · simp [normFactor]
    · exact prod_ne_zero_iff.mpr fun k _ => by simp [normFactor]

private theorem prefix_norm (n : ℕ) :
    (intervalProduct 0 n).norm.natAbs = ∏ k ∈ Ioc 0 n, normFactor k := by
  unfold intervalProduct
  let s := Ioc 0 n
  change (Zsqrtd.norm (∏ k ∈ s, (⟨1, (k : ℤ)⟩ : GaussianInt))).natAbs =
    ∏ k ∈ s, normFactor k
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk, Zsqrtd.norm_mul, Int.natAbs_mul, ih]
    simp [GaussianInt.natAbs_norm_eq, normFactor, pow_two, add_comm]

private theorem sum_inv_pow_le (x : ℝ) (hx : 1 < x) (L : ℕ) :
    (∑ j ∈ range L, 1 / x ^ (j + 1)) ≤ 1 / (x - 1) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hden : 0 < x - 1 := sub_pos.mpr hx
  induction L with
  | zero => simp [hx.le]
  | succ L ih =>
    have hq : (∑ j ∈ range (L + 1), 1 / x ^ (j + 1)) =
        1 / x + (∑ j ∈ range L, 1 / x ^ (j + 1)) / x := by
      rw [sum_range_succ', div_eq_mul_inv (∑ j ∈ range L, 1 / x ^ (j + 1)), sum_mul]
      simp only [Nat.zero_add, pow_one, add_comm (1 / x)]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [pow_succ, div_mul_eq_div_div, div_eq_mul_inv _ x]
    rw [hq]
    calc
      _ ≤ 1 / x + (1 / (x - 1)) / x :=
        add_le_add_right (div_le_div_of_nonneg_right ih hx0.le) _
      _ = _ := by field_simp; ring

private theorem content_le {p : ℕ} (hp : p.Prime) (hodd : 2 < p) (n : ℕ) :
    (contentValuation p n : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) +
      Nat.log p (n ^ 2 + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let L := Nat.log p (n ^ 2 + 1)
  let s := Ioc 0 n
  let z := intervalProduct 0 n
  let g := Int.gcd z.re z.im
  let e := contentValuation p n
  let P := ∏ k ∈ s, normFactor k
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr fun k _ => by simp [normFactor]
  have hG : p ^ e ∣ g := pow_padicValNat_dvd
  have hX := hG.trans (Int.gcd_dvd_natAbs_left z.re z.im)
  have hY := hG.trans (Int.gcd_dvd_natAbs_right z.re z.im)
  have hpow : p ^ (2 * e) ∣ P := by
    change p ^ (2 * e) ∣ ∏ k ∈ Ioc 0 n, normFactor k
    rw [mul_comm 2 e, pow_mul, pow_two, ← prefix_norm, GaussianInt.natAbs_norm_eq]
    exact Nat.dvd_add (mul_dvd_mul hX hX) (mul_dvd_mul hY hY)
  have h2e := (padicValNat_dvd_iff_le hP).mp hpow
  rw [val_norm_eq_sum p s] at h2e
  have hval (k : ℕ) (hk : k ∈ s) : padicValNat p (normFactor k) ≤ L := by
    apply Nat.le_log_of_pow_le hp.one_lt
    refine (Nat.le_of_dvd (by simp [normFactor]) pow_padicValNat_dvd).trans ?_
    have hkn := (mem_Ioc.mp hk).2
    exact Nat.add_le_add_right (Nat.pow_le_pow_left hkn _) _
  have hcount (k : ℕ) (hk : k ∈ s) : padicValNat p (normFactor k) =
      ∑ j ∈ range L, (if p ^ (j + 1) ∣ normFactor k then 1 else 0) := by
    rw [← card_filter]
    have hre : (range L).filter (fun j => p ^ (j + 1) ∣ normFactor k) =
        range (padicValNat p (normFactor k)) := by
      ext j
      rw [mem_filter, mem_range, mem_range,
        padicValNat_dvd_iff_le (by simp [normFactor])]
      have := hval k hk
      omega
    simp [hre]
  have hsum : 2 * e ≤ ∑ j ∈ range L, 2 * (n / p ^ (j + 1) + 1) := calc
    _ ≤ ∑ k ∈ s, padicValNat p (normFactor k) := h2e
    _ = ∑ j ∈ range L, ((s.filter fun k => p ^ (j + 1) ∣ normFactor k).card) := by
      calc
        _ = ∑ k ∈ s, ∑ j ∈ range L, (if p ^ (j + 1) ∣ normFactor k then 1 else 0) :=
          sum_congr rfl hcount
        _ = _ := by rw [sum_comm]; simp only [card_filter]
    _ ≤ _ := sum_le_sum fun j _ => roots_card_le hp hodd j.succ_pos n
  have hreal : (2 : ℝ) * e ≤ ∑ j ∈ range L, (2 : ℝ) * ((n / p ^ (j + 1) : ℕ) + 1) := by
    exact_mod_cast hsum
  have hp0 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hterm (j : ℕ) : ((n / p ^ (j + 1) : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) ^ (j + 1) := by
    simpa only [Nat.cast_pow] using (Nat.cast_div_le (α := ℝ) (m := n) (n := p ^ (j + 1)))
  have hend : (2 : ℝ) * e ≤ (2 : ℝ) * ((n : ℝ) / ((p : ℝ) - 1) + L) := calc
    _ ≤ ∑ j ∈ range L, (2 : ℝ) * ((n / p ^ (j + 1) : ℕ) + 1) := hreal
    _ ≤ ∑ j ∈ range L, (2 : ℝ) * ((n : ℝ) * (1 / (p : ℝ) ^ (j + 1)) + 1) := by
      apply sum_le_sum
      intro j _
      rw [← div_eq_mul_one_div]
      linarith [hterm j]
    _ = (2 : ℝ) * ((n : ℝ) * (∑ j ∈ range L, 1 / (p : ℝ) ^ (j + 1)) + L) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
      simp
    _ ≤ _ := by
      rw [div_eq_mul_one_div (n : ℝ)]
      gcongr
      exact sum_inv_pow_le p hp0 L
  linarith

private theorem log_controls_interval {p N n : ℕ} (hp : p.Prime) (hn : n ≤ N) :
    let L := Nat.log 2 (N + 1) + 1
    Nat.log p (n ^ 2 + 1) ≤ 2 * L ∧
      Real.log (2 * (n : ℝ) + 1) ≤ (2 * (L : ℝ)) * Real.log 2 := by
  let L := Nat.log 2 (N + 1) + 1
  have hN : N + 1 < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) _
  have hsq : (N + 1) ^ 2 ≤ 2 ^ (2 * L) := by
    rw [mul_comm 2 L, pow_mul]
    exact Nat.pow_le_pow_left hN.le _
  have hbound : n ^ 2 + 1 ≤ 2 ^ (2 * L) := by
    have hle := Nat.pow_le_pow_left hn 2
    exact (by nlinarith : n ^ 2 + 1 ≤ (N + 1) ^ 2).trans hsq
  constructor
  · have hle := hbound.trans (Nat.pow_le_pow_left hp.two_le (2 * L))
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity)
      (lt_of_le_of_lt hle (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _))))
  · have hnat : 2 * n + 1 ≤ 2 ^ (2 * L) :=
      (by nlinarith : 2 * n + 1 ≤ (N + 1) ^ 2).trans hsq
    have hre : 2 * (n : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * L) := by exact_mod_cast hnat
    have hlog := Real.log_le_log (by positivity) hre
    simpa [L, Real.log_pow] using hlog

private theorem log_two_bounds {n : ℕ} (hn : 0 < n) :
    2 ^ Nat.log 2 n ≤ n ∧ n < 2 ^ (Nat.log 2 n + 1) :=
  ⟨Nat.pow_log_le_self _ hn.ne', Nat.lt_pow_succ_log_self (by decide) _⟩

private theorem quotient_separates {M T n m : ℕ} (hM : 0 < M)
    (hdiv : n * T / M = m * T / M) :
    (m - n) * T < M := by
  have h₁ := Nat.mod_add_div (n * T) M
  have h₂ := Nat.mod_add_div (m * T) M
  rw [← hdiv] at h₂
  have h₃ := Nat.mod_lt (m * T) hM
  rw [Nat.sub_mul]
  omega

private noncomputable def exceptional (p : ℕ) (ε : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 4 N).filter fun n => (n : ℝ) / ((p : ℝ) - 1) + ε * n ≤ valuation p n

private theorem exception_gap {p N n m K : ℕ} {ε : ℝ} (hp : p.Prime) (hodd : 2 < p)
    (hε : 0 < ε) (hK : 4 ≤ ε * K) (hn : n ∈ exceptional p ε N)
    (hm : m ∈ exceptional p ε N) (hnm : n < m) (htwo : m ≤ 2 * n)
    (hthreshold : K * (Nat.log 2 (N + 1) + 1) ≤ n) :
    n ≤ (m - n) * (K * (Nat.log 2 (N + 1) + 1)) := by
  let L := Nat.log 2 (N + 1) + 1
  let d := (m - n : ℕ)
  have hn' := mem_filter.mp hn
  have hm' := mem_filter.mp hm
  have hN : n ≤ N := (mem_Icc.mp hn'.1).2
  have hn₀ : 1 ≤ n := (by decide : 1 ≤ 4).trans (mem_Icc.mp hn'.1).1
  have hnle : (n : ℝ) ≤ m := by exact_mod_cast hnm.le
  have hp₀ : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hmin : ((n : ℝ) / ((p : ℝ) - 1)) + ε * n ≤
      (min (valuation p n) (valuation p m) : ℝ) := by
    apply le_min hn'.2
    exact (add_le_add (div_le_div_of_nonneg_right hnle (by linarith))
      (mul_le_mul_of_nonneg_left hnle hε.le)).trans hm'.2
  have hlog := log_controls_interval hp hN
  have hlogNat : (Nat.log p (n ^ 2 + 1) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hlog.1
  have hTh : (K : ℝ) * L ≤ n := by exact_mod_cast hthreshold
  have h4L : 4 * (L : ℝ) ≤ ε * n := by
    calc
      _ ≤ (ε * K) * L := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = ε * ((K : ℝ) * L) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hTh hε.le
  have hdiff : ε * n / 2 ≤
      (min (valuation p n) (valuation p m) : ℝ) - contentValuation p n := by
    linarith [content_le hp hodd n]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogp : Real.log (2 : ℝ) ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hgap : (ε * n / 2) * Real.log 2 ≤ (d : ℝ) * (2 * (L : ℝ) * Real.log 2) := calc
    _ ≤ (ε * n / 2) * Real.log p := mul_le_mul_of_nonneg_left hlogp (by positivity)
    _ ≤ _ := by
      have hmul := mul_le_mul_of_nonneg_right hdiff (hlog2.le.trans hlogp)
      have hval := valuation_gap hp hn₀ hnm htwo
      rw [sub_mul] at hmul
      have hlogmul := mul_le_mul_of_nonneg_left hlog.2 (Nat.cast_nonneg (α := ℝ) d)
      linarith
  have hgap' : ε * n / 2 ≤ (d : ℝ) * (2 * (L : ℝ)) := by
    apply le_of_mul_le_mul_right _ hlog2
    simpa only [mul_assoc] using hgap
  have hlast : ε * n ≤ ε * ((d : ℝ) * ((K : ℝ) * L)) := calc
    _ ≤ (d : ℝ) * (4 * (L : ℝ)) := by linarith
    _ ≤ (d : ℝ) * (ε * K * L) := by gcongr
    _ = _ := by ring
  exact_mod_cast (le_of_mul_le_mul_left hlast hε)

private theorem card_exceptional_le {p K N : ℕ} {ε : ℝ} (hp : p.Prime) (hodd : 2 < p)
    (hε : 0 < ε) (hK : 4 ≤ ε * K) :
    let L := Nat.log 2 (N + 1) + 1
    (exceptional p ε N).card ≤ (L + 1) * (2 * (K * L)) := by
  let L := Nat.log 2 (N + 1) + 1
  let T := K * L
  have hKpos : 0 < K := by
    by_contra! h
    have hk : K = 0 := by omega
    norm_num [hk] at hK
  have hT : 0 < T := Nat.mul_pos hKpos (Nat.succ_pos _)
  let key (n : ℕ) : ℕ × ℕ :=
    if n < T then (0, n) else (Nat.log 2 n + 1, n * T / (2 ^ Nat.log 2 n))
  change (exceptional p ε N).card ≤ (L + 1) * (2 * T)
  rw [← Finset.card_range (L + 1), ← Finset.card_range (2 * T), ← Finset.card_product]
  apply card_le_card_of_injOn key
  · intro n hn
    change key n ∈ range (L + 1) ×ˢ range (2 * T)
    have hn' := mem_Icc.mp (mem_filter.mp hn).1
    have hnpos : 0 < n := by omega
    have hnlog : Nat.log 2 n + 1 ≤ L := by
      exact Nat.succ_le_succ (Nat.log_mono_right (by omega : n ≤ N + 1))
    by_cases hsmall : n < T
    · simp only [key, ite_eq_left hsmall, mem_product, mem_range]
      omega
    · simp only [key, ite_eq_right hsmall, mem_product, mem_range]
      refine ⟨Nat.lt_succ_of_le hnlog, ?_⟩
      apply (Nat.div_lt_iff_lt_mul (by positivity)).2
      calc
        n * T < (2 ^ Nat.log 2 n * 2) * T :=
          Nat.mul_lt_mul_of_pos_right (by simpa [pow_succ] using (log_two_bounds hnpos).2) hT
        _ = 2 * T * (2 ^ Nat.log 2 n) := by ring
  · have hsep (n m : ℕ) (hn : n ∈ exceptional p ε N) (hm : m ∈ exceptional p ε N)
        (hnm : n < m) : key n ≠ key m := by
      intro he
      by_cases hsmall : m < T
      · simp [key, hsmall, lt_trans hnm hsmall, hnm.ne] at he
      by_cases hsmall' : n < T
      · simp [key, hsmall, hsmall'] at he
      simp only [key, ite_eq_right hsmall, ite_eq_right hsmall', Prod.mk.injEq,
        Nat.add_right_cancel_iff] at he
      let M := 2 ^ Nat.log 2 n
      have hM : 0 < M := by positivity
      have hdiv : n * T / M = m * T / M := by
        simpa only [M, ← he.1] using he.2
      have hnpos : 0 < n := (by decide : 0 < 4).trans_le (mem_Icc.mp (mem_filter.mp hn).1).1
      have hnM : M ≤ n := (log_two_bounds hnpos).1
      have hmM : m < M * 2 := by
        have hmpos : 0 < m := Nat.zero_lt_of_lt hnm
        simpa only [M, pow_succ, ← he.1] using (log_two_bounds hmpos).2
      have htwo : m ≤ 2 * n := by omega
      exact (not_lt_of_ge (hnM.trans (exception_gap hp hodd hε hK hn hm hnm htwo
        (Nat.le_of_not_gt hsmall')))) (quotient_separates hM hdiv)
    intro n hn m hm he
    rcases lt_trichotomy n m with h | h | h
    · exact False.elim (hsep n m hn hm h he)
    · exact h
    · exact False.elim (hsep m n hm hn h he.symm)

/-- The set of indices with a linear split-prime valuation excess has logarithmic-square size. -/
theorem sparseExcess (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
      (((Finset.Icc 4 N).filter fun n : ℕ =>
        (n : ℝ) / ((p : ℝ) - 1) + ε * n ≤
          (padicValInt p (intervalProduct 0 n).im : ℝ)).card : ℝ) ≤
        C * (Real.log ((N : ℝ) + 1)) ^ 2 := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
  have hK' : 4 ≤ ε * (K : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hK |>.le
  have hKpos : 0 < (K : ℝ) := by
    exact lt_trans (by positivity : 0 < 4 / ε) hK
  have hpodd : 2 < p := by have := hp.two_le; omega
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨12 * K / (Real.log 2) ^ 2, by positivity, ?_⟩
  intro N hN
  let L := Nat.log 2 (N + 1) + 1
  let u := Real.log ((N : ℝ) + 1)
  have h2u : Real.log (2 : ℝ) ≤ u :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N + 1))
  have hu : 0 < u := hlog2.trans_le h2u
  have hV : (2 : ℝ) ^ Nat.log 2 (N + 1) ≤ (N : ℝ) + 1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero N)
  have hL₀ := Real.log_le_log (by positivity) hV
  rw [Real.log_pow] at hL₀
  have hL : (L : ℝ) ≤ 2 * u / Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    have hcast : (L : ℝ) = (Nat.log 2 (N + 1) : ℝ) + 1 := by
      simp only [L, Nat.cast_add, Nat.cast_one]
    rw [hcast, add_mul, one_mul]
    linarith
  have hL' : (L : ℝ) + 1 ≤ 3 * u / Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    have h := (le_div_iff₀ hlog2).mp hL
    rw [add_mul, one_mul]
    linarith
  have hcount : ((exceptional p ε N).card : ℝ) ≤ ((L : ℝ) + 1) * (2 * ((K : ℝ) * L)) := by
    exact_mod_cast card_exceptional_le hp hpodd hε hK'
  change ((exceptional p ε N).card : ℝ) ≤ _
  exact hcount.trans (calc
    _ ≤ (3 * u / Real.log 2) * (2 * ((K : ℝ) * (2 * u / Real.log 2))) := by gcongr
    _ = _ := by ring)

end D5.S3.Arith.ShortIntervals.BalaA105751Sparsity
