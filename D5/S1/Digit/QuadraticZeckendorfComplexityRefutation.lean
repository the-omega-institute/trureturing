/- GID: D5/S1/Digit/QuadraticZeckendorfComplexityRefutation
   generality: I
   mirror-B: none(waiver:external-named-problem-resolution)
   mirror-E: none(waiver:algebraically-proved)
   anchors: [mathlib/module/Mathlib.Data.Nat.Fib.Zeckendorf]
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Digit/QuadraticZeckendorfComplexityRefutation.claim; result=D5/S1/Digit/QuadraticZeckendorfComplexityRefutation.result; claim=D5/S1/Digit/QuadraticZeckendorfComplexityRefutation.claim
   digest: Indeed the square subsequence has maximum order complexity bounded below at exponent one third. -/

import D5.S1.Scale.LucasDoubling
import D5.S1.Scale.FibLucasDouble
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Digit.QuadraticZeckendorfComplexityRefutation

open Nat List Real
open D5.S1.Scale (goldenLucas golden_lucas_succ_eq_fib_add_fib
  golden_lucas_two_mul golden_fib_two_mul_eq_fib_mul_lucas)
open scoped goldenRatio
local notation "Φ" => Real.goldenRatio

/-- The natural Lucas numbers, with initial values 2 and 1. -/
def lucas (n : ℕ) : ℕ := (goldenLucas n).toNat

private theorem lucas_succ (n : ℕ) : lucas (n + 1) = fib n + fib (n + 2) := by
  rw [lucas, golden_lucas_succ_eq_fib_add_fib, ← Int.natCast_add, Int.toNat_natCast]

private theorem lucas_zero : lucas 0 = 2 := rfl

private theorem cast_lucas_int (n : ℕ) : (lucas n : ℤ) = goldenLucas n := by
  cases n with
  | zero => rfl
  | succ n => rw [lucas_succ, golden_lucas_succ_eq_fib_add_fib, Nat.cast_add]

private theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas n + lucas (n + 1) := by
  cases n with
  | zero => decide
  | succ n =>
    change lucas ((n + 2) + 1) = lucas (n + 1) + lucas ((n + 1) + 1)
    simp only [lucas_succ]
    have h₁ := fib_add_two (n := n)
    have h₂ := fib_add_two (n := n+2)
    change fib (n+4) = fib (n+2) + fib (n+3) at h₂
    change fib (n+2) + fib (n+4) = fib n + fib (n+2) + (fib (n+1) + fib (n+3))
    omega

private theorem lucas_binet (n : ℕ) : (lucas n : ℝ) = Φ ^ n + ψ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas_zero]
  | one =>
    change (lucas (0+1) : ℝ) = Φ ^ 1 + ψ ^ 1
    rw [lucas_succ]
    norm_num
  | more n ih₀ ih₁ =>
    rw [lucas_add_two, Nat.cast_add, ih₀, ih₁, pow_succ _ (n+1), pow_succ _ (n+1)]
    simp only [pow_succ Φ n, pow_succ ψ n]
    linear_combination -(Φ ^ n) * goldenRatio_sq - (ψ ^ n) * goldenConj_sq

private theorem lucas_square (n : ℕ) (hn : Even n) : lucas n ^ 2 = lucas (2*n) + 2 := by
  have h := golden_lucas_two_mul n
  rw [hn.neg_one_pow, ← cast_lucas_int, ← cast_lucas_int] at h
  exact_mod_cast (show ((lucas n : ℤ) ^ 2) = (lucas (2*n) : ℤ) + 2 by linarith)

private theorem fib_double (n : ℕ) : fib (2*n) = fib n * lucas n := by
  exact_mod_cast (show (fib (2*n) : ℤ) = (fib n : ℤ) * (lucas n : ℤ) by
    rw [cast_lucas_int, golden_fib_two_mul_eq_fib_mul_lucas])

private theorem lucas_mul_even (a d : ℕ) (ha : Even a) :
    lucas (d+a) * lucas a = lucas (d+a+a) + lucas d := by
  have h : Φ ^ a * ψ ^ a = 1 := by rw [← mul_pow, goldenRatio_mul_goldenConj, ha.neg_one_pow]
  have he : ((lucas (d+a) : ℝ) * lucas a) = (lucas (d+a+a) : ℝ) + lucas d := by
    simp only [lucas_binet, pow_add]
    linear_combination (Φ ^ d + ψ ^ d) * h
  exact_mod_cast he

private theorem fib_mul_lucas_even (a d : ℕ) (ha : Even a) :
    fib a * lucas (d+a) + fib d = fib (d+a+a) := by
  have h : Φ ^ a * ψ ^ a = 1 := by rw [← mul_pow, goldenRatio_mul_goldenConj, ha.neg_one_pow]
  have hr : (√(5:ℝ)) ≠ 0 := by positivity
  have he : ((fib a : ℝ) * lucas (d+a)) + fib d = (fib (d+a+a) : ℝ) := by
    simp only [lucas_binet, coe_fib_eq, pow_add]
    apply (mul_right_inj' hr).mp
    field_simp
    linear_combination (ψ ^ d - Φ ^ d) * h
  exact_mod_cast he

private theorem two_fib (n : ℕ) : 2 * fib (n+2) = fib (n+3) + fib n := by
  rw [fib_add_two (n := n+1), fib_add_two (n := n)]
  omega

private theorem two_lucas (n : ℕ) :
    2 * lucas (n+3) = fib (n+6) + fib n := by
  rw [show n+3 = (n+2)+1 by omega, lucas_succ, Nat.mul_add, two_fib, two_fib (n := n+2)]
  change fib (n+3) + fib n + (fib (n+5) + fib (n+2)) = fib (n+6) + fib n
  have h₁ : fib (n+4) = fib (n+2) + fib (n+3) := fib_add_two
  have h₂ : fib (n+6) = fib (n+4) + fib (n+5) := fib_add_two
  omega

private def fibSum (l : List ℕ) (t : ℕ) : ℕ :=
  (l.map fun i => fib (i+t)).sum

private theorem fibSum_zero (l : List ℕ) : fibSum l 0 = (l.map fib).sum := by
  simp [fibSum]

private theorem fibSum_step (l : List ℕ) (t : ℕ) :
    fibSum l (t+2) = fibSum l t + fibSum l (t+1) := by
  induction l with
  | nil => simp [fibSum]
  | cons i l ih =>
    simp only [fibSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [← Nat.add_assoc i t 2, fib_add_two, ih]
    rw [Nat.add_assoc i t 1]
    omega

private theorem rep_iff {l : List ℕ} :
    l.IsZeckendorfRep ↔ (∀ i ∈ l, 2 ≤ i) ∧ l.Pairwise (fun i j => j+2 ≤ i) := by
  let _ : IsTrans ℕ (fun i j => j+2 ≤ i) := ⟨fun _ _ _ h₁ h₂ => by omega⟩
  simp only [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append,
    List.pairwise_singleton, List.mem_singleton, forall_eq, zero_add]
  tauto

private theorem rep_shift {l : List ℕ} (h : l.IsZeckendorfRep) (t : ℕ) :
    (l.map (· + t)).IsZeckendorfRep := by
  obtain ⟨hmin, hpair⟩ := rep_iff.mp h
  apply rep_iff.mpr
  constructor
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have := hmin i hi
    omega
  · rw [List.pairwise_map]
    exact hpair.imp (fun h => by omega)

private theorem rep_append {l r : List ℕ} (hl : l.IsZeckendorfRep) (hr : r.IsZeckendorfRep)
    (gap : ∀ i ∈ l, ∀ j ∈ r, j+2 ≤ i) : (l ++ r).IsZeckendorfRep := by
  rw [rep_iff] at hl hr ⊢
  refine ⟨?_, List.pairwise_append.mpr ⟨hl.2, hr.2, gap⟩⟩
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact hl.1 _ h
  · exact hr.1 _ h

private theorem mem_zeck_lt {n a i : ℕ} (hn : n < fib a) (hi : i ∈ n.zeckendorf) :
    i < a := by
  have hs : fib i ≤ (n.zeckendorf.map fib).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hi)
  rw [Nat.sum_zeckendorf_fib] at hs
  by_contra! h
  exact (not_le_of_gt hn) ((fib_mono h).trans hs)

private theorem geom_sum_lt {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (l : List ℕ) (d : ℕ) (hd : ∀ i ∈ l, d ≤ i)
    (hl : l.Pairwise (fun i j => i+2 ≤ j)) :
    (l.map (q ^ ·)).sum < q ^ d / (1-q^2) := by
  have hden : 0 < 1 - q^2 := by nlinarith
  induction l generalizing d with
  | nil => simp only [List.map_nil, List.sum_nil]; positivity
  | cons i l ih =>
    obtain ⟨ht, hl⟩ := List.pairwise_cons.mp hl
    have hi : d ≤ i := hd _ (by simp)
    have ht' := ih (i+2) ht hl
    simp only [List.map_cons, List.sum_cons]
    calc
      _ < q^i + q^(i+2)/(1-q^2) := add_lt_add_right ht' _
      _ = q^i/(1-q^2) := by
        rw [pow_add]
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one hq.le hq1.le hi) hden.le

private theorem pow_sum_bounds {l : List ℕ} (hl : l.IsZeckendorfRep) :
    -(-ψ)^2 < (l.map (ψ ^ ·)).sum ∧ (l.map (ψ ^ ·)).sum < -ψ := by
  let q : ℝ := -ψ
  have hq : 0 < q := neg_pos.mpr goldenConj_neg
  have hq1 : q < 1 := by dsimp [q]; linarith [neg_one_lt_goldenConj]
  have hden : 1 - q^2 = q := by dsimp [q]; nlinarith [goldenConj_sq]
  let r := l.reverse
  obtain ⟨hmin, hp⟩ := rep_iff.mp hl
  have hr : ∀ i ∈ r, 2 ≤ i := fun i hi => hmin i (List.mem_reverse.mp hi)
  have hpair : r.Pairwise (fun i j => i+2 ≤ j) := List.pairwise_reverse.mpr hp
  have hcompare : ∀ xs : List ℕ,
      -(xs.map (q ^ ·)).sum ≤ (xs.map (ψ ^ ·)).sum ∧
        (xs.map (ψ ^ ·)).sum ≤ (xs.map (q ^ ·)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hi : |ψ ^ i| = q ^ i := by rw [abs_pow, abs_of_neg goldenConj_neg]
      have hi₁ := neg_abs_le (ψ^i)
      have hi₂ := le_abs_self (ψ^i)
      rw [hi] at hi₁ hi₂
      constructor <;> linarith [ih.1, ih.2]
  have hupper := geom_sum_lt hq hq1 r 2 hr hpair
  rw [hden, pow_succ, mul_div_cancel_right₀ _ hq.ne'] at hupper
  rw [pow_one] at hupper
  have hsum : (r.map (ψ ^ ·)).sum = (l.map (ψ ^ ·)).sum := by
    simp [r, List.map_reverse]
  rw [← hsum]
  refine ⟨?_, (hcompare r).2.trans_lt hupper⟩
  have hlower : ∀ xs : List ℕ, xs.Pairwise (fun i j => i+2 ≤ j) →
      (∀ i ∈ xs, 3 ≤ i) → -(q^2) < (xs.map (ψ ^ ·)).sum := by
    intro xs hx hmin
    have ht := geom_sum_lt hq hq1 xs 3 hmin hx
    rw [hden, pow_succ, mul_div_cancel_right₀ _ hq.ne'] at ht
    linarith [(hcompare xs).1]
  by_cases ht : 2 ∈ r
  · cases hr' : r with
    | nil => simp [hr'] at ht
    | cons i xs =>
      rw [hr', List.pairwise_cons] at hpair
      have hi := hr i (by simp [hr'])
      have hi2 : i = 2 := by
        rw [hr', List.mem_cons] at ht
        rcases ht with h | h
        · exact h.symm
        · have := hpair.1 _ h
          omega
      subst i
      simp only [List.map_cons, List.sum_cons]
      have hx := hlower xs hpair.2 (fun j hj => by have := hpair.1 _ hj; omega)
      nlinarith [sq_nonneg ψ]
  · exact hlower r hpair (fun i hi => by have := hr i hi; by_contra! h; exact ht (by rwa [show i = 2 by omega] at hi))

private theorem fibSum_error (l : List ℕ) :
    (fibSum l 1 : ℝ) - Φ * (fibSum l 0 : ℝ) = (l.map (ψ ^ ·)).sum := by
  induction l with
  | nil => simp [fibSum]
  | cons i l ih =>
    simp only [fibSum, List.map_cons, List.sum_cons, Nat.cast_add, add_zero] at ih ⊢
    linarith [fib_succ_sub_goldenRatio_mul_fib i]

private theorem lucas_error (n : ℕ) :
    (lucas (n+1) : ℝ) - Φ * (lucas n : ℝ) = -√5 * ψ ^ n := by
  simp only [lucas_binet, pow_succ]
  rw [← goldenRatio_sub_goldenConj]
  ring

/-- The relative digit expansion of a Lucas multiple with an even cutoff.
The list of digits at center a+3 translates to every greater center.
This is the support and translation assertion needed from Stoll, Proposition 2.5. -/
private theorem lucas_multiple_shift {a m : ℕ} (ha : Even a) (hm : m ≤ fib (a+2)) :
    let l := (m * lucas (a+3)).zeckendorf
    (∀ i ∈ l, i ≤ 2*a+4) ∧
    ∀ t : ℕ, (m * lucas (a+3+t)).zeckendorf = l.map (· + t) := by
  dsimp only
  let k := a+3
  let l := (m * lucas k).zeckendorf
  have hl : l.IsZeckendorfRep := Nat.isZeckendorfRep_zeckendorf _
  have hbase : fibSum l 0 = m * lucas k := by rw [fibSum_zero, Nat.sum_zeckendorf_fib]
  have hcap : Even (a+2) := ha.add (by decide)
  constructor
  · intro i hi
    have he := fib_mul_lucas_even (a+2) 1 hcap
    rw [show 1+(a+2) = k by dsimp [k]; omega,
      show k+(a+2) = 2*a+5 by dsimp [k]; omega, fib_one] at he
    have hn : m * lucas k < fib (2*a+5) := by
      have := Nat.mul_le_mul_right (lucas k) hm
      omega
    have := mem_zeck_lt hn hi
    omega
  have hnext : fibSum l 1 = m * lucas (k+1) := by
    let q : ℝ := -ψ
    have hq : 0 < q := neg_pos.mpr goldenConj_neg
    have hq1 : q < 1 := by dsimp [q]; linarith [neg_one_lt_goldenConj]
    have heven : ψ ^ (a+2) = q ^ (a+2) := by
      dsimp [q]
      rw [hcap.neg_pow]
    have hodd : ψ ^ k = -(q^k) := by
      change ψ ^ ((a+2)+1) = -(q^((a+2)+1))
      rw [pow_succ ψ (a+2), pow_succ q (a+2), heven]
      dsimp [q]
      ring
    have hqΦ : Φ * q = 1 := by dsimp [q]; rw [mul_neg, goldenRatio_mul_goldenConj]; norm_num
    have hf : (m : ℝ) * √5 ≤ Φ^(a+2) := by
      have hb := coe_fib_eq (a+2)
      have hcast : (m : ℝ) ≤ fib (a+2) := by exact_mod_cast hm
      rw [heven, eq_div_iff (by positivity)] at hb
      nlinarith [mul_le_mul_of_nonneg_right hcast (show 0 ≤ √(5:ℝ) by positivity),
        pow_nonneg hq.le (a+2)]
    have hsmall : (m : ℝ) * √5 * q^k ≤ q := by
      calc
        _ ≤ Φ^(a+2) * q^k := mul_le_mul_of_nonneg_right hf (pow_nonneg hq.le _)
        _ = q := by
          change Φ^(a+2) * q^((a+2)+1) = q
          rw [pow_succ q (a+2), ← mul_assoc, ← mul_pow, hqΦ, one_pow, one_mul]
    have hnonneg : 0 ≤ (m : ℝ) * √5 * q^k := by positivity
    have hd := fibSum_error l
    rw [hbase, Nat.cast_mul] at hd
    have hdiff : (fibSum l 1 : ℝ) - (m * lucas (k+1) : ℕ) =
        (l.map (ψ ^ ·)).sum - (m : ℝ) * √5 * q^k := by
      have hx := lucas_error k
      rw [hodd] at hx
      push_cast
      linear_combination hd - (m : ℝ) * hx
    have ⟨hlo, hhi⟩ := pow_sum_bounds hl
    have hsum : q^2 + q = 1 := by dsimp [q]; nlinarith [goldenConj_sq]
    have hlow : -1 < (fibSum l 1 : ℝ) - (m * lucas (k+1) : ℕ) := by
      change -(q^2) < _ at hlo
      linarith
    have hhigh : (fibSum l 1 : ℝ) - (m * lucas (k+1) : ℕ) < 1 := by linarith
    have hv₁ : fibSum l 1 < m * lucas (k+1) + 1 := by exact_mod_cast (by linarith : (fibSum l 1 : ℝ) < (m * lucas (k+1) : ℕ) + 1)
    have hv₂ : m * lucas (k+1) < fibSum l 1 + 1 := by exact_mod_cast (by linarith : ((m * lucas (k+1) : ℕ) : ℝ) < (fibSum l 1 : ℝ) + 1)
    omega
  have hall : ∀ t, fibSum l t = m * lucas (k+t) := by
    intro t
    induction t using Nat.twoStepInduction with
    | zero => simpa using hbase
    | one => exact hnext
    | more t ih₀ ih₁ =>
      rw [fibSum_step, ih₀, ih₁, ← Nat.add_assoc k t 1, ← Nat.add_assoc k t 2,
        lucas_add_two, Nat.mul_add]
  intro t
  rw [← hall t]
  unfold fibSum
  simpa only [List.map_map, Function.comp_def] using Nat.zeckendorf_sum_fib (rep_shift hl t)


/-- The Zeckendorf digit sum, reduced in the field of two elements. -/
def squareBit (n : ℕ) : ZMod 2 := (Nat.zeckendorf (n^2)).length

private theorem lucas_as_fibs {n : ℕ} (hn : 0 < n) :
    lucas n = fib (n-1) + fib (n+1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa using lucas_succ i

private theorem fib_lt_lucas {a : ℕ} (ha : 2 ≤ a) : fib a < lucas a := by
  rw [lucas_as_fibs (by omega)]
  have h₁ := fib_mono (show a ≤ a+1 by omega)
  have h₂ := fib_pos.mpr (show 0 < a-1 by omega)
  omega

private theorem square_count {a c h : ℕ} (ha : Even a) (hc : Even c)
    (ha8 : 8 ≤ a) (hcmin : 3*a+2 ≤ c) (hh : h < fib a) :
    (Nat.zeckendorf ((lucas c+h)^2)).length =
      2 + (Nat.zeckendorf (2*h*lucas (a+3))).length + (Nat.zeckendorf (h^2+2)).length := by
  have hf21 : 21 ≤ fib a := fib_mono ha8
  have hlow : h^2+2 < fib (2*a) := by
    have hpow : (h+1)^2 ≤ (fib a)^2 := Nat.pow_le_pow_left (show h+1 ≤ fib a by omega) 2
    have h₂ : (fib a)^2 < fib a * lucas a := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left (fib_lt_lucas (by omega)) (by omega)
    rw [fib_double]
    by_cases hzero : h = 0
    · subst h
      have hF : 2 < fib a ^ 2 := by nlinarith
      simpa using hF.trans h₂
    · nlinarith
  have hmul : 2*h ≤ fib (a+2) := by
    rw [fib_add_two]
    have := fib_mono (show a ≤ a+1 by omega)
    omega
  obtain ⟨hbound, hshift⟩ := lucas_multiple_shift ha hmul
  let t := c-(a+3)
  have htc : a+3+t = c := by dsimp [t]; omega
  let low := (h^2+2).zeckendorf
  let mid := (2*h*lucas (a+3)).zeckendorf.map (· + t)
  let high := [2*c+1, 2*c-1]
  have hm : (2*h*lucas c).zeckendorf = mid := by rw [← htc, hshift]
  have hlowRep : low.IsZeckendorfRep := Nat.isZeckendorfRep_zeckendorf _
  have hmidRep : mid.IsZeckendorfRep := hm ▸ Nat.isZeckendorfRep_zeckendorf _
  have hhiRep : high.IsZeckendorfRep := by
    simp [high, rep_iff]
    omega
  have hmid_lo : ∀ i ∈ mid, 2*a+1 ≤ i := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have := (rep_iff.mp (Nat.isZeckendorfRep_zeckendorf (2*h*lucas (a+3)))).1 _ hi
    omega
  have hmid_hi : ∀ i ∈ mid, i ≤ c+a+1 := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have := hbound _ hi
    omega
  have hhigh : ∀ i ∈ high, 2*c-1 ≤ i := by
    simp [high]
    omega
  have hlow' : ∀ i ∈ low, i < 2*a := fun _ hi => mem_zeck_lt hlow hi
  have hrep : (high ++ (mid ++ low)).IsZeckendorfRep := by
    apply rep_append hhiRep (rep_append hmidRep hlowRep ?_)
    · intro i hi j hj
      have := hhigh i hi
      rcases List.mem_append.mp hj with hj | hj
      · have := hmid_hi _ hj
        omega
      · have := hlow' _ hj
        omega
    · intro i hi j hj
      have := hmid_lo _ hi
      have := hlow' _ hj
      omega
  have hsum : ((high ++ (mid ++ low)).map fib).sum = (lucas c+h)^2 := by
    simp only [List.map_append, List.sum_append, ← hm, Nat.sum_zeckendorf_fib, high,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hl := lucas_as_fibs (show 0 < 2*c by omega)
    rw [show low = (h^2+2).zeckendorf by rfl, Nat.sum_zeckendorf_fib]
    nlinarith [lucas_square c hc]
  rw [← hsum, Nat.zeckendorf_sum_fib hrep]
  simp only [List.length_append, high, mid, low, List.length_cons, List.length_nil, List.length_map]
  omega

private theorem square_agreement {a h : ℕ} (ha : Even a) (ha8 : 8 ≤ a)
    (hh : h < fib a) : squareBit (lucas (3*a+2)+h) = squareBit (lucas (3*a+6)+h) := by
  have h₀ : Even (3*a+2) := (ha.mul_left 3).add (by decide)
  have h₁ : Even (3*a+6) := (ha.mul_left 3).add (by decide)
  simp only [squareBit, square_count ha h₀ ha8 (by omega) hh,
    square_count ha h₁ ha8 (by omega) hh]

private theorem two_lucas_at {b : ℕ} (hb : 3 ≤ b) :
    2 * lucas b = fib (b+3) + fib (b-3) := by
  have h := two_lucas (b-3)
  rwa [show b-3+3 = b by omega, show b-3+6 = b+3 by omega] at h

private theorem square_at_lucas_offset {a c : ℕ} (ha : Even a) (hc : Even c) (hac : a ≤ c) :
    (lucas c+lucas a)^2 =
      4 + lucas (2*a) + 2*lucas (c-a) + 2*lucas (c+a) + lucas (2*c) := by
  have h := lucas_mul_even a (c-a) ha
  rw [show c-a+a = c by omega] at h
  nlinarith [lucas_square a ha, lucas_square c hc]

private theorem discrepancy_first {a : ℕ} (ha : Even a) (ha8 : 8 ≤ a) :
    (Nat.zeckendorf ((lucas (3*a+2)+lucas a)^2)).length = 9 := by
  have hc : Even (3*a+2) := (ha.mul_left 3).add (by decide)
  let digits := [6*a+5, 6*a+3, 4*a+5, 4*a-1, 2*a+5, 2*a+2, 2*a-3, 4, 2]
  have hrep : digits.IsZeckendorfRep := by
    simp [digits, rep_iff]
    omega
  have hsum : (digits.map fib).sum = (lucas (3*a+2)+lucas a)^2 := by
    rw [square_at_lucas_offset ha hc (by omega),
      show 3*a+2-a = 2*a+2 by omega, show 3*a+2+a = 4*a+2 by omega,
      show 2*(3*a+2) = 6*a+4 by omega, two_lucas_at (show 3 ≤ 2*a+2 by omega),
      two_lucas_at (show 3 ≤ 4*a+2 by omega),
      lucas_as_fibs (show 0 < 2*a by omega), lucas_succ (6*a+3)]
    rw [show 2*a+2-3 = 2*a-1 by omega, show 4*a+2-3 = 4*a-1 by omega]
    have hd := two_fib (2*a-3)
    rw [show 2*a-3+2 = 2*a-1 by omega, show 2*a-3+3 = 2*a by omega] at hd
    have hf := fib_add_two (n := 2*a)
    simp only [digits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [Nat.add_assoc]
    omega
  rw [← hsum, Nat.zeckendorf_sum_fib hrep]
  rfl

private theorem discrepancy_second {a : ℕ} (ha : Even a) (ha8 : 8 ≤ a) :
    (Nat.zeckendorf ((lucas (3*a+6)+lucas a)^2)).length = 10 := by
  have hc : Even (3*a+6) := (ha.mul_left 3).add (by decide)
  let digits := [6*a+13, 6*a+11, 4*a+9, 4*a+3, 2*a+9, 2*a+3, 2*a+1, 2*a-1, 4, 2]
  have hrep : digits.IsZeckendorfRep := by
    simp [digits, rep_iff]
    omega
  have hsum : (digits.map fib).sum = (lucas (3*a+6)+lucas a)^2 := by
    rw [square_at_lucas_offset ha hc (by omega),
      show 3*a+6-a = 2*a+6 by omega, show 3*a+6+a = 4*a+6 by omega,
      show 2*(3*a+6) = 6*a+12 by omega, two_lucas_at (show 3 ≤ 2*a+6 by omega),
      two_lucas_at (show 3 ≤ 4*a+6 by omega),
      lucas_as_fibs (show 0 < 2*a by omega), lucas_succ (6*a+11)]
    rw [show 2*a+6-3 = 2*a+3 by omega, show 4*a+6-3 = 4*a+3 by omega]
    simp only [digits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [Nat.add_assoc]
    omega
  rw [← hsum, Nat.zeckendorf_sum_fib hrep]
  rfl

private theorem square_disagreement {a : ℕ} (ha : Even a) (ha8 : 8 ≤ a) :
    squareBit (lucas (3*a+2)+lucas a) ≠ squareBit (lucas (3*a+6)+lucas a) := by
  simp only [squareBit, discrepancy_first ha ha8, discrepancy_second ha ha8]
  decide


/-- The feedback polynomial must reproduce each successor inside the prefix. -/
def Fits (s : ℕ → ZMod 2) (N m : ℕ) : Prop :=
  ∃ p : MvPolynomial (Fin m) (ZMod 2),
    ∀ i : ℕ, i+m < N → s (i+m) = MvPolynomial.eval (fun j => s (i+j.val)) p

private theorem fits_exists (s : ℕ → ZMod 2) (N : ℕ) :
    ∃ m, 0 < m ∧ Fits s N m :=
  ⟨N+1, by omega, 0, fun i hi => by omega⟩

private noncomputable def leastFits (s : ℕ → ZMod 2) (N : ℕ) : ℕ := by
  classical
  exact Nat.find (fits_exists s N)

/-- Jamet–Popoli–Stoll maximum order complexity, Definition 1.
The paper's domain is N ≥ 2. At smaller arguments this is extended by zero. -/
noncomputable def complexity (s : ℕ → ZMod 2) (N : ℕ) : ℕ := by
  classical
  exact if N < 2 then 0
    else if ∀ i < N-1, s i = s 0 then
      if s (N-1) = s 0 then 0 else N-1
    else leastFits s N

private theorem squareBit_zero : squareBit 0 = 0 := by
  simp [squareBit]
private theorem squareBit_one : squareBit 1 = 1 := by
  have h : Nat.zeckendorf 1 = [2] := by
    exact Nat.zeckendorf_sum_fib (by simp [rep_iff] : ([2] : List ℕ).IsZeckendorfRep)
  simp only [squareBit, one_pow, h, List.length_cons, List.length_nil, zero_add, Nat.cast_one]

private theorem complexity_square_eq {N : ℕ} (hN : 3 ≤ N) :
    complexity squareBit N = leastFits squareBit N := by
  unfold complexity
  rw [ite_eq_right (by omega), ite_eq_right]
  intro h
  have he := h 1 (by omega)
  rw [squareBit_one, squareBit_zero] at he
  exact one_ne_zero he

private theorem square_complexity_mono {N M : ℕ} (hN : 3 ≤ N) (hNM : N ≤ M) :
    complexity squareBit N ≤ complexity squareBit M := by
  classical
  rw [complexity_square_eq hN, complexity_square_eq (hN.trans hNM)]
  unfold leastFits
  obtain ⟨hm, p, hp⟩ := Nat.find_spec (fits_exists squareBit M)
  apply Nat.find_min' (fits_exists squareBit N)
  exact ⟨hm, p, fun i hi => hp i (hi.trans_le hNM)⟩

private theorem special_factor_lower {N i j r : ℕ} (hN : 3 ≤ N)
    (hi : i+r < N) (hj : j+r < N)
    (heq : ∀ h < r, squareBit (i+h) = squareBit (j+h))
    (hne : squareBit (i+r) ≠ squareBit (j+r)) :
    r < complexity squareBit N := by
  classical
  rw [complexity_square_eq hN]
  unfold leastFits
  let m := Nat.find (fits_exists squareBit N)
  obtain ⟨_, p, hp⟩ := Nat.find_spec (fits_exists squareBit N)
  change ∀ x : ℕ, x+m < N →
    squareBit (x+m) = MvPolynomial.eval (fun t => squareBit (x+t.val)) p at hp
  change r < m
  by_contra! hmr
  have hiver : i+(r-m)+m = i+r := by omega
  have hjver : j+(r-m)+m = j+r := by omega
  have heval : (fun t : Fin m => squareBit (i+(r-m)+t.val)) =
      (fun t : Fin m => squareBit (j+(r-m)+t.val)) := by
    funext t
    have ht := t.isLt
    simpa only [Nat.add_assoc] using heq (r-m+t.val) (by omega)
  have hil := hp (i+(r-m)) (by omega)
  have hjl := hp (j+(r-m)) (by omega)
  rw [hiver, heval, ← hjl, hjver] at hil
  exact hne hil

/-- Prefix ending just after the comparison at offset L_a. -/
def prefixLength (a : ℕ) : ℕ := lucas (3*a+6) + lucas a + 1

private theorem fib_le_lucas {a : ℕ} (ha : 1 ≤ a) : fib a ≤ lucas a := by
  rw [lucas_as_fibs (by omega)]
  exact (fib_mono (show a ≤ a+1 by omega)).trans (Nat.le_add_left _ _)

private theorem lucas_index_le {a : ℕ} (ha : 5 ≤ a) : a ≤ lucas a :=
  (Nat.le_fib_self ha).trans (fib_le_lucas (by omega))

private theorem lucas_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : lucas a ≤ lucas b := by
  rw [lucas_as_fibs (by omega : 0 < a), lucas_as_fibs (by omega : 0 < b)]
  exact Nat.add_le_add (fib_mono (by omega)) (fib_mono (by omega))

private theorem prefix_lower {a : ℕ} (ha : Even a) (ha8 : 8 ≤ a) :
    fib a < complexity squareBit (prefixLength a) := by
  let i := lucas (3*a+2)
  let j := lucas (3*a+6)
  have hbase : ∃ h, squareBit (i+h) ≠ squareBit (j+h) :=
    ⟨lucas a, square_disagreement ha ha8⟩
  let r := Nat.find hbase
  have hr₁ : r ≤ lucas a := Nat.find_min' hbase (square_disagreement ha ha8)
  have hr₂ : fib a ≤ r := by
    by_contra! h
    exact (Nat.find_spec hbase) (square_agreement ha ha8 h)
  have hij : i ≤ j := lucas_mono (by omega) (by omega)
  have hj := lucas_index_le (a := 3*a+6) (by omega)
  have hprefix : 3 ≤ prefixLength a := by unfold prefixLength; omega
  apply hr₂.trans_lt
  apply special_factor_lower hprefix (i := i) (j := j)
  · unfold prefixLength
    change i+r < j+lucas a+1
    omega
  · unfold prefixLength
    change j+r < j+lucas a+1
    omega
  · intro h hh
    exact not_ne_iff.mp (Nat.find_min hbase hh)
  · exact Nat.find_spec hbase

private theorem phi_fib_lower (n : ℕ) : Φ^n ≤ (fib (n+2) : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num [Nat.fib]; exact goldenRatio_lt_two.le
  | more n ih₀ ih₁ =>
    have hf : fib (n+2+2) = fib (n+2) + fib (n+1+2) := fib_add_two (n := n+2)
    rw [hf, Nat.cast_add, pow_add, goldenRatio_sq, mul_add, ← pow_succ, mul_one]
    linarith

private theorem lucas_phi_upper (n : ℕ) : (lucas n : ℝ) ≤ 2*Φ^n := by
  have h : |ψ| ≤ Φ := by rw [abs_of_neg goldenConj_neg]; linarith [goldenRatio_add_goldenConj]
  rw [lucas_binet]
  have hp : ψ^n ≤ Φ^n := (le_abs_self (ψ^n)).trans (by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg ψ) h n)
  linarith

private theorem prefix_growth (a : ℕ) : (prefixLength (a+2) : ℝ) ≤ 5*Φ^(3*a+12) := by
  have h₁ := lucas_phi_upper (3*(a+2)+6)
  have h₂ := lucas_phi_upper (a+2)
  rw [show 3*(a+2)+6 = 3*a+12 by omega] at h₁
  have h₃ : Φ^(a+2) ≤ Φ^(3*a+12) := pow_le_pow_right₀ one_lt_goldenRatio.le (by omega)
  have h₄ : 1 ≤ Φ^(3*a+12) := one_le_pow₀ one_lt_goldenRatio.le
  simp only [prefixLength, Nat.cast_add, Nat.cast_one,
    show 3*(a+2)+6 = 3*a+12 by omega]
  linarith

private theorem find_prefix {N : ℕ} (hN : prefixLength 8 ≤ N) :
    ∃ a, Even a ∧ 8 ≤ a ∧ prefixLength a ≤ N ∧ N < prefixLength (a+2) := by
  have h : ∃ b, N < prefixLength (8+2*b) := by
    refine ⟨N, ?_⟩
    have hx := lucas_index_le (a := 3*(8+2*N)+6) (by omega)
    unfold prefixLength
    omega
  have hb : Nat.find h ≠ 0 := by
    intro hz
    have ht := Nat.find_spec h
    rw [hz] at ht
    exact (not_lt_of_ge hN) ht
  obtain ⟨b, he⟩ := Nat.exists_eq_succ_of_ne_zero hb
  refine ⟨8+2*b, (by exact (show Even (8:ℕ) by decide).add (even_two_mul b)),
    by omega, ?_, ?_⟩
  · apply le_of_not_gt
    exact Nat.find_min h (by omega : b < Nat.find h)
  · have ht := Nat.find_spec h
    rw [he, show 8+2*(b+1) = 8+2*b+2 by omega] at ht
    exact ht

/-- Every sufficiently long square-subsequence prefix has a lower bound of order N^(1/3). -/
theorem square_complexity_lower {N : ℕ} (hN : prefixLength 8 ≤ N) :
    (N : ℝ) ^ (1/3 : ℝ) / ((5 : ℝ) ^ (1/3 : ℝ) * Φ^6) <
      (complexity squareBit N : ℝ) := by
  obtain ⟨a, ha, ha8, hlo, hhi⟩ := find_prefix hN
  have hx := lucas_index_le (a := 3*a+6) (by omega)
  have hp : 3 ≤ prefixLength a := by unfold prefixLength; omega
  have hM := (prefix_lower ha ha8).trans_le (square_complexity_mono hp hlo)
  have hM' : (fib a : ℝ) < (complexity squareBit N : ℝ) := by exact_mod_cast hM
  have hpow := phi_fib_lower (a-2)
  rw [show a-2+2 = a by omega] at hpow
  have hcast : (N : ℝ) < (prefixLength (a+2) : ℝ) := by exact_mod_cast hhi
  have hroot := Real.rpow_lt_rpow (by positivity : 0 ≤ (N : ℝ))
    (hcast.trans_le (prefix_growth a)) (by norm_num : (0:ℝ) < 1/3)
  rw [Real.mul_rpow (by positivity : 0 ≤ (5 : ℝ)) (by positivity),
    show 3*a+12 = (a+4)*3 by omega, pow_mul, ← Real.rpow_natCast _ 3,
    ← Real.rpow_mul (by positivity)] at hroot
  norm_num at hroot
  rw [show a+4 = 6+(a-2) by omega, pow_add] at hroot
  refine (div_lt_iff₀ (by positivity)).2 ?_
  calc
    _ < (5 : ℝ) ^ (1/3 : ℝ) * (Φ^6 * Φ^(a-2)) := hroot
    _ = Φ^(a-2) * ((5 : ℝ) ^ (1/3 : ℝ) * Φ^6) := by ring
    _ < _ := mul_lt_mul_of_pos_right (hpow.trans_lt hM') (by positivity)

private theorem square_no_upper :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (complexity squareBit N : ℝ) ≤ C * (N : ℝ) ^ (1/4 : ℝ) := by
  rintro ⟨C, hC, N₀, hN₀⟩
  let K : ℝ := (5 : ℝ) ^ (1/3 : ℝ) * Φ^6
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((K*C) ^ (12:ℕ))
  let N := max n (max (prefixLength 8) N₀)
  have hN : 0 < N := by
    have : 0 ≤ (K*C)^12 := by positivity
    have : 0 < (n : ℝ) := this.trans_lt hn
    have : 0 < n := by exact_mod_cast this
    exact this.trans_le (le_max_left _ _)
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hw : (K*C)^12 < (N : ℝ) := hn.trans_le (by exact_mod_cast (le_max_left n _))
  have hroot := Real.rpow_lt_rpow (by positivity : 0 ≤ (K*C)^12) hw (by norm_num : (0:ℝ) < 1/12)
  rw [← Real.rpow_natCast _ 12, ← Real.rpow_mul (by positivity)] at hroot
  norm_num at hroot
  have hscale : K*C * (N : ℝ) ^ (1/4 : ℝ) < (N : ℝ) ^ (1/3 : ℝ) := by
    rw [show (1/3 : ℝ) = 1/12 + 1/4 by norm_num, Real.rpow_add hNR]
    exact mul_lt_mul_of_pos_right hroot (by positivity)
  have hl := square_complexity_lower (N := N) ((le_max_left _ N₀).trans (le_max_right n _))
  have hu := hN₀ N ((le_max_right (prefixLength 8) _).trans (le_max_right n _))
  have hb : (N : ℝ) ^ (1/3 : ℝ) < (complexity squareBit N : ℝ) * K := (div_lt_iff₀ hK).1 hl
  have hc := mul_le_mul_of_nonneg_right hu hK.le
  nlinarith

/-- The parity word sampled at polynomial values in the natural numbers. -/
def polynomialBit (P : Polynomial ℤ) (n : ℕ) : ZMod 2 :=
  (Nat.zeckendorf (P.eval (n : ℤ)).toNat).length

/-- The two eventual bounds in Conjecture 3 of arXiv:2106.09959v1.
The quantifier ranges over integer polynomials preserving the natural numbers. -/
def claim : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree → (∀ n : ℕ, 0 ≤ P.eval (n : ℤ)) →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) ^ (1 / (2 * P.natDegree) : ℝ) ≤
          (complexity (polynomialBit P) N : ℝ) ∧
      (complexity (polynomialBit P) N : ℝ) ≤ C * (N : ℝ) ^ (1 / (2 * P.natDegree) : ℝ)

private theorem square_polynomialBit : polynomialBit ((Polynomial.X : Polynomial ℤ)^2) = squareBit := by
  funext n
  unfold polynomialBit squareBit
  rw [Polynomial.eval_X_pow, ← Nat.cast_pow, Int.toNat_natCast]

/-- The monic polynomial X² refutes Conjecture 3 by violating its upper bound. -/
theorem result : ¬ claim := by
  intro hc
  let P : Polynomial ℤ := Polynomial.X^2
  have hd : P.natDegree = 2 := Polynomial.natDegree_X_pow 2
  have hp : ∀ n : ℕ, 0 ≤ P.eval (n : ℤ) := by
    intro n
    dsimp only [P]
    rw [Polynomial.eval_X_pow]
    positivity
  obtain ⟨_, C, _, hC, N₀, H⟩ := hc P (by omega) hp
  apply square_no_upper
  refine ⟨C, hC, N₀, ?_⟩
  intro N hN
  have hh := (H N hN).2
  rw [hd, show polynomialBit P = squareBit from square_polynomialBit] at hh
  convert hh using 2
  norm_num

#print axioms square_complexity_lower
#print axioms result

end D5.S1.Digit.QuadraticZeckendorfComplexityRefutation
