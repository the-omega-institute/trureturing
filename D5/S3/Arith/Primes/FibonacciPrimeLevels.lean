/- GID: D5/S3/Arith/Primes/FibonacciPrimeLevels
   generality: I
   mirror-B: D5/B/S3/Arith/Primes/FibonacciPrimeLevels
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Every positive Fibonacci fixed-point order contains infinitely many primes. -/

import D5.S3.Arith.FibonacciAtomic.TimeSampling
import Mathlib.Data.Int.Fib.Lemmas

/-!
# Prime witnesses for Fibonacci fixed-point orders

The Fibonacci order of appearance uses the least positive index. The fixed-point
order counts iterations before first reaching a fixed point, starting at zero.
The base uses factors of the quintuple-index quotient for indices that are
powers of five. At each subsequent level, take the least prime factor of the
Fibonacci number indexed by the preceding prime.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Primes.FibonacciPrimeLevels

open D5.S3.Arith.FibonacciAtomic.TimeSampling (zeroRank prime_zero_rank_facts)
open D5.S3.Arith.FibonacciRank (fibonacci_entry_point)

private theorem zeroRank_isLeast_of_positive_zero {m n : ℕ} (hn : 0 < n)
    (hz : m ∣ Nat.fib n) :
    IsLeast {d : ℕ | 0 < d ∧ m ∣ Nat.fib d} (zeroRank m) := by
  exact ⟨Nat.sInf_mem ⟨n, hn, hz⟩, fun _ hd => Nat.sInf_le hd⟩

/-- Every positive modulus has a first positive Fibonacci zero. -/
private theorem zeroRank_isLeast {m : ℕ} (hm : 0 < m) :
    IsLeast {d : ℕ | 0 < d ∧ m ∣ Nat.fib d} (zeroRank m) := by
  let : NeZero m := ⟨hm.ne'⟩
  let step : ZMod m × ZMod m → ZMod m × ZMod m := fun x => (x.2, x.1 + x.2)
  have hinj : Function.Injective step := by
    intro x y h
    have hfirst := congrArg Prod.fst h
    have hsecond := congrArg Prod.snd h
    dsimp [step] at hfirst hsecond
    exact Prod.ext (add_right_cancel (hfirst ▸ hsecond)) hfirst
  let castPair : ℕ × ℕ → ZMod m × ZMod m := fun x => (x.1, x.2)
  have hcast : Function.Semiconj castPair (fun x : ℕ × ℕ => (x.2, x.1 + x.2)) step := by
    intro x
    simp [castPair, step]
  obtain ⟨d, hd, hreturn⟩ := hinj.mem_periodicPts (0, 1)
  have hzero : (Nat.fib d : ZMod m) = 0 := by
    have h := congrArg Prod.fst (hcast.iterate_right d (0, 1))
    simpa [Nat.fib, castPair, hreturn.eq] using h
  exact zeroRank_isLeast_of_positive_zero hd ((ZMod.natCast_eq_zero_iff _ _).mp hzero)

private theorem zeroRank_eq_of_first_positive_zero {m n : ℕ} (hn : 0 < n)
    (hz : m ∣ Nat.fib n)
    (hmin : ∀ d, 0 < d → m ∣ Nat.fib d → n ≤ d) : zeroRank m = n := by
  have hr := zeroRank_isLeast_of_positive_zero hn hz
  exact le_antisymm (hr.2 ⟨hn, hz⟩) (hmin _ hr.1.1 hr.1.2)

private theorem prime_dvd_fib_iff_rank_dvd {p n : ℕ} (hp : p.Prime) :
    p ∣ Nat.fib n ↔ zeroRank p ∣ n := by
  obtain ⟨hpos, hzero, hmin⟩ := prime_zero_rank_facts p hp
  exact fibonacci_entry_point hpos hzero hmin

/-- The factor remaining after removing `5 * F_n` at an odd index `n`. -/
private def quintupleFactor (x : ℕ) : ℕ := 5 * x ^ 2 * (x ^ 2 - 1) + 1

private theorem int_fib_five_mul (n : ℤ) :
    Int.fib (5 * n) =
      5 * Int.fib n *
        (5 * Int.fib n ^ 4 + 5 * (-1 : ℤ) ^ n.natAbs * Int.fib n ^ 2 + 1) := by
  let a := Int.fib (n - 1)
  let b := Int.fib n
  have hnext : Int.fib (n + 1) = a + b := by
    simpa [a, b, show n - 1 + 2 = n + 1 by ring] using Int.fib_add_two (n - 1)
  have hprev₂ : Int.fib (2 * n - 1) = a ^ 2 + b ^ 2 := by
    rw [show 2 * n - 1 = n + (n - 1) by ring, Int.fib_add, sub_add_cancel]
    dsimp [a, b]
    ring
  have hcurr₂ : Int.fib (2 * n) = 2 * a * b + b ^ 2 := by
    rw [two_mul n, Int.fib_add, hnext]
    change a * b + b * (a + b) = _
    ring
  have hnext₂ : Int.fib (2 * n + 1) = b ^ 2 + (a + b) ^ 2 := by
    rw [show 2 * n + 1 = (n + 1) + n by ring, Int.fib_add, add_sub_cancel_right, hnext]
    change b * b + (a + b) * (a + b) = _
    ring
  have hcurr₃ : Int.fib (3 * n) = a * (2 * a * b + b ^ 2) + b * (b ^ 2 + (a + b) ^ 2) := by
    rw [show 3 * n = n + 2 * n by ring, Int.fib_add, hcurr₂, hnext₂]
  have hnext₃ : Int.fib (3 * n + 1) =
      b * (2 * a * b + b ^ 2) + (a + b) * (b ^ 2 + (a + b) ^ 2) := by
    rw [show 3 * n + 1 = (n + 1) + 2 * n by ring, Int.fib_add,
      add_sub_cancel_right, hcurr₂, hnext₂, hnext]
  have hcassini : a ^ 2 + a * b - b ^ 2 = (-1 : ℤ) ^ n.natAbs := by
    have h := Int.fib_succ_mul_fib_pred_sub_fib_sq n
    rw [hnext] at h
    change (a + b) * a - b ^ 2 = _ at h
    calc
      a ^ 2 + a * b - b ^ 2 = (a + b) * a - b ^ 2 := by ring
      _ = _ := h
  have hsign : ((-1 : ℤ) ^ n.natAbs) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm n.natAbs, pow_mul]
    norm_num
  rw [show 5 * n = 2 * n + 3 * n by ring, Int.fib_add, hprev₂, hcurr₂, hcurr₃, hnext₃]
  change _ = 5 * b * (5 * b ^ 4 + 5 * (-1 : ℤ) ^ n.natAbs * b ^ 2 + 1)
  rw [← hcassini, ← hsign, ← hcassini]
  ring

private theorem fib_five_mul_of_odd {n : ℕ} (hn : Odd n) :
    Nat.fib (5 * n) = 5 * Nat.fib n * quintupleFactor (Nat.fib n) := by
  have hsign : (-1 : ℤ) ^ n = -1 := hn.neg_one_pow
  have h := int_fib_five_mul (n : ℤ)
  rw [Int.natAbs_natCast, hsign] at h
  have hpos : 0 < Nat.fib n := Nat.fib_pos.mpr (by obtain ⟨a, ha⟩ := hn; omega)
  have hx : 1 ≤ Nat.fib n ^ 2 := Nat.succ_le_of_lt (pow_pos hpos _)
  apply Nat.cast_injective (R := ℤ)
  unfold quintupleFactor
  push_cast [Nat.cast_sub hx]
  rw [← Int.fib_natCast, ← Int.fib_natCast, Nat.cast_mul, Nat.cast_ofNat]
  exact h.trans (by ring)

private theorem not_dvd_quintupleFactor {p x : ℕ} (hp : p.Prime)
    (h : p ∣ 5 * x) : ¬ p ∣ quintupleFactor x := by
  have hd : p ∣ 5 * x ^ 2 * (x ^ 2 - 1) := by
    apply h.trans
    exact ⟨x * (x ^ 2 - 1), by ring⟩
  intro hz
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr hz)

private theorem fib_five_pow_factor_unit (d : ℕ) :
    ∃ u : ℕ, Nat.fib (5 ^ d) = 5 ^ d * u ∧ ¬ 5 ∣ u := by
  induction d with
  | zero => exact ⟨1, by simp, by decide⟩
  | succ d ih =>
    obtain ⟨u, hu, hunit⟩ := ih
    have hodd : Odd (5 ^ d : ℕ) := (show Odd (5 : ℕ) by decide).pow
    have hstep : Nat.fib (5 ^ (d + 1)) = 5 * Nat.fib (5 ^ d) *
        quintupleFactor (Nat.fib (5 ^ d)) := by
      rw [pow_succ', fib_five_mul_of_odd hodd]
    refine ⟨u * quintupleFactor (Nat.fib (5 ^ d)), ?_, ?_⟩
    · rw [hstep, pow_succ', mul_assoc 5, hu]
      ring
    · intro hdiv
      rcases Nat.prime_five.dvd_mul.mp hdiv with h | h
      · exact hunit h
      · exact not_dvd_quintupleFactor Nat.prime_five (dvd_mul_right 5 _) h

private theorem zeroRank_five_pow (d : ℕ) : zeroRank (5 ^ d) = 5 ^ d := by
  obtain ⟨u, hu, _⟩ := fib_five_pow_factor_unit d
  have hzero : 5 ^ d ∣ Nat.fib (5 ^ d) := ⟨u, hu⟩
  have hr := zeroRank_isLeast (pow_pos (by decide : 0 < (5 : ℕ)) d)
  have hdvd : zeroRank (5 ^ d) ∣ 5 ^ d :=
    (fibonacci_entry_point hr.1.1 hr.1.2 (fun _ hpos hz => hr.2 ⟨hpos, hz⟩)).mp hzero
  obtain ⟨b, hbd, hb⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hdvd
  suffices b = d by simpa [this] using hb
  by_contra hne
  have hbnext : b + 1 ≤ d := by omega
  have hdiv : (5 : ℕ) ^ (b + 1) ∣ (5 : ℕ) ^ d := pow_dvd_pow 5 hbnext
  have hz := hdiv.trans hr.1.2
  obtain ⟨v, hv, hunit⟩ := fib_five_pow_factor_unit b
  rw [hb, hv, pow_succ] at hz
  exact hunit (Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0 < (5 : ℕ)) b) hz)

private theorem zeroRank_two : zeroRank 2 = 3 := by
  apply zeroRank_eq_of_first_positive_zero (by decide) (by decide)
  intro d hd hz
  by_contra h
  interval_cases d <;> contradiction

private theorem zeroRank_three : zeroRank 3 = 4 := by
  apply zeroRank_eq_of_first_positive_zero (by decide) (by decide)
  intro d hd hz
  by_contra h
  interval_cases d <;> contradiction

private theorem prime_gt_five_of_rank_gt_five {p : ℕ} (hp : p.Prime)
    (hr : 5 < zeroRank p) : 5 < p := by
  by_contra h
  have := hp.two_le
  interval_cases p
  · simp [zeroRank_two] at hr
  · simp [zeroRank_three] at hr
  · exact (by decide : ¬ Nat.Prime 4) hp
  · have h5 : zeroRank 5 = 5 := by simpa using zeroRank_five_pow 1
    simp [h5] at hr

/-- First attainment, with order zero for a starting point already fixed. -/
private def ExactFixedOrder {α : Type*} (f : α → α) (x : α) (k : ℕ) : Prop :=
  f (f^[k] x) = f^[k] x ∧ ∀ j < k, f (f^[j] x) ≠ f^[j] x

private theorem exactFixedOrder_iff_isLeast {α : Type*} {f : α → α} {x : α} {k : ℕ} :
    ExactFixedOrder f x k ↔ IsLeast {j : ℕ | f (f^[j] x) = f^[j] x} k := by
  constructor
  · rintro ⟨hfixed, hearly⟩
    exact ⟨hfixed, fun j hj => le_of_not_gt fun hlt => hearly j hlt hj⟩
  · rintro ⟨hfixed, hmin⟩
    exact ⟨hfixed, fun j hlt hj => (not_le_of_gt hlt) (hmin hj)⟩

private theorem ExactFixedOrder.prepend {α : Type*} {f : α → α} {x y : α} {k : ℕ}
    (hy : ExactFixedOrder f y k) (hstep : f x = y) (hx : f x ≠ x) :
    ExactFixedOrder f x (k + 1) := by
  constructor
  · simpa only [Function.iterate_succ_apply, hstep] using hy.1
  · intro j hj
    cases j with
    | zero => simpa using hx
    | succ j =>
      simpa only [Function.iterate_succ_apply, hstep] using hy.2 j (by omega)

private def basePrime (a : ℕ) : ℕ := (quintupleFactor (Nat.fib (5 ^ (a + 1)))).minFac

private theorem basePrime_rank (a : ℕ) :
    (basePrime a).Prime ∧ 5 < basePrime a ∧ zeroRank (basePrime a) = 5 ^ (a + 2) := by
  let d := a + 1
  let x := Nat.fib (5 ^ d)
  let p := basePrime a
  have hindex : (5 : ℕ) ≤ 5 ^ d := by
    simpa using (pow_le_pow_right₀ (by decide : 1 ≤ (5 : ℕ)) (show 1 ≤ d by omega))
  have hlarge : 5 ≤ x := hindex.trans (Nat.le_fib_self hindex)
  have hfactor : 1 < quintupleFactor x := by
    have hsq : 1 < x ^ 2 := by nlinarith
    have hpos : 0 < 5 * x ^ 2 * (x ^ 2 - 1) :=
      mul_pos (mul_pos (by decide) (pow_pos (by omega) _)) (by omega)
    unfold quintupleFactor
    omega
  have hp : p.Prime := Nat.minFac_prime hfactor.ne'
  have hpdvd : p ∣ quintupleFactor x := Nat.minFac_dvd _
  have hnot : ¬ p ∣ x := fun hx =>
    not_dvd_quintupleFactor hp (hx.trans (dvd_mul_left x 5)) hpdvd
  have hodd : Odd (5 ^ d : ℕ) := (show Odd (5 : ℕ) by decide).pow
  have hz : p ∣ Nat.fib (5 ^ (d + 1)) := by
    rw [pow_succ', fib_five_mul_of_odd hodd]
    exact hpdvd.trans (dvd_mul_left _ _)
  have hr (n : ℕ) := prime_dvd_fib_iff_rank_dvd (n := n) hp
  obtain ⟨b, hb, heq⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp ((hr _).mp hz)
  have hbd : ¬ b ≤ d := fun h =>
    hnot ((hr _).mpr (heq ▸ pow_dvd_pow 5 h))
  have hbeq : b = d + 1 := by omega
  have hrank : zeroRank p = 5 ^ (a + 2) := by simpa [hbeq, d, Nat.add_assoc] using heq
  have hrankLarge : 5 < zeroRank p := by
    rw [hrank]
    exact (by decide : 5 < (5 : ℕ) ^ 2).trans_le
      (pow_le_pow_right₀ (by decide) (by omega))
  exact ⟨hp, prime_gt_five_of_rank_gt_five hp hrankLarge, hrank⟩

private theorem basePrime_order (a : ℕ) : ExactFixedOrder zeroRank (basePrime a) 1 := by
  obtain ⟨hp, hlarge, hr⟩ := basePrime_rank a
  have hx : zeroRank (basePrime a) ≠ basePrime a := by
    intro heq
    have hd : 5 ∣ basePrime a := by
      rw [← heq, hr, pow_succ']
      exact dvd_mul_right 5 _
    have hequal := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp hd
    omega
  apply ExactFixedOrder.prepend _ (y := 5 ^ (a + 2)) hr hx
  exact ⟨by simpa using zeroRank_five_pow (a + 2), by omega⟩

private theorem prime_factor_fib_prime_index {r p : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hdiv : p ∣ Nat.fib r) : zeroRank p = r := by
  rcases hr.eq_one_or_self_of_dvd _ ((prime_dvd_fib_iff_rank_dvd hp).mp hdiv) with h | h
  · exact False.elim (hp.not_dvd_one (by simpa [h] using (prime_zero_rank_facts p hp).2.1))
  · exact h

private theorem prime_fibonacci_successor {r : ℕ} (hr : r.Prime) (hlarge : 5 < r) :
    (Nat.fib r).minFac.Prime ∧
      5 < (Nat.fib r).minFac ∧ zeroRank (Nat.fib r).minFac = r := by
  have hf : 1 < Nat.fib r := (show 1 < r by omega).trans_le (Nat.le_fib_self hlarge.le)
  have hp := Nat.minFac_prime hf.ne'
  have heq := prime_factor_fib_prime_index hr hp (Nat.minFac_dvd (Nat.fib r))
  exact ⟨hp, prime_gt_five_of_rank_gt_five hp (by rwa [heq]), heq⟩

/-- Level `j` produces primes of fixed-point order `j + 1`. -/
private def primeTower : ℕ → ℕ → ℕ
  | 0, a => basePrime a
  | j + 1, a => (Nat.fib (primeTower j a)).minFac

private theorem primeTower_spec (j a : ℕ) :
    (primeTower j a).Prime ∧ 5 < primeTower j a ∧
      ExactFixedOrder zeroRank (primeTower j a) (j + 1) := by
  induction j with
  | zero =>
    exact ⟨(basePrime_rank a).1, (basePrime_rank a).2.1, basePrime_order a⟩
  | succ j ih =>
    obtain ⟨hp, hlarge, hstep⟩ := prime_fibonacci_successor ih.1 ih.2.1
    have hne : zeroRank (primeTower (j + 1) a) ≠ primeTower (j + 1) a := by
      intro heq
      have hparent : primeTower j a = primeTower (j + 1) a := hstep.symm.trans heq
      apply ih.2.2.2 0 (Nat.zero_lt_succ j)
      simpa only [Function.iterate_zero_apply, hparent] using heq
    exact ⟨hp, hlarge, ih.2.2.prepend hstep hne⟩

private theorem primeTower_rank_succ (j a : ℕ) :
    zeroRank (primeTower (j + 1) a) = primeTower j a :=
  (prime_fibonacci_successor (primeTower_spec j a).1 (primeTower_spec j a).2.1).2.2

private theorem primeTower_injective (j : ℕ) : Function.Injective (primeTower j) := by
  induction j with
  | zero =>
    intro a b hab
    have hr := congrArg zeroRank hab
    change zeroRank (basePrime a) = zeroRank (basePrime b) at hr
    rw [(basePrime_rank a).2.2, (basePrime_rank b).2.2] at hr
    have h := Nat.pow_right_injective (by decide : 2 ≤ (5 : ℕ)) hr
    omega
  | succ j ih =>
    intro a b hab
    apply ih
    simpa only [primeTower_rank_succ] using congrArg zeroRank hab

/-- The moduli for which the Fibonacci rank orbit first reaches a fixed point at step `k`. -/
def fixedOrderLevel (k : ℕ) : Set ℕ :=
  {n | IsLeast {j : ℕ | zeroRank (zeroRank^[j] n) = zeroRank^[j] n} k}

/-- Every positive fixed-point order is attained by infinitely many primes. -/
theorem prime_level_infinite (k : ℕ) (hk : 1 ≤ k) :
    Set.Infinite {p : ℕ | p.Prime ∧ p ∈ fixedOrderLevel k} := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  apply (Set.infinite_range_of_injective (primeTower_injective j)).mono
  rintro p ⟨a, rfl⟩
  exact ⟨(primeTower_spec j a).1, exactFixedOrder_iff_isLeast.mp (primeTower_spec j a).2.2⟩

/-- Every positive fixed-point order has an infinite set of positive pairwise coprime moduli. -/
theorem exists_infinite_pairwise_coprime_fixed_order (k : ℕ) (hk : 1 ≤ k) :
    ∃ S : Set ℕ, S.Infinite ∧ (∀ n ∈ S, 0 < n ∧ n ∈ fixedOrderLevel k) ∧
      S.Pairwise Nat.Coprime := by
  refine ⟨{p : ℕ | p.Prime ∧ p ∈ fixedOrderLevel k}, prime_level_infinite k hk, ?_, ?_⟩
  · intro n hn
    exact ⟨hn.1.pos, hn.2⟩
  · intro m hm n hn hne
    exact (Nat.coprime_primes hm.1 hn.1).mpr hne

end D5.S3.Arith.Primes.FibonacciPrimeLevels
