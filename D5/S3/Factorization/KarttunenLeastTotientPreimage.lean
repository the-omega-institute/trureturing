/- GID: D5/S3/Factorization/KarttunenLeastTotientPreimage
   generality: I
   mirror-B: D5/B/S3/Factorization/KarttunenLeastTotientPreimage
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: [mathlib/module/Mathlib.Data.Nat.Find, mathlib/module/Mathlib.Data.Nat.MaxPrimeFac, mathlib/module/Mathlib.RingTheory.Radical.NatInt]
   utility: none
   digest: The least positive gcd-totient preimage of n > 1 is divisible by n times its greatest prime factor. -/

/-
proof_shape: content (result constructs a preimage and uses a smaller preimage to exclude
primes outside the index's support).
escape_witness: none
admission_basis: open-problem-resolution (#42099, Proved)
-/

import D5.S3.Factorization.LehmerTotientDichotomy
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.MaxPrimeFac
import Mathlib.RingTheory.Radical.NatInt

set_option autoImplicit false

open scoped BigOperators
open D5.S3.Factorization.LehmerTotientDichotomy
open UniqueFactorizationMonoid (radical radical_dvd_self squarefree_radical)

namespace D5.S3.Factorization.KarttunenLeastTotientPreimage

/-- OEIS A129598 Conjecture 2. For `n > 1` the least positive gcd-totient preimage
exists and is divisible by `n` times its greatest prime factor. -/
theorem result (n : ℕ) (hn : 1 < n) :
    ∃ m : ℕ, IsLeast {k : ℕ | 0 < k ∧ k.gcd k.totient = n} m ∧
      n * n.maxPrimeFac ∣ m := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have gcd_totient_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
      (hab : a.primeFactors ⊆ b.primeFactors) :
      (a * b).gcd (a * b).totient = a * b.gcd b.totient := by
    have hsupport : (a * b).primeFactors = b.primeFactors := by
      rw [Nat.primeFactors_mul ha hb, Finset.union_eq_right.mpr hab]
    have hphi : (a * b).totient = a * b.totient := by
      calc
        (a * b).totient =
            (a * b / ∏ q ∈ b.primeFactors, q) * ∏ q ∈ b.primeFactors, (q - 1) := by
          rw [Nat.totient_eq_div_primeFactors_mul (a * b), hsupport]
        _ = a * b.totient := by
          rw [Nat.mul_div_assoc a (Nat.prod_primeFactors_dvd b),
            Nat.totient_eq_div_primeFactors_mul b, mul_assoc]
    rw [hphi, Nat.gcd_mul_left]

  -- Multiplying the radical by `n / gcd(r, φ(r))` gives a positive preimage.
  have hex : ∃ k : ℕ, 0 < k ∧ k.gcd k.totient = n := by
    let r := radical n
    let d := r.gcd r.totient
    let a := n / d
    have hr : 0 < r := Nat.radical_pos n
    have hdn : d ∣ n := (Nat.gcd_dvd_left r r.totient).trans radical_dvd_self
    have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hn_pos hdn) (Nat.gcd_pos_of_pos_left _ hr)
    have hsub : a.primeFactors ⊆ r.primeFactors := by
      change a.primeFactors ⊆ (radical n).primeFactors
      rw [Nat.primeFactors_radical]
      exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdn) hn_pos.ne'
    exact ⟨a * r, Nat.mul_pos ha hr,
      (gcd_totient_mul ha.ne' hr.ne' hsub).trans (Nat.div_mul_cancel hdn)⟩

  let m := Nat.find hex
  have hm : 0 < m ∧ m.gcd m.totient = n := Nat.find_spec hex
  have hleast : IsLeast {k : ℕ | 0 < k ∧ k.gcd k.totient = n} m :=
    ⟨hm, fun _ hk => Nat.find_min' hex hk⟩
  refine ⟨m, hleast, ?_⟩

  -- A prime missing from `n` can be replaced by a smaller gcd contribution.
  have prime_dvd_n {q : ℕ} (hq : q.Prime) (hqm : q ∣ m) : q ∣ n := by
    by_contra hqn
    have hq_not_phi : ¬ q ∣ m.totient := by
      intro hqphi
      apply hqn
      simpa only [hm.2] using Nat.dvd_gcd hqm hqphi
    obtain ⟨u, hmu⟩ := hqm
    have hu : 0 < u := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left u q) (hmu ▸ hm.1)
    have hq_not_u : ¬ q ∣ u := by
      intro hqu
      apply hq_not_phi
      apply prime_dvd_totient_of_prime_sq_dvd hq
      simpa only [pow_two, hmu] using Nat.mul_dvd_mul_left q hqu
    have hphi : m.totient = (q - 1) * u.totient := by
      simpa only [hmu] using Nat.totient_mul_of_prime_of_not_dvd hq hq_not_u
    have hremove : u.gcd ((q - 1) * u.totient) = n := calc
      _ = u.gcd m.totient := congrArg (Nat.gcd u) hphi.symm
      _ = (q * u).gcd m.totient :=
        ((hq.coprime_iff_not_dvd.mpr hq_not_phi).gcd_mul_left_cancel u).symm
      _ = n := by simpa only [hmu] using hm.2

    let d := u.gcd u.totient
    let x := u / d
    let y := u.totient / d
    let t := x.gcd (q - 1)
    have hx : d * x = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u u.totient)
    have hy : d * y = u.totient := Nat.mul_div_cancel' (Nat.gcd_dvd_right u u.totient)
    have hxy : x.Coprime y := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hu)
    have ht_eq : n = d * t := calc
      _ = u.gcd ((q - 1) * u.totient) := hremove.symm
      _ = (d * x).gcd (d * ((q - 1) * y)) := by
        rw [← mul_left_comm (q - 1) d y, hx, hy]
      _ = d * t := by rw [Nat.gcd_mul_left, hxy.symm.gcd_mul_right_cancel_right (q - 1)]
    have ht_dvd_u : t ∣ u := (Nat.gcd_dvd_left x (q - 1)).trans
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left u u.totient))
    have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht_dvd_u hu
    have ht_lt_q : t < q :=
      (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) (Nat.gcd_dvd_right x (q - 1))).trans_lt
        (Nat.sub_lt hq.pos Nat.zero_lt_one)
    have ht_gcd : (t * u).gcd (t * u).totient = n := calc
      _ = t * d := gcd_totient_mul ht_pos.ne' hu.ne' (Nat.primeFactors_mono ht_dvd_u hu.ne')
      _ = n := (Nat.mul_comm t d).trans ht_eq.symm
    have hmin : m ≤ t * u := Nat.find_min' hex ⟨Nat.mul_pos ht_pos hu, ht_gcd⟩
    have hsmaller : t * u < m := by
      rw [hmu]
      exact Nat.mul_lt_mul_of_pos_right ht_lt_q hu
    exact (not_lt_of_ge hmin) hsmaller

  -- The greatest prime divides the radical and is coprime to its totient.
  let p := n.maxPrimeFac
  let r := radical m
  let a := m / r
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hn
  have hnm : n ∣ m := by simpa only [hm.2] using Nat.gcd_dvd_left m m.totient
  have hpm : p ∣ m := Nat.maxPrimeFac_dvd.trans hnm
  have hr : 0 < r := Nat.radical_pos m
  have hrm : r ∣ m := radical_dvd_self
  have ham : a * r = m := Nat.div_mul_cancel hrm
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hm.1 hrm) hr
  have hr_support : r.primeFactors = m.primeFactors := Nat.primeFactors_radical m
  have hsub : a.primeFactors ⊆ r.primeFactors := by
    rw [hr_support]
    exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hrm) hm.1.ne'
  have hg : n = a * r.gcd r.totient := calc
    _ = m.gcd m.totient := hm.2.symm
    _ = (a * r).gcd (a * r).totient :=
      congrArg (fun k : ℕ => k.gcd k.totient) ham.symm
    _ = _ := gcd_totient_mul ha.ne' hr.ne' hsub
  have hpr : p ∣ r := by
    apply Nat.dvd_of_mem_primeFactors
    rw [hr_support]
    exact hp.mem_primeFactors hpm hm.1.ne'
  have hpphi : ¬ p ∣ r.totient := by
    have hsq : Squarefree r := squarefree_radical
    rw [totient_eq_primeFactors_sub_one_prod hr.ne' hsq]
    apply hp.prime.not_dvd_finsetProd
    intro q hq
    have hqmem : q ∈ m.primeFactors := hr_support ▸ hq
    have hqprime := Nat.prime_of_mem_primeFactors hqmem
    have hqle : q ≤ p := Nat.le_maxPrimeFac hn_pos.ne' hqprime
      (prime_dvd_n hqprime (Nat.dvd_of_mem_primeFactors hqmem))
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hqprime.one_lt)
      ((Nat.sub_lt hqprime.pos Nat.zero_lt_one).trans_le hqle)
  have hcop : p.Coprime (r.gcd r.totient) := hp.coprime_iff_not_dvd.mpr fun h =>
    hpphi (h.trans (Nat.gcd_dvd_right r r.totient))
  have hdvd : r.gcd r.totient * p ∣ r :=
    hcop.symm.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left r r.totient) hpr
  change n * p ∣ m
  calc
    n * p = a * (r.gcd r.totient * p) := by rw [hg, mul_assoc]
    _ ∣ a * r := Nat.mul_dvd_mul_left a hdvd
    _ = m := ham

end D5.S3.Factorization.KarttunenLeastTotientPreimage
