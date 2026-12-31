/- GID: D5/S1/Recurrence/Periodic/BalaA135594/CompleteClassification
   generality: I
   mirror-B: D5/B/S1/Recurrence/Periodic/BalaA135594/CompleteClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complete corrected actual A135594 pure and eventual period classification for all positive integer moduli, with full dyadic minimality and infinite bad-square obstruction. -/

import D5.S1.Recurrence.Periodic.BalaA135594.OddClassification
import D5.S1.Recurrence.Periodic.BalaA135594.DyadicPeriods

namespace D5.S1.Recurrence.Periodic.BalaA135594.CompleteClassification
open D5.S1.Recurrence.Periodic.BalaA135594.OddModes
open D5.S1.Recurrence.Periodic.BalaA135594.BadPrimeSquare
open D5.S1.Recurrence.Periodic.BalaA135594.OddClassification
open D5.S1.Recurrence.Periodic.BalaA135594.IntegralTransform
open D5.S1.Recurrence.Periodic.BalaA135594.DyadicPeriods

def PowerTwo (q : ℕ) : Prop := ∃ k : ℕ, q=2^k

theorem bala_integer_dyadic_pure (k n : ℕ) :
    (balaInteger (n+2^k):ZMod (2^k))=(balaInteger n:ZMod (2^k)) := by
  cases k with
  | zero =>
    have hsub : Subsingleton (ZMod (2^0)) := by rw [pow_zero]; infer_instance
    exact hsub.elim _ _
  | succ k => exact bala_dyadic_period k n

theorem bala_integer_dyadic_least (k : ℕ) :
    PeriodFromOne (fun n=>(balaInteger n:ZMod (2^k))) (2^k) ∧
    ∀ d : ℕ, 0<d → PeriodFromOne (fun n=>(balaInteger n:ZMod (2^k))) d → 2^k≤d := by
  cases k with
  | zero => exact ⟨fun n _=>bala_integer_dyadic_pure 0 n,fun d hd _=> by omega⟩
  | succ k => exact bala_dyadic_least_period k

theorem dyadic_part_totient_divides (k m : ℕ) (hm : Odd m) (hm1 : 1<m) :
    2^k∣Nat.totient (2^k*m) := by
  have hc : (2^k).Coprime m := hm.coprime_two_left.pow_left _
  rw [Nat.totient_mul hc]
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    have he := Nat.totient_even (n:=m) (by have H := Nat.odd_iff.mp hm; omega)
    obtain ⟨t,ht⟩ := he.two_dvd
    rw [ht]
    exact ⟨t,by rw [pow_succ]; ring⟩

theorem int_cast_crt {a b : ℕ} (hc : a.Coprime b) (u v : ℤ)
    (ha : (u:ZMod a)=(v:ZMod a)) (hb : (u:ZMod b)=(v:ZMod b)) :
    (u:ZMod (a*b))=(v:ZMod (a*b)) := by
  apply (ZMod.chineseRemainder hc).injective
  rw [map_intCast,map_intCast]
  exact Prod.ext ha hb

theorem odd_period_multiple_from (q n t : ℕ) (_hq : Odd q)
    (H : ∀ n' : ℕ, n≤n' → balaOddResidue q (n'+Nat.totient q)=balaOddResidue q n') :
    balaOddResidue q (n+Nat.totient q*t)=balaOddResidue q n := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,←Nat.add_assoc,H _ (by omega),ih]

theorem dyadic_shift_multiple_from (k n t : ℕ) :
    (balaInteger (n+2^k*t):ZMod (2^k))=(balaInteger n:ZMod (2^k)) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,←Nat.add_assoc,bala_integer_dyadic_pure,ih]

theorem mixed_period_from_odd (k m n : ℕ) (hm : Odd m) (hm1 : 1<m)
    (H : ∀ n' : ℕ, n≤n' → balaOddResidue m (n'+Nat.totient m)=balaOddResidue m n') :
    (balaInteger (n+Nat.totient (2^k*m)):ZMod (2^k*m))=(balaInteger n:ZMod (2^k*m)) := by
  apply int_cast_crt (hm.coprime_two_left.pow_left k)
  · obtain ⟨t,ht⟩ := dyadic_part_totient_divides k m hm hm1
    rw [ht]
    exact dyadic_shift_multiple_from k n t
  · obtain ⟨t,ht⟩ := Nat.totient_dvd_of_dvd (show m∣2^k*m by exact dvd_mul_left _ _)
    rw [ht,bala_integer_odd_reduction _ _ hm,bala_integer_odd_reduction _ _ hm]
    exact odd_period_multiple_from m n t hm H

theorem bala_integer_nondyadic_eventual_period (q n : ℕ) (hq : 0<q)
    (hnd : ¬PowerTwo q) (hn : q≤n) :
    (balaInteger (n+Nat.totient q):ZMod q)=(balaInteger n:ZMod q) := by
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hq.ne'
  have hm1 : 1<m := by
    by_contra hh
    have he : m=1 := by have H := Nat.odd_iff.mp hm; omega
    apply hnd
    exact ⟨k,by rw [he,mul_one]⟩
  apply mixed_period_from_odd k m n hm hm1
  intro n' hn'
  have hmul : m≤2^k*m := Nat.le_mul_of_pos_left _ (by positivity)
  exact bala_odd_modulus_eventual_period m n' hm (by omega)

theorem bala_integer_bad_no_pure_period (q : ℕ) (hbad : BadOdd q) :
    ¬∃ d : ℕ, 0<d ∧ PeriodFromOne (fun n=>(balaInteger n:ZMod q)) d := by
  obtain ⟨p,hp,h4,hdiv⟩ := hbad
  rintro ⟨d,hd,H⟩
  apply bala_prime_square_no_pure_period p hp h4
  refine ⟨d,hd,?_⟩
  intro n hn
  have he := congrArg (ZMod.castHom hdiv (ZMod (p^2))) (H n hn)
  simp only [map_intCast] at he
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  rw [bala_integer_odd_reduction _ _ hpo.pow,bala_integer_odd_reduction _ _ hpo.pow] at he
  exact he

theorem bala_integer_good_nondyadic_pure (q n : ℕ) (hq : 0<q) (hnd : ¬PowerTwo q)
    (hg : ¬BadOdd q) (hn : 1≤n) :
    (balaInteger (n+Nat.totient q):ZMod q)=(balaInteger n:ZMod q) := by
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hq.ne'
  have hm1 : 1<m := by
    by_contra hh
    have he : m=1 := by have H := Nat.odd_iff.mp hm; omega
    apply hnd
    exact ⟨k,by rw [he,mul_one]⟩
  have hgm : ¬BadOdd m := by
    rintro ⟨p,hp,h4,hdiv⟩
    exact hg ⟨p,hp,h4,hdiv.trans (dvd_mul_left _ _)⟩
  apply mixed_period_from_odd k m n hm hm1
  intro n' hn'
  exact bala_good_odd_modulus_pure m n' hm (by omega) hgm

theorem bala_integer_pure_iff (q : ℕ) (hq : 0<q) :
    (∃ d : ℕ, 0<d ∧ PeriodFromOne (fun n=>(balaInteger n:ZMod q)) d) ↔ ¬BadOdd q := by
  constructor
  · intro H hbad
    exact bala_integer_bad_no_pure_period q hbad H
  · intro hg
    by_cases hpow : PowerTwo q
    · obtain ⟨k,rfl⟩ := hpow
      exact ⟨2^k,by positivity,(bala_integer_dyadic_least k).1⟩
    · exact ⟨Nat.totient q,Nat.totient_pos.mpr hq,fun n hn=>bala_integer_good_nondyadic_pure q n hq hpow hg hn⟩

/-- The full corrected assertion about A135594 at every positive modulus:
a pure period exists precisely when no bad prime square divides it,
every nondyadic modulus admits the totient as an eventual period,
and for a good nondyadic modulus it is pure from index one. -/
theorem bala_A135594_complete_corrected_periods (q : ℕ) (hq : 0<q) :
    ((∃ d : ℕ, 0<d ∧ PeriodFromOne (fun n=>(balaInteger n:ZMod q)) d) ↔ ¬BadOdd q) ∧
    (¬PowerTwo q → ∀ n : ℕ, q≤n → (balaInteger (n+Nat.totient q):ZMod q)=(balaInteger n:ZMod q)) ∧
    (¬PowerTwo q → ¬BadOdd q → PeriodFromOne (fun n=>(balaInteger n:ZMod q)) (Nat.totient q)) ∧
    (∀ k : ℕ, q=2^k → PeriodFromOne (fun n=>(balaInteger n:ZMod q)) q ∧
      ∀ d : ℕ, 0<d → PeriodFromOne (fun n=>(balaInteger n:ZMod q)) d → q≤d) := by
  refine ⟨bala_integer_pure_iff q hq,?_,?_,?_⟩
  · exact fun hn n h=>bala_integer_nondyadic_eventual_period q n hq hn h
  · exact fun hn hg n h=>bala_integer_good_nondyadic_pure q n hq hn hg h
  · intro k h
    subst q
    exact bala_integer_dyadic_least k

end D5.S1.Recurrence.Periodic.BalaA135594.CompleteClassification
