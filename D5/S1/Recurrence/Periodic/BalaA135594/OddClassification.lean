/- GID: D5/S1/Recurrence/Periodic/BalaA135594/OddClassification
   generality: I
   mirror-B: D5/B/S1/Recurrence/Periodic/BalaA135594/OddClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complete pure and eventual period classification of the actual A135594 normalized transform at every odd modulus. -/

import D5.S1.Recurrence.Periodic.BalaA135594.BadPrimeSquare
import Mathlib.Data.Nat.Factorization.Basic

namespace D5.S1.Recurrence.Periodic.BalaA135594.OddClassification
open D5.S1.Recurrence.Periodic.BalaA135594.OddModes
open D5.S1.Recurrence.Periodic.BalaA135594.BadPrimeSquare

theorem zmod_eq_of_prime_power_reductions {q : ℕ} [NeZero q] (x y : ZMod q)
    (H : ∀ (p r : ℕ) (_hp : p.Prime) (hd : p^r∣q),
      ZMod.castHom hd (ZMod (p^r)) x=ZMod.castHom hd (ZMod (p^r)) y) : x=y := by
  apply sub_eq_zero.mp
  rw [←ZMod.natCast_zmod_val (x-y),ZMod.natCast_eq_zero_iff]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p r hp hd
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  let f := ZMod.castHom hd (ZMod (p^r))
  calc
    _ = f ((x-y).val:ZMod q) := (map_natCast f _).symm
    _ = f (x-y) := by rw [ZMod.natCast_zmod_val]
    _ = 0 := by rw [map_sub,H p r hp hd,sub_self]

theorem prime_power_multiple_period (p r n t : ℕ) (hp : p.Prime) (hpo : Odd p) (hr : 0<r)
    (H : r≤n ∨ p%4=3) :
    balaOddResidue (p^r) (n+Nat.totient (p^r)*t)=balaOddResidue (p^r) n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    rcases H with H|H
    · rw [bala_prime_power_eventual_period p r _ hp hpo hr (by omega),ih]
    · rw [bala_prime_three_mod_four_pure p r _ hp H hr,ih]

theorem odd_modulus_period_from_local (q n : ℕ) (hq : Odd q)
    (H : ∀ p r : ℕ, p.Prime → 0<r → p^r∣q → r≤n ∨ p%4=3) :
    balaOddResidue q (n+Nat.totient q)=balaOddResidue q n := by
  let : NeZero q := ⟨by intro h; simp [h] at hq⟩
  apply zmod_eq_of_prime_power_reductions
  intro p r hp hd
  by_cases hr : r=0
  · subst r
    have hsub : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact hsub.elim _ _
  have hr' : 0<r := by omega
  have hpo : Odd p := hq.of_dvd_nat ((dvd_pow_self p hr).trans hd)
  rw [bala_odd_residue_reduces _ _ _ hd hpo.pow hq,bala_odd_residue_reduces _ _ _ hd hpo.pow hq]
  obtain ⟨t,ht⟩ := Nat.totient_dvd_of_dvd hd
  rw [ht]
  exact prime_power_multiple_period p r n t hp hpo hr' (H p r hp hr' hd)

theorem bala_odd_modulus_eventual_period (q n : ℕ) (hq : Odd q) (hn : q≤n) :
    balaOddResidue q (n+Nat.totient q)=balaOddResidue q n := by
  apply odd_modulus_period_from_local q n hq
  intro p r hp hr hd
  left
  have hqpos : 0<q := Nat.pos_of_ne_zero (by intro h; simp [h] at hq)
  have h1 : p^r≤q := Nat.le_of_dvd hqpos hd
  have h2 : 2^r≤p^r := Nat.pow_le_pow_left hp.two_le _
  have h3 : r<2^r := Nat.lt_two_pow_self
  omega

def BadOdd (q : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p%4=1 ∧ p^2∣q

theorem bala_good_odd_modulus_pure (q n : ℕ) (hq : Odd q) (hn : 1≤n) (hg : ¬BadOdd q) :
    balaOddResidue q (n+Nat.totient q)=balaOddResidue q n := by
  apply odd_modulus_period_from_local q n hq
  intro p r hp hr hd
  have hpo : Odd p := hq.of_dvd_nat ((dvd_pow_self p (by omega)).trans hd)
  have hpar := Nat.odd_iff.mp hpo
  by_cases h3 : p%4=3
  · exact Or.inr h3
  · left
    by_contra hrn
    have h2 : 2≤r := by omega
    have hd2 : p^2∣q := (pow_dvd_pow p h2).trans hd
    exact hg ⟨p,hp,by omega,hd2⟩

theorem bala_odd_modulus_pure_iff (q : ℕ) (hq : Odd q) :
    (∃ d : ℕ, 0<d ∧ ∀ n : ℕ, 1≤n → balaOddResidue q (n+d)=balaOddResidue q n) ↔ ¬BadOdd q := by
  constructor
  · intro H hbad
    obtain ⟨p,hp,h4,hdiv⟩ := hbad
    exact bala_bad_odd_modulus_no_pure_period q p hq hp h4 hdiv H
  · intro hg
    have hqpos : 0<q := Nat.pos_of_ne_zero (by intro h; simp [h] at hq)
    exact ⟨Nat.totient q,Nat.totient_pos.mpr hqpos,fun n hn =>bala_good_odd_modulus_pure q n hq hn hg⟩

end D5.S1.Recurrence.Periodic.BalaA135594.OddClassification
