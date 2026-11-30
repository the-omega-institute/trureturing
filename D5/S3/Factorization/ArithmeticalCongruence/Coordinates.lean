/- GID: D5/S3/Factorization/ArithmeticalCongruence/Coordinates
   generality: G
   mirror-B: D5/B/S3/Factorization/ArithmeticalCongruence/Coordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: Congruence coordinates and atom counts in a singular arithmetical congruence monoid. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! The membership and atom-counting steps for Chapman et al., Question 3.8
(arXiv:2411.17010v1). The membership decomposition is Theorem 2.1 of
Baginski, Chapman and Schaeffer (doi:10.5802/jtnb.615). -/

namespace D5.S3.Factorization.ArithmeticalCongruence.Coordinates

/-- The nonidentity elements of the arithmetical congruence monoid. -/
def Nonunit (a b n : ℕ) : Prop := 1 < n ∧ n ≡ a [MOD b]

/-- The positive natural numbers in the idempotent residue class, with identity adjoined. -/
def acm (a b : ℕ) (hidem : a * a ≡ a [MOD b]) : Submonoid ℕ where
  carrier := {n | n = 1 ∨ Nonunit a b n}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro y z (rfl | hy) (rfl | hz)
    · exact Or.inl rfl
    · rw [one_mul]
      exact Or.inr hz
    · rw [mul_one]
      exact Or.inr hy
    · exact Or.inr ⟨one_lt_mul_of_le_of_lt hy.1.le hz.1, (hy.2.mul hz.2).trans hidem⟩

/-- A nonidentity element that has no splitting into two nonidentity elements. -/
def Atom (a b n : ℕ) : Prop :=
  Nonunit a b n ∧ ¬ ∃ y z, Nonunit a b y ∧ Nonunit a b z ∧ n = y * z

variable {a b n x : ℕ}

/-- An idempotent residue is zero modulo its gcd with the modulus and one
modulo the complementary coprime factor. -/
theorem singular_split (ha : 0 < a) (hb : 0 < b) (hidem : a * a ≡ a [MOD b]) :
    (a.gcd b).Coprime (b / a.gcd b) ∧ a ≡ 1 [MOD b / a.gcd b] := by
  have hacop : a.Coprime (a - 1) :=
    (Nat.coprime_self_sub_right ha).2 (Nat.coprime_one_right a)
  have hdiv : b ∣ a * (a - 1) := by
    simpa [Nat.mul_sub_left_distrib] using hidem.symm.dvd'
  have hmul : a.gcd b * b.gcd (a - 1) = b := by
    rw [Nat.gcd_comm a b]
    exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hacop).2 hdiv
  have hc : b / a.gcd b = b.gcd (a - 1) :=
    Nat.div_eq_of_eq_mul_left (Nat.gcd_pos_of_pos_right _ hb) (by simpa [mul_comm] using hmul.symm)
  rw [hc]
  exact ⟨(hacop.coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right
      (Nat.gcd_dvd_right _ _),
    ((Nat.modEq_iff_dvd' ha).2 (Nat.gcd_dvd_right _ _)).symm⟩

/-- A nonunit in a singular ACM is a positive multiple of the gcd with
residue one modulo the complementary factor. -/
theorem nonunit_iff (ha : 0 < a) (hb : 0 < b) (hidem : a * a ≡ a [MOD b])
    (hd : 1 < a.gcd b) :
    Nonunit a b n ↔ 0 < n ∧ a.gcd b ∣ n ∧ n ≡ 1 [MOD b / a.gcd b] := by
  obtain ⟨hcop, hres⟩ := singular_split ha hb hidem
  have hda : a.gcd b ∣ a := Nat.gcd_dvd_left _ _
  have hdb : a.gcd b ∣ b := Nat.gcd_dvd_right _ _
  have hmul : a.gcd b * (b / a.gcd b) = b := Nat.mul_div_cancel' hdb
  constructor
  · intro hn
    exact ⟨Nat.zero_lt_of_lt hn.1, (hn.2.dvd_iff hdb).2 hda,
      (hn.2.of_dvd (Nat.div_dvd_of_dvd hdb)).trans hres⟩
  · rintro ⟨hn, hdn, hnc⟩
    refine ⟨hd.trans_le (Nat.le_of_dvd hn hdn), ?_⟩
    rw [← hmul]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1
      ⟨hdn.modEq_zero_nat.trans hda.zero_modEq_nat, hnc.trans hres.symm⟩

/-- An integer quotient by an ACM nonunit is again an ACM nonunit
when the quotient is divisible by the required gcd. -/
theorem nonunit_of_mul {y z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hidem : a * a ≡ a [MOD b]) (hd : 1 < a.gcd b) (hy : Nonunit a b y)
    (hyz : Nonunit a b (y * z)) (hz : a.gcd b ∣ z) : Nonunit a b z := by
  have hy' := (nonunit_iff ha hb hidem hd).1 hy
  have hyz' := (nonunit_iff ha hb hidem hd).1 hyz
  refine (nonunit_iff ha hb hidem hd).2 ⟨Nat.pos_of_ne_zero (fun hz0 => hyz'.1.ne' (by simp [hz0])), hz, ?_⟩
  simpa only [one_mul] using (hy'.2.2.mul_right z).symm.trans hyz'.2.2

/-- Euler's totient of the complementary modulus gives one common positive
period for the primes of the fixed nonunit, including the required primes. -/
theorem supported_prime_period (ha : 0 < a) (hb : 0 < b) (hidem : a * a ≡ a [MOD b])
    (hd : 1 < a.gcd b) (hx : Nonunit a b x) :
    0 < Nat.totient (b / a.gcd b) ∧ (a.gcd b).primeFactors ⊆ x.primeFactors ∧
      ∀ p ∈ x.primeFactors, p ^ Nat.totient (b / a.gcd b) ≡ 1 [MOD b / a.gcd b] := by
  obtain ⟨hxpos, hdx, hres⟩ := (nonunit_iff ha hb hidem hd).1 hx
  have hcop : x.Coprime (b / a.gcd b) :=
    Nat.coprime_of_mul_modEq_one 1 (by simpa only [mul_one] using hres)
  have hc : 0 < b / a.gcd b :=
    Nat.div_pos (Nat.gcd_le_right _ hb) (Nat.gcd_pos_of_pos_right _ hb)
  refine ⟨Nat.totient_pos.mpr hc, Nat.primeFactors_mono hdx hxpos.ne', ?_⟩
  intro p hp
  exact Nat.ModEq.pow_totient (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))

/-- Removing a residue-one power of the required gcd would split an atom
if all required coordinates were at least the displayed thresholds. -/
theorem atom_bounded_coordinate {L : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hidem : a * a ≡ a [MOD b]) (hd : 1 < a.gcd b)
    (hL : 0 < L ∧ (a.gcd b) ^ L ≡ 1 [MOD b / a.gcd b]) (hn : Atom a b n) :
    ∃ p ∈ (a.gcd b).primeFactors, n.factorization p < (L + 1) * (a.gcd b).factorization p := by
  let d := a.gcd b
  have hdpos : 0 < d := Nat.zero_lt_of_lt hd
  have hn0 : n ≠ 0 := (Nat.zero_lt_of_lt hn.1.1).ne'
  by_contra! h
  have hdvd : d ^ (L + 1) ∣ n := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hdpos.ne') hn0).1
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    by_cases hp : p ∈ d.primeFactors
    · exact h p hp
    · have hp0 : d.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
      simp [hp0]
  obtain ⟨v, hv⟩ := hdvd
  have hm : n = d ^ L * (d * v) := by simpa only [pow_succ, mul_assoc] using hv
  have hleft : Nonunit a b (d ^ L) :=
    (nonunit_iff ha hb hidem hd).2
      ⟨pow_pos hdpos _, dvd_pow_self _ hL.1.ne', hL.2⟩
  have hright : Nonunit a b (d * v) :=
    nonunit_of_mul ha hb hidem hd hleft (hm ▸ hn.1) (dvd_mul_right _ _)
  exact hn.2 ⟨_, _, hleft, hright, hm⟩

/-- At most one bounded coordinate is needed to reduce the exponent in the
count by one. The coefficient sums the widths of the required-prime slabs. -/
theorem card_supported_atoms_le (ha : 0 < a) (hb : 0 < b) (hidem : a * a ≡ a [MOD b])
    (hd : 1 < a.gcd b) (hx : Nonunit a b x) (S : Finset ℕ) (T : ℕ)
    (hS : ∀ n ∈ S, Atom a b n ∧ n.primeFactors ⊆ x.primeFactors ∧
      n.primeFactorsList.length ≤ T) :
    S.card ≤ (∑ p ∈ (a.gcd b).primeFactors,
      (Nat.totient (b / a.gcd b) + 1) * (a.gcd b).factorization p) *
        (T + 1) ^ (x.primeFactors.card - 1) := by
  classical
  let d := a.gcd b
  let L := Nat.totient (b / d)
  let width (p : ℕ) := (L + 1) * d.factorization p
  let slab (p : ℕ) := S.filter fun n => n.factorization p < width p
  obtain ⟨hL, hsubset, _⟩ := supported_prime_period ha hb hidem hd hx
  have hdPeriod : d ^ L ≡ 1 [MOD b / d] :=
    Nat.ModEq.pow_totient (singular_split ha hb hidem).1
  have hcover : S ⊆ d.primeFactors.biUnion slab := by
    intro n hn
    obtain ⟨p, hp, hnp⟩ :=
      atom_bounded_coordinate ha hb hidem hd ⟨hL, hdPeriod⟩ (hS n hn).1
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hn, hnp⟩⟩
  have hslab (p : ℕ) (hp : p ∈ d.primeFactors) :
      (slab p).card ≤ width p * (T + 1) ^ (x.primeFactors.card - 1) := by
    let remaining := x.primeFactors.erase p
    have hmem (u : ↥(slab p)) : Atom a b u ∧
        (u : ℕ).primeFactors ⊆ x.primeFactors ∧ (u : ℕ).primeFactorsList.length ≤ T :=
      hS u (Finset.mem_filter.mp u.property).1
    let encode (u : ↥(slab p)) : Fin (width p) × (↥remaining → Fin (T + 1)) :=
      (⟨(u : ℕ).factorization p, (Finset.mem_filter.mp u.property).2⟩,
        fun q => ⟨(u : ℕ).factorization q, Nat.lt_succ_of_le (by
          rw [← Nat.primeFactorsList_count_eq]
          exact (List.count_le_length).trans (hmem u).2.2)⟩)
    have hinj : Function.Injective encode := by
      intro u v huv
      apply Subtype.ext
      apply Nat.eq_of_factorization_eq (Nat.zero_lt_of_lt (hmem u).1.1.1).ne'
        (Nat.zero_lt_of_lt (hmem v).1.1.1).ne'
      intro q
      by_cases hqp : q = p
      · subst q
        exact congrArg (fun pair => (pair.1 : ℕ)) huv
      by_cases hq : q ∈ x.primeFactors
      · let j : ↥remaining := ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩⟩
        exact congrArg (fun pair => (pair.2 j : ℕ)) huv
      · have hzero (w : ↥(slab p)) : (w : ℕ).factorization q = 0 := by
          apply Finsupp.notMem_support_iff.mp
          rw [Nat.support_factorization]
          exact fun hw => hq ((hmem w).2.1 hw)
        rw [hzero u, hzero v]
    simpa [remaining, Fintype.card_fun, Finset.card_erase_of_mem (hsubset hp)] using
      Fintype.card_le_of_injective encode hinj
  calc
    S.card ≤ (d.primeFactors.biUnion slab).card := Finset.card_le_card hcover
    _ ≤ ∑ p ∈ d.primeFactors, (slab p).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ d.primeFactors, width p * (T + 1) ^ (x.primeFactors.card - 1) :=
      Finset.sum_le_sum hslab
    _ = _ := (Finset.sum_mul ..).symm

end D5.S3.Factorization.ArithmeticalCongruence.Coordinates
