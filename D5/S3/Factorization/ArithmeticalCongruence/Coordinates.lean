/- GID: D5/S3/Factorization/ArithmeticalCongruence/Coordinates
   generality: G
   mirror-B: D5/B/S3/Factorization/ArithmeticalCongruence/Coordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Congruence coordinates and atom counts in a singular arithmetical congruence monoid. -/

import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega

/-! Congruence coordinates, atom counts, and simultaneous grids for
Chapman et al., Question 3.8 (arXiv:2411.17010v1, `D5/L/Semigroups/chapman2024plengths`).
The membership decomposition is Theorem 2.1 of Baginski, Chapman and Schaeffer
(doi:10.5802/jtnb.615). -/

set_option autoImplicit false

namespace D5.S3.Factorization.ArithmeticalCongruence.Coordinates

open scoped BigOperators

/-- The nonidentity elements of the arithmetical congruence monoid. -/
def Nonunit (a b n : ℕ) : Prop := 1 < n ∧ n ≡ a [MOD b]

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

/-- A complete box of minimal-coordinate atoms fits into a power with a nonunit
cofactor. The cofactor still has the required divisibility and residue. -/
theorem simultaneous_atom_grid (d c x L : ℕ) (hd : 1 < d) (hx : 1 < x)
    (hdx : d ∣ x) (hxc : x ≡ 1 [MOD c]) (hL : 0 < L)
    (period : ∀ p ∈ x.primeFactors, p ^ L ≡ 1 [MOD c]) :
    ∃ D : ℕ, 0 < D ∧ ∀ n T : ℕ, 0 < T → D * T ^ x.primeFactors.card ≤ n →
      ∃ S : Finset ℕ, ∃ z : ℕ,
        S.card = T ^ (x.primeFactors.card - 1) ∧
        (∀ u ∈ S, (1 < u ∧ d ∣ u ∧ u ≡ 1 [MOD c]) ∧
          ¬ ∃ y w : ℕ, (1 < y ∧ d ∣ y ∧ y ≡ 1 [MOD c]) ∧
            (1 < w ∧ d ∣ w ∧ w ≡ 1 [MOD c]) ∧ y * w = u) ∧
        (1 < z ∧ d ∣ z ∧ z ≡ 1 [MOD c]) ∧ S.prod id * z = x ^ n := by
  classical
  have hd0 : d ≠ 0 := by omega
  have hx0 : x ≠ 0 := by omega
  let P := x.primeFactors
  let p := d.minFac
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ d := Nat.minFac_dvd d
  have hp : p ∈ P := Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans hdx, hx0⟩
  let N := fun y : ℕ => 1 < y ∧ d ∣ y ∧ y ≡ 1 [MOD c]
  let supported := fun y : ℕ => ∀ q ∉ P, y.factorization q = 0
  have hsx : supported x := by
    intro q hq
    rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
  have hdle := (Nat.factorization_le_iff_dvd hd0 hx0).2 hdx
  have hex : ∃ h : ℕ, ∃ y : ℕ, N y ∧ supported y ∧ y.factorization p = h :=
    ⟨x.factorization p, x, ⟨hx, hdx, hxc⟩, hsx, rfl⟩
  obtain ⟨u, hu, hus, huh⟩ := Nat.find_spec hex
  have hu0 : u ≠ 0 := by have := hu.1; omega
  have hmin (y : ℕ) (hy : N y) (hys : supported y) :
      u.factorization p ≤ y.factorization p := by
    rw [huh]
    exact Nat.find_min' hex ⟨y, hy, hys, rfl⟩
  have hpos : 0 < u.factorization p := by
    have hdpos : 0 < d.factorization p := by
      apply Nat.pos_of_ne_zero
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨hpp, hpd, hd0⟩
    exact hdpos.trans_le ((Nat.factorization_le_iff_dvd hd0 hu0).2 hu.2.1 p)
  let B := u + L
  let D := B + 1
  refine ⟨D, by dsimp [D]; omega, ?_⟩
  intro n T hT hbudget
  let Q := (P.erase p : Finset ℕ)
  let I := (q : Q) → Fin T
  let shift (t : I) := ∏ q : Q, (q : ℕ) ^ (L * (t q).val)
  let a (t : I) := u * shift t
  have hqprime (q : Q) : (q : ℕ).Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase q.property)
  have hqP (q : Q) : (q : ℕ) ∈ P := Finset.mem_of_mem_erase q.property
  have hshift0 (t : I) : shift t ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ (hqprime q).ne_zero
  have ha0 (t : I) : a t ≠ 0 := mul_ne_zero hu0 (hshift0 t)
  have haval (t : I) (q : ℕ) :
      (a t).factorization q =
        u.factorization q +
        ∑ j : Q, if (j : ℕ) = q then L * (t j).val else 0 := by
    change (u * shift t).factorization q = _
    rw [Nat.factorization_mul hu0 (hshift0 t), Finsupp.add_apply]
    congr 1
    change (∏ j : Q, (j : ℕ) ^ (L * (t j).val)).factorization q = _
    rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hqprime j).ne_zero)]
    apply Finset.sum_congr rfl
    intro j _
    rw [(hqprime j).factorization_pow, Finsupp.single_apply]
  have haval_in (t : I) (j : Q) :
      (a t).factorization j = u.factorization j + L * (t j).val := by
    rw [haval]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have hk : (k : ℕ) ≠ (j : ℕ) := fun e => hkj (Subtype.ext e)
      simp [hk]
    · simp
  have haval_out (t : I) (q : ℕ) (hq : q ∉ Q) :
      (a t).factorization q = u.factorization q := by
    rw [haval, Finset.sum_eq_zero, add_zero]
    intro j _
    have hj : (j : ℕ) ≠ q := fun e => hq (e ▸ j.property)
    simp [hj]
  have has (t : I) : supported (a t) := by
    intro q hq
    rw [haval_out t q (fun h => hq (Finset.mem_of_mem_erase h)), hus q hq]
  have haN (t : I) : N (a t) := by
    have hdiv : d ∣ a t := hu.2.1.trans (dvd_mul_right u (shift t))
    have hcong : shift t ≡ 1 [MOD c] := by
      apply Nat.ModEq.prod_one
      intro j _
      rw [pow_mul]
      simpa using (period j (hqP j)).pow (t j).val
    have hgt : 1 < a t :=
      hd.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (ha0 t)) hdiv)
    exact ⟨hgt, hdiv, by simpa [a] using hu.2.2.mul hcong⟩
  have hap (t : I) : (a t).factorization p = u.factorization p :=
    haval_out t p (by simp [Q])
  have hatom (t : I) :
      N (a t) ∧ ¬ ∃ y w : ℕ, N y ∧ N w ∧ y * w = a t := by
    refine ⟨haN t, ?_⟩
    rintro ⟨y, w, hy, hw, e⟩
    have hy0 : y ≠ 0 := by have := hy.1; omega
    have hw0 : w ≠ 0 := by have := hw.1; omega
    have hadd := Nat.factorization_mul hy0 hw0
    rw [e] at hadd
    have hys : supported y := by
      intro q hq
      have hsum := congrArg (fun f : ℕ →₀ ℕ => f q) hadd
      rw [Finsupp.add_apply, has t q hq] at hsum
      omega
    have hws : supported w := by
      intro q hq
      have hsum := congrArg (fun f : ℕ →₀ ℕ => f q) hadd
      rw [Finsupp.add_apply, has t q hq] at hsum
      omega
    have hsum := congrArg (fun f : ℕ →₀ ℕ => f p) hadd
    rw [Finsupp.add_apply, hap] at hsum
    have hy' := hmin y hy hys
    have hw' := hmin w hw hws
    omega
  have hainj : Function.Injective a := by
    intro t v e
    funext j
    have h := congrArg (fun y : ℕ => y.factorization j) e
    rw [haval_in, haval_in] at h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hL (Nat.add_left_cancel h)
  let S : Finset ℕ := Finset.univ.image a
  have hS : S.card = T ^ (P.card - 1) := by
    rw [Finset.card_image_of_injective _ hainj, Finset.card_univ]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    simp [Q, Finset.card_erase_of_mem hp]
  have hSa (v : ℕ) (hv : v ∈ S) :
      N v ∧ ¬ ∃ y w : ℕ, N y ∧ N w ∧ y * w = v := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    exact hatom t
  have hSv (v : ℕ) (hv : v ∈ S) (q : ℕ) :
      v.factorization q ≤ B * T := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    have huq := Nat.factorization_lt q hu0
    by_cases hq : q ∈ Q
    · rw [haval_in t ⟨q, hq⟩]
      have hmul := Nat.mul_le_mul_left L (Nat.le_of_lt (t ⟨q, hq⟩).isLt)
      have humul : u ≤ u * T := by
        simpa using Nat.mul_le_mul_left u hT
      dsimp [B]
      rw [Nat.add_mul]
      omega
    · rw [haval_out t q hq]
      have hBT : B ≤ B * T := by
        simpa using Nat.mul_le_mul_left B hT
      dsimp [B] at *
      omega
  have hS0 (v : ℕ) (hv : v ∈ S) : id v ≠ 0 :=
    Nat.ne_zero_of_lt ((hSa v hv).1.1)
  let U := S.prod id
  have hU0 : U ≠ 0 := Finset.prod_ne_zero_iff.mpr hS0
  have hUc : U ≡ 1 [MOD c] := Nat.ModEq.prod_one fun v hv => (hSa v hv).1.2.2
  have hU_bound (q : ℕ) : U.factorization q ≤ B * T ^ P.card := by
    have hcard : P.card - 1 + 1 = P.card :=
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p, hp⟩)
    calc
      U.factorization q = ∑ v ∈ S, v.factorization q :=
        Nat.factorization_prod_apply hS0
      _ ≤ ∑ _v ∈ S, B * T := Finset.sum_le_sum fun v hv => hSv v hv q
      _ = B * T ^ P.card := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), hS]
        conv_rhs => rw [← hcard, pow_succ]
        ac_rfl
  have hUs : supported U := by
    intro q hq
    change (S.prod id).factorization q = 0
    rw [Nat.factorization_prod_apply hS0]
    apply Finset.sum_eq_zero
    intro v hv
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    exact has t q hq
  have hTpow : 1 ≤ T ^ P.card := Nat.one_le_pow _ _ hT
  have hbudget' : B * T ^ P.card + 1 ≤ n := by
    change (B + 1) * T ^ P.card ≤ n at hbudget
    rw [Nat.add_mul, one_mul] at hbudget
    omega
  have hdiv : d * U ∣ x ^ n := by
    apply (Nat.factorization_le_iff_dvd (mul_ne_zero hd0 hU0) (pow_ne_zero _ hx0)).1
    intro q
    rw [Nat.factorization_mul hd0 hU0, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases hq : q ∈ P
    · have hxq : 1 ≤ x.factorization q := by
        apply Nat.pos_of_ne_zero
        rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
      have hUq := hU_bound q
      have hxmul := Nat.mul_le_mul_left (B * T ^ P.card) hxq
      have hnmul := Nat.mul_le_mul_right (x.factorization q) hbudget'
      rw [mul_one] at hxmul
      rw [Nat.add_mul, one_mul] at hnmul
      exact (Nat.add_le_add (hdle q) (hUq.trans hxmul)).trans
        ((Nat.add_comm _ _) ▸ hnmul)
    · rw [hUs q hq, hsx q hq, mul_zero, add_zero]
      simpa [hsx q hq] using hdle q
  obtain ⟨k, hk⟩ := hdiv
  let z := d * k
  have heq : U * z = x ^ n := by rw [hk]; dsimp [z, U]; ac_rfl
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, mul_zero] at heq
    exact pow_ne_zero n hx0 heq.symm
  have hzd : d ∣ z := dvd_mul_right d k
  have hz : 1 < z := hd.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hz0) hzd)
  have hzc : z ≡ 1 [MOD c] := by
    have h := hUc.mul (Nat.ModEq.refl z)
    rw [heq, one_mul] at h
    exact h.symm.trans (by simpa using hxc.pow n)
  exact ⟨S, z, hS, hSa, ⟨hz, hzd, hzc⟩, heq⟩

private theorem exists_grid_width (n D r : ℕ) (hDn : D ≤ n)
    (hD : 0 < D) (hr : 0 < r) :
    ∃ T : ℕ, 0 < T ∧ D * T ^ r ≤ n ∧ n < D * (T + 1) ^ r := by
  let T := Nat.nthRoot r (n / D)
  have hT : 0 < T := (Nat.le_nthRoot_iff hr.ne').2 (by
    simpa only [one_pow] using (Nat.le_div_iff_mul_le hD).2 (by simpa using hDn))
  exact ⟨T, hT,
    by simpa only [mul_comm D] using
      (Nat.le_div_iff_mul_le hD).1 (Nat.pow_nthRoot_le (Or.inl hr.ne') (a := n / D)),
    by simpa only [mul_comm D] using
      (Nat.div_lt_iff_lt_mul hD).1 (Nat.lt_pow_nthRoot_add_one hr.ne' (n / D))⟩

/-- A grid lower bound and a light-heavy counting bound give both growth
inequalities over the naturals. -/
theorem support_power_bounds_of_grid (K : ℕ → ℕ) (r D C W : ℕ)
    (hr : 0 < r) (hD : 0 < D)
    (lower : ∀ n T : ℕ, 0 < T → D * T ^ r ≤ n → T ^ (r - 1) ≤ K n)
    (upper : ∀ n T : ℕ, ∃ heavy : ℕ,
      K n ≤ C * (T + 1) ^ (r - 1) + heavy ∧ T * heavy ≤ n * W) :
    ∃ C₁ C₂ N : ℕ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < N ∧ ∀ n : ℕ, N ≤ n →
      n ^ (r - 1) ≤ C₁ * (K n) ^ r ∧ (K n) ^ r ≤ C₂ * n ^ (r - 1) := by
  rcases eq_or_ne r 1 with rfl | hr1
  · refine ⟨1, C + 1, D, by decide, Nat.succ_pos _, hD, ?_⟩
    intro n hn
    have hlo := lower n 1 (by decide) (by simpa using hn)
    obtain ⟨heavy, hcount, hbudget⟩ := upper n (n * W + 1)
    have hzero : heavy = 0 := by
      by_contra hne
      have hle := Nat.mul_le_mul_left (n * W + 1) (Nat.pos_of_ne_zero hne)
      change (n * W + 1) * 1 ≤ (n * W + 1) * heavy at hle
      rw [mul_one] at hle
      omega
    simp only [Nat.sub_self, pow_zero, pow_one, mul_one, one_mul, add_zero, hzero] at *
    exact ⟨hlo, hcount.trans (Nat.le_succ _)⟩
  · let s := r - 1
    let A := D * 2 ^ r
    let B := C * 2 ^ s + A * W + 1
    have hA : 0 < A := Nat.mul_pos hD (pow_pos (by decide) _)
    have hB : 0 < B := Nat.succ_pos _
    refine ⟨A ^ s, B ^ r, D, pow_pos hA _, pow_pos hB _, hD, ?_⟩
    intro n hn
    obtain ⟨T, hT, hTbudget, hTmax⟩ := exists_grid_width n D r hn hD hr
    have hTplus : T + 1 ≤ 2 * T := by omega
    have hn_upper : n ≤ A * T ^ r := by
      calc
        n ≤ D * (T + 1) ^ r := hTmax.le
        _ ≤ D * (2 * T) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTplus _)
        _ = A * T ^ r := by rw [mul_pow, mul_assoc]
    have hlo : T ^ s ≤ K n := lower n T hT hTbudget
    have hbox : T ^ r ≤ n := by
      have hle := Nat.mul_le_mul_right (T ^ r) hD
      change 1 * T ^ r ≤ D * T ^ r at hle
      rw [one_mul] at hle
      exact hle.trans hTbudget
    have hsr : s + 1 = r := Nat.sub_add_cancel hr
    obtain ⟨heavy, hcount, hbudget⟩ := upper n T
    have hheavy : heavy ≤ (A * W) * T ^ s := by
      apply Nat.le_of_mul_le_mul_left _ hT
      calc
        T * heavy ≤ n * W := hbudget
        _ ≤ (A * T ^ r) * W := Nat.mul_le_mul_right W hn_upper
        _ = T * (A * W * T ^ s) := by
          conv_lhs => rw [← hsr, pow_succ]
          ac_rfl
    have hhi : K n ≤ B * T ^ s := by
      calc
        K n ≤ C * (T + 1) ^ s + heavy := hcount
        _ ≤ C * (2 * T) ^ s + (A * W) * T ^ s :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTplus _)) hheavy
        _ = (C * 2 ^ s + A * W) * T ^ s := by simp only [mul_pow, Nat.add_mul, mul_assoc]
        _ ≤ B * T ^ s := Nat.mul_le_mul_right _ (Nat.le_succ _)
    constructor
    · calc
        n ^ s ≤ (A * T ^ r) ^ s := Nat.pow_le_pow_left hn_upper _
        _ = A ^ s * (T ^ s) ^ r := by rw [mul_pow, ← pow_mul, Nat.mul_comm r s, pow_mul]
        _ ≤ A ^ s * (K n) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo _)
    · calc
        (K n) ^ r ≤ (B * T ^ s) ^ r := Nat.pow_le_pow_left hhi _
        _ = B ^ r * (T ^ r) ^ s := by rw [mul_pow, ← pow_mul, Nat.mul_comm s r, pow_mul]
        _ ≤ B ^ r * n ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbox _)

end D5.S3.Factorization.ArithmeticalCongruence.Coordinates
