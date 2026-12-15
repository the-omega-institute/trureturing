/- GID: D5/S1/Digit/Admissibility/WuLouMixedZeroFreePINNLengths
   generality: I
   mirror-B: D5/B/S1/Digit/Admissibility/WuLouMixedZeroFreePINNLengths
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: [D5/S1/Digit/Admissibility/WuLouPermutationInvariantNivenDigitSum]
   utility: none
   digest: Classifies the lengths from ten onward of mixed zero-free decimal PINNs. -/
import D5.S1.Digit.Admissibility.WuLouPermutationInvariantNivenDigitSum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S1.Digit.Admissibility.WuLouPermutationInvariantNivenDigitSum.DecimalPINN

private def ZeroFree (d : DecimalPINN) : Prop := ∀ a ∈ d.digits, 0 < a

private def Mixed (d : DecimalPINN) : Prop := ∃ a ∈ d.digits, ∃ b ∈ d.digits, a ≠ b

private def MixedZeroFreeAtLength (d : DecimalPINN) (k : Nat) : Prop :=
  d.digits.length = k ∧ d.ZeroFree ∧ d.Mixed

private def digitGcd (digits : List Nat) : Nat := digits.foldr Nat.gcd 0

private theorem dvd_digitGcd_iff (c : Nat) (digits : List Nat) :
    c ∣ digitGcd digits ↔ ∀ a ∈ digits, c ∣ a := by
  induction digits with
  | nil => simp [digitGcd]
  | cons a rest ih =>
    change c ∣ Nat.gcd a (digitGcd rest) ↔ ∀ x ∈ a :: rest, c ∣ x
    simp [Nat.dvd_gcd_iff, ih]

private theorem digitGcd_pos (d : DecimalPINN) : 0 < digitGcd d.digits := by
  have hdiv := (dvd_digitGcd_iff (digitGcd d.digits) d.digits).mp
    (dvd_refl _) _ (List.getLast_mem d.nonempty)
  exact Nat.pos_of_ne_zero (fun hg => d.leading_ne_zero
    (Nat.zero_dvd.mp (hg ▸ hdiv)))

private theorem digitGcd_map_mul (g : Nat) (digits : List Nat) :
    digitGcd (digits.map (g * ·)) = g * digitGcd digits := by
  induction digits with
  | nil => simp [digitGcd]
  | cons a rest ih =>
    change Nat.gcd (g * a) (digitGcd (rest.map (g * ·))) =
      g * Nat.gcd a (digitGcd rest)
    rw [ih, Nat.gcd_mul_left]

private theorem sum_map_mul (g : Nat) (digits : List Nat) :
    (digits.map (g * ·)).sum = g * digits.sum := by
  induction digits with
  | nil => simp
  | cons a rest ih => simp [ih, Nat.mul_add]

private theorem ofDigits_map_mul (g : Nat) (digits : List Nat) :
    Nat.ofDigits 10 (digits.map (g * ·)) = g * Nat.ofDigits 10 digits := by
  induction digits with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, ih, Nat.mul_add]
    ac_rfl

private theorem map_div_mul_digitGcd (digits : List Nat) :
    ((digits.map (· / digitGcd digits)).map (digitGcd digits * ·)) = digits := by
  rw [List.map_map]
  calc
    _ = digits.map id := List.map_congr_left
      (fun a ha => Nat.mul_div_cancel' ((dvd_digitGcd_iff _ _).mp (dvd_refl _) a ha))
    _ = digits := by simp

private def normalize (d : DecimalPINN) (hz : d.ZeroFree) : DecimalPINN := by
  let g := digitGcd d.digits
  let digits := d.digits.map (· / g)
  have hscaled : digits.map (g * ·) = d.digits := map_div_mul_digitGcd d.digits
  have hpositive : ∀ a ∈ digits, 0 < a := by
    intro a ha
    have hmem : g * a ∈ d.digits :=
      hscaled ▸ List.mem_map.mpr ⟨a, ha, rfl⟩
    exact Nat.pos_of_ne_zero (fun ha0 => (Nat.ne_of_gt (hz _ hmem)) (by simp [ha0]))
  have hne : digits ≠ [] := by simpa [digits] using d.nonempty
  refine ⟨digits, hne, (Nat.ne_of_gt (hpositive _ (List.getLast_mem hne))), ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact lt_of_le_of_lt (Nat.div_le_self ..) (d.digit_lt_ten b hb)
  · intro e he
    have hp : (e.map (g * ·)).Perm d.digits := hscaled ▸ he.map (g * ·)
    have hd := d.permutation_divisibility _ hp
    rw [ofDigits_map_mul, ← hscaled, sum_map_mul] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (digitGcd_pos d) hd

private theorem normalize_digits (d : DecimalPINN) (hz : d.ZeroFree) :
    (d.normalize hz).digits = d.digits.map (· / digitGcd d.digits) := rfl

private theorem normalize_scale (d : DecimalPINN) (hz : d.ZeroFree) :
    ((d.normalize hz).digits.map (digitGcd d.digits * ·)) = d.digits :=
  map_div_mul_digitGcd d.digits

private theorem normalize_digitGcd (d : DecimalPINN) (hz : d.ZeroFree) :
    digitGcd (d.normalize hz).digits = 1 := by
  apply Nat.eq_of_mul_eq_mul_left (digitGcd_pos d)
  rw [← digitGcd_map_mul, normalize_scale, Nat.mul_one]

private theorem normalize_no_common_divisor (d : DecimalPINN) (hz : d.ZeroFree)
    (m : Nat) (hm : ∀ a ∈ (d.normalize hz).digits, m ∣ a) : m = 1 := by
  have hgcd := (dvd_digitGcd_iff m (d.normalize hz).digits).mpr hm
  rw [d.normalize_digitGcd hz] at hgcd
  exact Nat.dvd_one.mp hgcd

private theorem normalize_preservesAtLength (d : DecimalPINN) {k : Nat}
    (h : d.MixedZeroFreeAtLength k) :
    (d.normalize h.2.1).MixedZeroFreeAtLength k := by
  have hscale := d.normalize_scale h.2.1
  refine ⟨by simpa [normalize_digits] using h.1, ?_, ?_⟩
  · intro a ha
    have hmem : digitGcd d.digits * a ∈
        (d.normalize h.2.1).digits.map (digitGcd d.digits * ·) :=
      List.mem_map.mpr ⟨a, ha, rfl⟩
    rw [hscale] at hmem
    exact Nat.pos_of_ne_zero (fun ha0 => (Nat.ne_of_gt (h.2.1 _ hmem)) (by simp [ha0]))
  · obtain ⟨a, ha, b, hb, hab⟩ := h.2.2
    rw [← hscale] at ha hb
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    exact ⟨a', ha', b', hb', fun he => hab (congrArg (digitGcd d.digits * ·) he)⟩

end D5.S1.Digit.Admissibility.WuLouPermutationInvariantNivenDigitSum.DecimalPINN

namespace D5.S1.Digit.Admissibility.WuLouMixedZeroFreePINNLengths

open D5.S1.Digit.Admissibility.WuLouPermutationInvariantNivenDigitSum (DecimalPINN)

section Necessity

local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private theorem length_le_sum (ds : List ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
    ds.length ≤ ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := hpos d (by simp)
    have ht := ih (fun e he => hpos e (by simp [he]))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem length_lt_sum (ds : List ℕ) (hpos : ∀ d ∈ ds, 0 < d)
    (hlarge : ∃ d ∈ ds, 1 < d) : ds.length < ds.sum := by
  induction ds with
  | nil => simp at hlarge
  | cons d ds ih =>
    have hd := hpos d (by simp)
    have htail : ∀ e ∈ ds, 0 < e := fun e he => hpos e (by simp [he])
    obtain ⟨e, he, helarge⟩ := hlarge
    simp only [List.mem_cons] at he
    simp only [List.length_cons, List.sum_cons]
    rcases he with rfl | he
    · have := length_le_sum ds htail
      omega
    · have := ih htail ⟨e, he, helarge⟩
      omega

private theorem common_residue {p : ℕ} {ds : List ℕ} {a : ℕ} (ha : a ∈ ds)
    (hdiff : ∀ d ∈ ds, ∀ e ∈ ds, p ∣ e - d) :
    ∀ d ∈ ds, (d : ZMod p) = (a : ZMod p) := by
  intro d hd
  have hmod : d ≡ a [MOD p] := by
    rcases le_total d a with h | h
    · exact Nat.modEq_of_dvd' h (hdiff d hd a ha)
    · exact (Nat.modEq_of_dvd' h (hdiff a ha d hd)).symm
  simpa only [ZMod.natCast_eq_natCast_iff] using hmod

private theorem cast_sum_eq {p : ℕ} (ds : List ℕ) (c : ZMod p)
    (h : ∀ d ∈ ds, (d : ZMod p) = c) :
    (ds.sum : ZMod p) = c * (ds.length : ZMod p) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      h d (by simp), ih (fun e he => h e (by simp [he]))]
    ring

open scoped BigOperators in
private theorem cast_value_eq {p : ℕ} (ds : List ℕ) (c : ZMod p)
    (h : ∀ d ∈ ds, (d : ZMod p) = c) :
    ((Nat.ofDigits 10 ds : ℕ) : ZMod p) =
      c * ∑ i ∈ Finset.range ds.length, (10 : ZMod p) ^ i := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons d ds ih =>
    rw [Nat.ofDigits_cons, List.length_cons, Nat.cast_add, Nat.cast_mul,
      h d (by simp), ih (fun e he => h e (by simp [he])),
      Finset.sum_range_succ']
    simp only [Nat.cast_ofNat, pow_zero, pow_succ', ← Finset.mul_sum]
    ring

private theorem residue_length {p : ℕ} [Fact p.Prime] {ds : List ℕ} {a : ℕ}
    (hp : p ∣ ds.sum)
    (hprimitive : ∀ m : ℕ, (∀ d ∈ ds, m ∣ d) → m = 1)
    (hresidue : ∀ d ∈ ds, (d : ZMod p) = (a : ZMod p)) :
    (a : ZMod p) ≠ 0 ∧ p ∣ ds.length := by
  have ha : (a : ZMod p) ≠ 0 := by
    intro haz
    have hp1 := hprimitive p (fun d hd =>
      (ZMod.natCast_eq_zero_iff d p).mp ((hresidue d hd).trans haz))
    exact (Fact.out : p.Prime).ne_one hp1
  have hsum := (ZMod.natCast_eq_zero_iff ds.sum p).mpr hp
  rw [cast_sum_eq ds (a : ZMod p) hresidue] at hsum
  exact ⟨ha, (ZMod.natCast_eq_zero_iff ds.length p).mp ((mul_eq_zero.mp hsum).resolve_left ha)⟩

private theorem order_ten_mod_seven : orderOf (10 : ZMod 7) = 6 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide : 0 < 6) (by decide)
  intro p hp hdiv
  change p ∣ 2 * 3 at hdiv
  rcases hp.dvd_mul.mp hdiv with h₂ | h₃
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂
    decide
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h₃
    decide

open scoped BigOperators in
private theorem six_dvd_length {ds : List ℕ} {a : ℕ}
    (hvalue : 7 ∣ (Nat.ofDigits 10 ds : ℕ)) (ha : (a : ZMod 7) ≠ 0)
    (hresidue : ∀ d ∈ ds, (d : ZMod 7) = (a : ZMod 7)) : 6 ∣ ds.length := by
  have hz := (ZMod.natCast_eq_zero_iff _ 7).mpr hvalue
  rw [cast_value_eq ds (a : ZMod 7) hresidue] at hz
  have hrep := (mul_eq_zero.mp hz).resolve_left ha
  have hpow := geom_sum_mul (10 : ZMod 7) ds.length
  rw [hrep, zero_mul] at hpow
  rw [← order_ten_mod_seven, orderOf_dvd_iff_pow_eq_one]
  exact sub_eq_zero.mp hpow.symm

/-- Necessary lengths for a mixed primitive positive decimal digit list after the swap reduction. -/
private theorem primitive_mixed_lengths
    (ds : List ℕ) (hlen : 10 ≤ ds.length)
    (hpos : ∀ d ∈ ds, 0 < d)
    (hmixed : ∃ a ∈ ds, ∃ b ∈ ds, a ≠ b)
    (hprimitive : ∀ m : ℕ, (∀ d ∈ ds, m ∣ d) → m = 1)
    (hvalue : ds.sum ∣ (Nat.ofDigits 10 ds : ℕ))
    (hswap : ∀ a ∈ ds, ∀ b ∈ ds, ds.sum ∣ 9 * (b - a))
    (hsum : ds.sum = 21 ∨ ds.sum = 27 ∨ ds.sum = 63) :
    ds.length = 12 ∨ ds.length = 15 ∨ ds.length = 18 ∨
      ds.length = 21 ∨ ds.length = 24 ∨ ds.length = 42 := by
  obtain ⟨a, ha, b, hb, hab⟩ := hmixed
  have hle := length_le_sum ds hpos
  by_cases h27 : ds.sum = 27
  · have hdiff : ∀ d ∈ ds, ∀ e ∈ ds, 3 ∣ e - d := by
      intro d hd e he
      have hs := hswap d hd e he
      rw [h27] at hs
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 9)).mp hs
    have hres := common_residue ha hdiff
    have hp : 3 ∣ ds.sum := h27 ▸ (by decide : 3 ∣ 27)
    have h3 := (residue_length hp hprimitive hres).2
    have hlarge : ∃ d ∈ ds, 1 < d := by
      by_cases ha1 : 1 < a
      · exact ⟨a, ha, ha1⟩
      · exact ⟨b, hb, by have := hpos a ha; have := hpos b hb; omega⟩
    have hlt := length_lt_sum ds hpos hlarge
    omega
  · have hp : 7 ∣ ds.sum := by
      rcases hsum with h21 | h27' | h63
      · rw [h21]; decide
      · exact False.elim (h27 h27')
      · rw [h63]; decide
    have hdiff : ∀ d ∈ ds, ∀ e ∈ ds, 7 ∣ e - d := by
      intro d hd e he
      exact (show Nat.Coprime 7 9 by decide).dvd_of_dvd_mul_left
        (hp.trans (hswap d hd e he))
    have hres := common_residue ha hdiff
    obtain ⟨haz, h7⟩ := residue_length hp hprimitive hres
    have h6 := six_dvd_length (hp.trans hvalue) haz hres
    have hub : ds.length ≤ 63 := by omega
    omega

private theorem swap_divisibility {ds : List ℕ}
    (hperm : ∀ e : List ℕ, e.Perm ds → ds.sum ∣ (Nat.ofDigits 10 e : ℕ)) :
    ∀ a ∈ ds, ∀ b ∈ ds, ds.sum ∣ 9 * (b - a) := by
  intro a ha b hb
  by_cases hab : a < b
  · have hb' : b ∈ ds.erase a :=
      (List.mem_erase_of_ne (ne_of_gt hab)).mpr hb
    let rest := (ds.erase a).erase b
    have hp : ds.Perm (a :: b :: rest) :=
      (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a)
    have h₁ := hperm _ hp.symm
    have h₂ := hperm _ ((List.Perm.swap a b rest).trans hp.symm)
    have hdiff := Nat.dvd_sub h₁ h₂
    have heq : (Nat.ofDigits 10 (a :: b :: rest) : ℕ) -
        Nat.ofDigits 10 (b :: a :: rest) = 9 * (b - a) := by
      simp only [Nat.ofDigits_cons]
      omega
    rwa [heq] at hdiff
  · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hab)]

private theorem coprime_sum_ten {ds : List ℕ}
    (hprimitive : ∀ m : ℕ, (∀ d ∈ ds, m ∣ d) → m = 1)
    (hperm : ∀ e : List ℕ, e.Perm ds → ds.sum ∣ (Nat.ofDigits 10 e : ℕ)) :
    Nat.Coprime ds.sum 10 := by
  have hcommon {p : ℕ} (hbase : p ∣ 10) (hp : p ∣ ds.sum) : p = 1 := by
    apply hprimitive p
    intro d hd
    have hv := hp.trans (hperm _ (List.perm_cons_erase hd).symm)
    rw [Nat.ofDigits_cons] at hv
    simpa using Nat.dvd_sub hv
      (dvd_mul_of_dvd_left hbase (Nat.ofDigits 10 (ds.erase d) : ℕ))
  have h₂ : Nat.Coprime ds.sum 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr (fun h =>
      (by decide : (2 : ℕ) ≠ 1) (hcommon (by decide) h))).symm
  have h₅ : Nat.Coprime ds.sum 5 :=
    ((Nat.prime_five.coprime_iff_not_dvd).mpr (fun h =>
      (by decide : (5 : ℕ) ≠ 1) (hcommon (by decide) h))).symm
  exact h₂.mul_right h₅

private theorem classify_swap_divisor {s delta : ℕ}
    (hpos : 0 < delta) (hlt : delta < 9) (hs : 10 ≤ s)
    (hcop : Nat.Coprime s 10) (hdvd : s ∣ 9 * delta) :
    s = 21 ∨ s = 27 ∨ s = 63 := by
  have h₂ : Nat.Coprime s 2 := hcop.of_dvd_right (by decide)
  have h₅ : Nat.Coprime s 5 := hcop.of_dvd_right (by decide)
  -- The factors of 2 and 5 in the digit gap can be cancelled.
  have hgap : delta ∣ 40 ∨ delta ∣ 6 ∨ delta = 7 := by
    interval_cases delta
    · exact Or.inl ⟨40, rfl⟩
    · exact Or.inl ⟨20, rfl⟩
    · exact Or.inr (Or.inl ⟨2, rfl⟩)
    · exact Or.inl ⟨10, rfl⟩
    · exact Or.inl ⟨8, rfl⟩
    · exact Or.inr (Or.inl dvd_rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨5, rfl⟩
  rcases hgap with h₄₀ | h₆ | rfl
  · have hcop40 : Nat.Coprime s 40 := (h₂.pow_right 3).mul_right h₅
    have hs9 : s ∣ 9 :=
      hcop40.dvd_of_dvd_mul_right (hdvd.trans (Nat.mul_dvd_mul_left 9 h₄₀))
    have := Nat.le_of_dvd (by decide : 0 < 9) hs9
    omega
  · have hs27 : s ∣ 27 :=
      h₂.dvd_of_dvd_mul_right (hdvd.trans (Nat.mul_dvd_mul_left 9 h₆))
    obtain ⟨q, hq⟩ := hs27
    have hq_le : q ≤ 2 := by
      have := Nat.mul_le_mul_right q hs
      omega
    have hq_odd := Nat.odd_iff.mp (Nat.Odd.of_mul_right (hq ▸ (by decide : Odd 27)))
    have hq_one : q = 1 := by omega
    exact Or.inr (Or.inl (by simpa [hq_one] using hq.symm))
  · obtain ⟨q, hq⟩ := hdvd
    change 63 = s * q at hq
    have hq_le : q ≤ 6 := by
      have := Nat.mul_le_mul_right q hs
      omega
    have hq_odd := Nat.odd_iff.mp (Nat.Odd.of_mul_right (hq ▸ (by decide : Odd 63)))
    have hq_dvd : q ∣ 63 := hq.symm ▸ Nat.dvd_mul_left q s
    have hq_not_five : ¬ 5 ∣ q := fun h => (by decide : ¬ 5 ∣ 63) (h.trans hq_dvd)
    have hq_cases : q = 1 ∨ q = 3 := by omega
    rcases hq_cases with rfl | rfl
    · exact Or.inr (Or.inr (by simpa using hq.symm))
    · exact Or.inl (by omega)

private theorem candidate_sums {ds : List ℕ}
    (hlen : 10 ≤ ds.length) (hdigit : ∀ d ∈ ds, 0 < d ∧ d < 10)
    (hmixed : ∃ a ∈ ds, ∃ b ∈ ds, a ≠ b) (hcop : Nat.Coprime ds.sum 10)
    (hswap : ∀ a ∈ ds, ∀ b ∈ ds, ds.sum ∣ 9 * (b - a)) :
    ds.sum = 21 ∨ ds.sum = 27 ∨ ds.sum = 63 := by
  have hsum_min := hlen.trans (length_le_sum ds fun d hd => (hdigit d hd).1)
  have ordered {a b : ℕ} (ha : a ∈ ds) (hb : b ∈ ds) (hab : a < b) :
      ds.sum = 21 ∨ ds.sum = 27 ∨ ds.sum = 63 := by
    have hdelta_pos : 0 < b - a := Nat.sub_pos_of_lt hab
    have hdelta_lt : b - a < 9 := by
      have := (hdigit a ha).1
      have := (hdigit b hb).2
      omega
    exact classify_swap_divisor hdelta_pos hdelta_lt hsum_min hcop (hswap a ha b hb)
  obtain ⟨a, ha, b, hb, hab⟩ := hmixed
  rcases lt_or_gt_of_ne hab with hab' | hba'
  · exact ordered ha hb hab'
  · exact ordered hb ha hba'

/-- Necessary lengths from the normalized digits and the PINN condition on their permutations. -/
private theorem primitive_permutation_lengths
    (ds : List ℕ) (hlen : 10 ≤ ds.length)
    (hdigit : ∀ d ∈ ds, 0 < d ∧ d < 10)
    (hmixed : ∃ a ∈ ds, ∃ b ∈ ds, a ≠ b)
    (hprimitive : ∀ m : ℕ, (∀ d ∈ ds, m ∣ d) → m = 1)
    (hperm : ∀ e : List ℕ, e.Perm ds → ds.sum ∣ (Nat.ofDigits 10 e : ℕ)) :
    ds.length = 12 ∨ ds.length = 15 ∨ ds.length = 18 ∨
      ds.length = 21 ∨ ds.length = 24 ∨ ds.length = 42 := by
  have hswap := swap_divisibility hperm
  exact primitive_mixed_lengths ds hlen (fun d hd => (hdigit d hd).1) hmixed
    hprimitive (hperm ds (List.Perm.refl ds)) hswap
    (candidate_sums hlen hdigit hmixed (coprime_sum_ten hprimitive hperm) hswap)

end Necessity

private def mixedWitnessDigits (k : Nat) : List Nat :=
  if k = 42 then List.replicate 39 1 ++ List.replicate 3 8
  else List.replicate (k - (27 - k) / 3) 1 ++ List.replicate ((27 - k) / 3) 4

private def triangular : Nat → Nat
  | 0 => 0
  | n + 1 => n + triangular n

private theorem ten_pow_mod27 (i : Nat) : 10 ^ i ≡ 1 + 9 * i [MOD 27] := by
  induction i with
  | zero => decide
  | succ i ih =>
    calc
      10 ^ (i + 1) = 10 ^ i * 10 := pow_succ _ _
      _ ≡ (1 + 9 * i) * 10 [MOD 27] := ih.mul_right 10
      _ = (1 + 9 * (i + 1)) + (3 * i) * 27 := by omega
      _ ≡ 1 + 9 * (i + 1) [MOD 27] :=
        Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)

private theorem digit_mod27 {a i : Nat} (ha : a = 1 ∨ a = 4) :
    10 ^ i * a ≡ a + 9 * i [MOD 27] := by
  rcases ha with rfl | rfl
  · simpa using ten_pow_mod27 i
  · calc
      10 ^ i * 4 ≡ (1 + 9 * i) * 4 [MOD 27] := (ten_pow_mod27 i).mul_right 4
      _ = (4 + 9 * i) + i * 27 := by omega
      _ ≡ 4 + 9 * i [MOD 27] :=
        Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)

private theorem ofDigits_mod27 (e : List Nat) (he : ∀ a ∈ e, a = 1 ∨ a = 4) (i : Nat) :
    10 ^ i * Nat.ofDigits 10 e ≡
      e.sum + 9 * (i * e.length + triangular e.length) [MOD 27] := by
  induction e generalizing i with
  | nil => simp [Nat.ofDigits, triangular, Nat.ModEq]
  | cons a e ih =>
    have ha := he a (by simp)
    have ht : ∀ b ∈ e, b = 1 ∨ b = 4 := fun b hb => he b (by simp [hb])
    calc
      10 ^ i * Nat.ofDigits 10 (a :: e) =
          10 ^ i * a + 10 ^ (i + 1) * Nat.ofDigits 10 e := by
            rw [Nat.ofDigits_cons, pow_succ, Nat.mul_add, Nat.mul_assoc]
      _ ≡ (a + 9 * i) + (e.sum + 9 * ((i + 1) * e.length + triangular e.length))
          [MOD 27] := (digit_mod27 ha).add (ih ht (i + 1))
      _ = _ := by
        simp only [List.sum_cons, List.length_cons, triangular, Nat.mul_succ, Nat.add_mul,
          Nat.one_mul]
        omega

private theorem ofDigits_mod7 (e : List Nat) (he : ∀ a ∈ e, a = 1 ∨ a = 8) :
    Nat.ofDigits 10 e ≡ Nat.ofDigits 10 (List.replicate e.length 1) [MOD 7] := by
  induction e with
  | nil => rfl
  | cons a e ih =>
    have ha : a ≡ 1 [MOD 7] := by rcases he a (by simp) with rfl | rfl <;> decide
    have ht : ∀ b ∈ e, b = 1 ∨ b = 8 := fun b hb => he b (by simp [hb])
    simpa only [List.length_cons, List.replicate_succ, Nat.ofDigits_cons] using
      ha.add ((ih ht).mul_left 10)

private theorem dvd_of_ones_and_fours (e : List Nat) (he : ∀ a ∈ e, a = 1 ∨ a = 4)
    (hs : e.sum = 27) (ht : 3 ∣ triangular e.length) : 27 ∣ Nat.ofDigits 10 e := by
  have h : Nat.ofDigits 10 e ≡ 27 + 9 * triangular e.length [MOD 27] := by
    simpa [hs] using ofDigits_mod27 e he 0
  apply Nat.modEq_zero_iff_dvd.mp
  apply h.trans
  apply Nat.modEq_zero_iff_dvd.mpr
  obtain ⟨t, ht⟩ := ht
  exact ⟨t + 1, by omega⟩

private theorem dvd_of_ones_and_eights (e : List Nat) (he : ∀ a ∈ e, a = 1 ∨ a = 8)
    (hs : e.sum = 63) (hl : e.length = 42) : 63 ∣ Nat.ofDigits 10 e := by
  have h7 : 7 ∣ Nat.ofDigits 10 e := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply (ofDigits_mod7 e he).trans
    rw [hl]
    decide
  have h9 : 9 ∣ Nat.ofDigits 10 e := by
    apply Nat.modEq_zero_iff_dvd.mp
    have hbase : 10 ≡ 1 [MOD 9] := by decide
    apply (Nat.ofDigits_modEq' 10 1 9 hbase e).trans
    rw [Nat.ofDigits_one, hs]
    decide
  exact (show Nat.Coprime 7 9 by decide).mul_dvd_of_dvd_of_dvd h7 h9

private theorem exists_pinn_of_replicates (u v b : Nat)
    (hu : 0 < u) (hv : 0 < v) (hb : b ≠ 0) (hb1 : b ≠ 1) (hb10 : b < 10)
    (hdiv : ∀ e : List Nat, e.Perm (List.replicate u 1 ++ List.replicate v b) →
      (List.replicate u 1 ++ List.replicate v b).sum ∣ Nat.ofDigits 10 e) :
    ∃ d : DecimalPINN, d.digits = List.replicate u 1 ++ List.replicate v b ∧
      0 ∉ d.digits ∧ (∃ a ∈ d.digits, ∃ c ∈ d.digits, a ≠ c) := by
  let digits := List.replicate u 1 ++ List.replicate v b
  have h1 : 1 ∈ digits := List.mem_append_left _ (by simp [hu.ne'])
  have hother : b ∈ digits := List.mem_append_right _ (by simp [hv.ne'])
  have hmem {a : Nat} (ha : a ∈ digits) : a = 1 ∨ a = b := by
    simpa [digits, hu.ne', hv.ne'] using ha
  have hzero : 0 ∉ digits := by
    intro hz
    rcases hmem hz with h | h
    · omega
    · exact hb h.symm
  have hne : digits ≠ [] := by
    intro h
    simp [h] at h1
  let d : DecimalPINN := {
    digits := digits
    nonempty := hne
    leading_ne_zero := fun h => hzero (h ▸ List.getLast_mem hne)
    digit_lt_ten := by
      intro a ha
      rcases hmem ha with rfl | rfl <;> omega
    permutation_divisibility := hdiv
  }
  exact ⟨d, rfl, hzero, 1, h1, b, hother, Ne.symm hb1⟩

private theorem ones_and_fours (u v : Nat) (hu : 0 < u) (hv : 0 < v)
    (hs : (List.replicate u 1 ++ List.replicate v 4).sum = 27)
    (ht : 3 ∣ triangular (u + v)) :
    ∃ d : DecimalPINN, d.digits = List.replicate u 1 ++ List.replicate v 4 ∧
      0 ∉ d.digits ∧ (∃ a ∈ d.digits, ∃ c ∈ d.digits, a ≠ c) := by
  apply exists_pinn_of_replicates u v 4 hu hv (by decide) (by decide) (by decide)
  intro e he
  rw [hs]
  apply dvd_of_ones_and_fours e
  · intro a ha
    have hm := he.mem_iff.mp ha
    simpa [hu.ne', hv.ne'] using hm
  · exact he.sum_eq.trans hs
  · simpa [he.length_eq] using ht

private theorem ones_and_eights :
    ∃ d : DecimalPINN, d.digits = List.replicate 39 1 ++ List.replicate 3 8 ∧
      0 ∉ d.digits ∧ (∃ a ∈ d.digits, ∃ c ∈ d.digits, a ≠ c) := by
  apply exists_pinn_of_replicates 39 3 8 (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hs : (List.replicate 39 1 ++ List.replicate 3 8).sum = 63 := by decide
  intro e he
  rw [hs]
  apply dvd_of_ones_and_eights e
  · intro a ha
    simpa using he.mem_iff.mp ha
  · exact he.sum_eq.trans hs
  · exact he.length_eq.trans (by decide)

private theorem mixed_zero_free_decimal_pinn_witnesses (k : Nat)
    (hk : k ∈ [12, 15, 18, 21, 24, 42]) :
    ∃ d : DecimalPINN, d.digits = mixedWitnessDigits k ∧
      d.digits.length = k ∧ d.digits.sum = (if k = 42 then 63 else 27) ∧
      0 ∉ d.digits ∧ (∃ a ∈ d.digits, ∃ b ∈ d.digits, a ≠ b) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  have hWitness : ∃ d : DecimalPINN, d.digits = mixedWitnessDigits k ∧
      0 ∉ d.digits ∧ (∃ a ∈ d.digits, ∃ b ∈ d.digits, a ≠ b) := by
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact ones_and_eights
      | exact ones_and_fours _ _ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d, hd, hz, hm⟩ := hWitness
  refine ⟨d, hd, ?_, ?_, hz, hm⟩ <;> rw [hd] <;>
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The mixed-digit case of Wu and Lou's published zero-free PINN question. -/
theorem result (k : Nat) (hk : 10 ≤ k) :
    (∃ d : DecimalPINN, d.digits.length = k ∧
      (∀ a ∈ d.digits, 0 < a) ∧ (∃ a ∈ d.digits, ∃ b ∈ d.digits, a ≠ b)) ↔
    k ∈ [12, 15, 18, 21, 24, 42] := by
  constructor
  · rintro ⟨d, h⟩
    change d.MixedZeroFreeAtLength k at h
    let normalized := d.normalize h.2.1
    have hn : normalized.MixedZeroFreeAtLength k := d.normalize_preservesAtLength h
    have hlengths := primitive_permutation_lengths normalized.digits
      (hn.1.symm ▸ hk) (fun a ha => ⟨hn.2.1 a ha, normalized.digit_lt_ten a ha⟩)
      hn.2.2 (d.normalize_no_common_divisor h.2.1) normalized.permutation_divisibility
    simpa only [hn.1, List.mem_cons, List.not_mem_nil, or_false] using hlengths
  · intro h
    obtain ⟨d, _, hlen, _, hz, hm⟩ := mixed_zero_free_decimal_pinn_witnesses k h
    exact ⟨d, hlen, fun a ha => Nat.pos_of_ne_zero (fun he => hz (he ▸ ha)), hm⟩

end D5.S1.Digit.Admissibility.WuLouMixedZeroFreePINNLengths
