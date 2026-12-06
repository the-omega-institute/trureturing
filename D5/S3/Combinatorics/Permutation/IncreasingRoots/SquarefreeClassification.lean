/- GID: D5/S3/Combinatorics/Permutation/IncreasingRoots/SquarefreeClassification
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/IncreasingRoots/SquarefreeClassification
   mirror-E: none(waiver:general-structural-theorem)
   anchors: []
   utility: none
   digest: Classifies universal squarefree lengths and excludes every length with four distinct prime factors. -/

import D5.S3.Combinatorics.Permutation.IncreasingRoots.ProfileAdditiveClosure
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Data.Nat.Squarefree

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Squarefree increasing-root profiles

Complementary divisors turn count upsets into size downsets. Skew blocks and bounded CRT intervals
realize the surviving patterns. Additive closure excludes a two-generator upset in the other cases.
-/

namespace D5.S3.Combinatorics.Permutation.IncreasingRoots.SquarefreeClassification

open D5.S3.Combinatorics.Permutation.IncreasingRoots
open D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification (ProperDivisorUpset)
open D5.S3.Combinatorics.Permutation.IncreasingRoots.ProfileAdditiveClosure (InPair root_profile_of_pair)
open private Shape Shape.mk Shape.widths Shape.length Shape.profile Shape.cutCount properDivisors shapePermutation shape_profile
  actual_upset from D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification

private abbrev Proper (n k : ℕ) : Prop := 1 < k ∧ k < n ∧ k ∣ n

/-- Every proper-divisor upset occurs as the exact increasing-root profile. -/
def AllProfiles (n : ℕ) : Prop :=
  ∀ U : Set ℕ, ProperDivisorUpset n U → ∃ π : Equiv.Perm (Fin n), RootProfile π = U

private abbrev SizeWitness (n : ℕ) (D : ℕ → Prop) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ t, Proper n t → (n / t ∈ RootProfile π ↔ D t)

private theorem SizeWitness.congr {n : ℕ} {D E : ℕ → Prop} (h : SizeWitness n D)
    (he : ∀ t, Proper n t → (D t ↔ E t)) : SizeWitness n E := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π, fun t ht => (hπ t ht).trans (he t ht)⟩

private theorem Proper.complement {n t : ℕ} (h : Proper n t) : Proper n (n / t) := by
  rcases h with ⟨ht, htn, hd⟩
  have he := Nat.mul_div_cancel' hd
  have hn : 0 < n := by omega
  have hq : 1 < n / t := by
    by_contra! hq
    have := Nat.mul_le_mul_left t hq
    omega
  exact ⟨hq, Nat.div_lt_self hn ht, ⟨t, by rw [mul_comm, he]⟩⟩

private theorem shape_witness {n : ℕ} (hn : 0 < n) (w : Shape) (hw : Shape.length w = n) :
    SizeWitness n (fun t => ((Shape.widths w).map fun x => x ⌈/⌉ t).sum ≤ n / t) := by
  refine ⟨shapePermutation n w hw, fun t ht => ?_⟩
  have hc := ht.complement
  have hd := Nat.div_div_self ht.2.2 hn.ne'
  rw [shape_profile hn w hw]
  simp [Shape.profile, Shape.cutCount, properDivisors, Nat.ceilDiv_eq_add_pred_div, hd,
    hc.1, hc.2.1, Nat.mod_eq_zero_of_dvd hc.2.2]

private theorem interval_witness {n x y : ℕ} (hn : 0 < n) (hxy : x ≤ y) (hy : y ≤ n) :
    SizeWitness n (fun t => ∃ z, x ≤ z ∧ z ≤ y ∧ t ∣ z) := by
  let w : Shape := Shape.mk [x, n - y] (y - x)
  have hw : Shape.length w = n := by simp [w, Shape.length]; omega
  apply (shape_witness hn w hw).congr
  intro t ht
  have ht₀ : 0 < t := by have := ht.1; omega
  have hnt := Nat.mul_div_cancel' ht.2.2
  have hx : x ≤ t * (x ⌈/⌉ t) := (ceilDiv_le_iff_le_mul ht₀).mp le_rfl
  have hz : n - y ≤ t * ((n - y) ⌈/⌉ t) := (ceilDiv_le_iff_le_mul ht₀).mp le_rfl
  simp only [w, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  constructor
  · intro h
    have hm := Nat.mul_le_mul_left t h
    rw [Nat.mul_add, hnt] at hm
    exact ⟨t * (x ⌈/⌉ t), hx, by omega, dvd_mul_right _ _⟩
  · rintro ⟨z, hxz, hzy, m, hm⟩
    have hmk : m ≤ n / t := (Nat.le_div_iff_mul_le ht₀).mpr (by rw [mul_comm, ← hm]; omega)
    have hx' : x ⌈/⌉ t ≤ m := (ceilDiv_le_iff_le_mul ht₀).mpr (hm ▸ hxz)
    have hy' : (n - y) ⌈/⌉ t ≤ n / t - m :=
      (ceilDiv_le_iff_le_mul ht₀).mpr (by rw [Nat.mul_sub, hnt, ← hm]; omega)
    omega

private theorem singleton_witness {n b : ℕ} (hn : 0 < n) (hb : b ≤ n) :
    SizeWitness n (fun t => b ≤ n / t) := by
  let w : Shape := Shape.mk (List.replicate b 1) (n - b)
  have hw : Shape.length w = n := by simp [w, Shape.length, Nat.add_sub_of_le hb]
  apply (shape_witness hn w hw).congr
  intro t ht
  have ht₀ : 0 < t := by have := ht.1; omega
  have hceil : (1 : ℕ) ⌈/⌉ t = 1 := by
    apply le_antisymm ((ceilDiv_le_iff_le_mul ht₀).mpr (by simpa using (show 1 ≤ t by omega)))
    have h := (ceilDiv_le_iff_le_mul ht₀ (b := 1) (c := 0)).not.mpr (by simp)
    omega
  simp [w, hceil]

private theorem principal_witness {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    SizeWitness n (fun t => t ∣ d) := by
  let w : Shape := Shape.mk (List.replicate (n / d) d) 0
  have hw : Shape.length w = n := by
    simp [w, Shape.length, Nat.mul_comm (n / d), Nat.mul_div_cancel' hd]
  apply (shape_witness hn w hw).congr
  intro t ht
  have ht₀ : 0 < t := by have := ht.1; omega
  have hnd := Nat.mul_div_cancel' hd
  have hnt := Nat.mul_div_cancel' ht.2.2
  have hq : 0 < n / d := by
    apply Nat.pos_of_ne_zero
    intro h
    simp [h] at hnd
    omega
  simp only [w, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  constructor
  · intro h
    have hm := Nat.mul_le_mul_left t h
    rw [hnt, mul_left_comm] at hm
    have hnd' : n = (n / d) * d := by rw [mul_comm, hnd]
    conv at hm => rhs; rw [hnd']
    have hl := Nat.le_of_mul_le_mul_left hm hq
    have hr := (ceilDiv_le_iff_le_mul ht₀).mp (le_refl (d ⌈/⌉ t))
    exact ⟨_, le_antisymm hr hl⟩
  · rintro ⟨k, rfl⟩
    have hceil : (t * k) ⌈/⌉ t ≤ k := (ceilDiv_le_iff_le_mul ht₀).mpr le_rfl
    apply Nat.le_of_mul_le_mul_left _ ht₀
    calc
      t * (n / (t * k) * ((t * k) ⌈/⌉ t)) ≤ t * (n / (t * k) * k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hceil)
      _ = (t * k) * (n / (t * k)) := by ac_rfl
      _ = n := hnd
      _ = t * (n / t) := hnt.symm

/-- Complementation converts the proper-divisor upset to a downset of part sizes. -/
private theorem realize_of_size {n : ℕ} (hn : 0 < n) {U : Set ℕ} (hU : ProperDivisorUpset n U)
    (h : SizeWitness n (fun t => n / t ∈ U)) : ∃ π : Equiv.Perm (Fin n), RootProfile π = U := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨π, Set.ext fun k => ?_⟩
  have f (hk : Proper n k) : k ∈ RootProfile π ↔ k ∈ U := by
    simpa only [Nat.div_div_self hk.2.2 hn.ne'] using hπ (n / k) hk.complement
  exact ⟨fun hk => (f ⟨hk.1, hk.2.1, hk.2.2.2.1⟩).mp hk,
    fun hk => (f (hU.1 hk)).mpr hk⟩

private theorem size_downward {n : ℕ} {U : Set ℕ} (hU : ProperDivisorUpset n U)
    {t d : ℕ} (ht : Proper n t) (hd : Proper n d) (htd : t ∣ d)
    (h : n / d ∈ U) : n / t ∈ U := by
  apply hU.2 h ht.complement
  apply (Nat.dvd_div_iff_mul_dvd ht.2.2).mpr
  exact (mul_dvd_mul_right htd (n / d)).trans (by rw [Nat.mul_div_cancel' hd.2.2])

private theorem coprime_of_primes {a b : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b) (hne : a ≠ b) :
    a.Coprime b :=
  ha.coprime_iff_not_dvd.mpr fun h => hne (((Nat.dvd_prime hb).mp h).resolve_left ha.ne_one)

private theorem not_dvd_other_prime {a b : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b) (hne : a ≠ b) :
    ¬ a ∣ b :=
  ha.coprime_iff_not_dvd.mp (coprime_of_primes ha hb hne)

private theorem pair_of_frobenius {a b c : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hne : a ≠ b) (hc : a * b - a - b < c) : InPair a b c := by
  have h := (frobeniusNumber_iff.mp
    (frobeniusNumber_pair (coprime_of_primes ha hb hne) ha.one_lt hb.one_lt)).2 c hc
  simpa [InPair, AddSubmonoid.mem_closure_pair, nsmul_eq_mul] using h

/-- A bounded CRT interval with endpoints divisible by the two specified moduli. -/
private theorem consecutive_multiples {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a.Coprime b) :
    ∃ x, 0 < x ∧ x + 1 < a * b ∧ a ∣ x ∧ b ∣ x + 1 := by
  let z := Nat.chineseRemainder h 0 (b - 1)
  have hz₁ : a ∣ (z : ℕ) := Nat.modEq_zero_iff_dvd.mp z.property.1
  have hz₂ : b ∣ (z : ℕ) + 1 := by
    have hm := z.property.2.add_right 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hm
    exact Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hz : (z : ℕ) < a * b :=
    Nat.chineseRemainder_lt_mul h 0 (b - 1) (by omega) (by omega)
  refine ⟨z, ?_, ?_, hz₁, hz₂⟩
  · by_contra! hh
    have := Nat.le_of_dvd (by omega : 0 < (z : ℕ) + 1) hz₂
    omega
  · by_contra! hh
    have he : (z : ℕ) + 1 = a * b := by omega
    have hd : a ∣ (z : ℕ) + 1 := he ▸ dvd_mul_right a b
    have := (Nat.dvd_add_iff_right hz₁).mpr hd
    have := Nat.le_of_dvd Nat.zero_lt_one this
    omega

private theorem proper_factor {a b : ℕ} (ha : 1 < a) (hb : 1 < b) : Proper (a * b) a := by
  refine ⟨ha, ?_, dvd_mul_right _ _⟩
  simpa using Nat.mul_lt_mul_of_pos_left hb (by omega : 0 < a)

private theorem proper_triple_cases {a b c t : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hc : Nat.Prime c) (ht : Proper (a * b * c) t) :
    t = a ∨ t = b ∨ t = c ∨ t = a * b ∨ t = a * c ∨ t = b * c := by
  obtain ⟨d, z, hd, hz, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ht.2.2
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases (Nat.dvd_prime ha).mp hx with rfl | rfl <;>
    rcases (Nat.dvd_prime hb).mp hy with rfl | rfl <;>
    rcases (Nat.dvd_prime hc).mp hz with rfl | rfl <;>
    simp_all [Proper]

private theorem triple_factors {a b c : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    Proper (a * b * c) a ∧ Proper (a * b * c) b ∧ Proper (a * b * c) c ∧
    Proper (a * b * c) (a * b) ∧ Proper (a * b * c) (a * c) ∧
    Proper (a * b * c) (b * c) := by
  have mul_gt {x y : ℕ} (hx : 1 < x) (hy : 1 < y) : 1 < x * y :=
    hx.trans (proper_factor hx hy).2.1
  refine ⟨?_, ?_, ?_, proper_factor (mul_gt ha hb) hc, ?_, ?_⟩
  · simpa [mul_assoc] using proper_factor ha (mul_gt hb hc)
  · simpa [mul_assoc, mul_left_comm, mul_comm] using proper_factor hb (mul_gt ha hc)
  · simpa [mul_assoc, mul_left_comm, mul_comm] using proper_factor hc (mul_gt ha hb)
  · simpa [mul_assoc, mul_left_comm, mul_comm] using proper_factor (mul_gt ha hc) hb
  · simpa [mul_assoc, mul_left_comm, mul_comm] using proper_factor (mul_gt hb hc) ha

private theorem prime_interval {a b c : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hc : Nat.Prime c) (hab : a ≠ b) (h : ¬ InPair a b c) :
    SizeWitness (a * b * c) (fun t => t ∣ a * c ∨ t ∣ b * c) := by
  obtain ⟨x, _, hx, hax, hbx⟩ := consecutive_multiples ha.one_lt hb.one_lt
    (coprime_of_primes ha hb hab)
  have hxy : x * c ≤ (x + 1) * c := by gcongr; omega
  have hyn : (x + 1) * c ≤ a * b * c := Nat.mul_le_mul_right c hx.le
  apply (interval_witness (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) hxy hyn).congr
  have hac : a * c ∣ x * c := mul_dvd_mul_right hax c
  have hbc : b * c ∣ (x + 1) * c := mul_dvd_mul_right hbx c
  intro t ht
  constructor
  · rintro ⟨z, hlo, hhi, hz⟩
    rcases proper_triple_cases ha hb hc ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (dvd_mul_right _ _)
    · exact Or.inr (dvd_mul_right _ _)
    · exact Or.inl (dvd_mul_left _ _)
    · exfalso
      obtain ⟨u, hu⟩ := Nat.dvd_sub (dvd_trans (dvd_mul_right a b) hz)
        (dvd_trans (dvd_mul_right a c) hac)
      obtain ⟨v, hv⟩ := Nat.dvd_sub (dvd_trans (dvd_mul_right b c) hbc)
        (dvd_trans (dvd_mul_left b a) hz)
      refine h ⟨u, v, ?_⟩
      rw [Nat.add_mul, Nat.one_mul] at hhi hv
      rw [mul_comm u, mul_comm v, ← hu, ← hv]
      omega
    · exact Or.inl dvd_rfl
    · exact Or.inr dvd_rfl
  · rintro (ht | ht)
    · exact ⟨x * c, le_rfl, hxy, ht.trans hac⟩
    · exact ⟨(x + 1) * c, hxy, le_rfl, ht.trans hbc⟩

private theorem unit_interval {n x d e : ℕ} (hn : 0 < n) (hx : x + 1 ≤ n)
    (hd : Nat.gcd n x = d) (he : Nat.gcd n (x + 1) = e) :
    SizeWitness n (fun t => t ∣ d ∨ t ∣ e) := by
  apply (interval_witness hn (Nat.le_succ x) hx).congr
  intro t ht
  rw [← hd, ← he]
  constructor
  · rintro ⟨z, hz₁, hz₂, hz⟩
    have : z = x ∨ z = x + 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl (Nat.dvd_gcd ht.2.2 hz)
    · exact Or.inr (Nat.dvd_gcd ht.2.2 hz)
  · rintro (h | h)
    · exact ⟨x, le_rfl, Nat.le_succ x, h.trans (Nat.gcd_dvd_right _ _)⟩
    · exact ⟨x + 1, Nat.le_succ x, le_rfl, h.trans (Nat.gcd_dvd_right _ _)⟩

private theorem coprime_of_dvd_succ {a x : ℕ} (h : a ∣ x + 1) : a.Coprime x :=
  Nat.Coprime.of_dvd_left h (by simp [Nat.coprime_self_add_left])

private theorem coprime_succ_of_dvd {a x : ℕ} (h : a ∣ x) : a.Coprime (x + 1) :=
  Nat.Coprime.of_dvd_left h (by simp [Nat.coprime_self_add_right])

private theorem complementary_interval {a b c : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hc : Nat.Prime c) (hab : a ≠ b) (hac : a ≠ c) :
    SizeWitness (a * b * c) (fun t => t ∣ a ∨ t ∣ b * c) := by
  obtain ⟨x, _, hx, hbc, ha'⟩ := consecutive_multiples
    (triple_factors ha.one_lt hb.one_lt hc.one_lt).2.2.2.2.2.1 ha.one_lt
    ((coprime_of_primes ha hb hab).mul_right (coprime_of_primes ha hc hac)).symm
  have hnx : x + 1 ≤ a * b * c := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hx.le
  have h₁ : Nat.gcd (a * b * c) x = b * c := by
    simpa [mul_assoc] using Nat.gcd_mul_of_coprime_of_dvd (coprime_of_dvd_succ ha') hbc
  have h₂ : Nat.gcd (a * b * c) (x + 1) = a := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      Nat.gcd_mul_of_coprime_of_dvd (coprime_succ_of_dvd hbc) ha'
  exact (unit_interval (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) hnx h₁ h₂).congr
    fun _ _ => or_comm

private theorem two_prime_sizes {a b c : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hc : Nat.Prime c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha₂ : 2 < a) :
    SizeWitness (a * b * c) (fun t => t ∣ b ∨ t ∣ c) := by
  obtain ⟨x, _, _, hcx, hbx⟩ := consecutive_multiples hc.one_lt hb.one_lt
    (coprime_of_primes hc hb hbc.symm)
  let z := Nat.chineseRemainder
    ((coprime_of_primes ha hc hac).mul_right (coprime_of_primes ha hb hab)) 1 x
  have hz : (z : ℕ) < a * (c * b) :=
    Nat.chineseRemainder_lt_mul _ _ _ ha.ne_zero (Nat.mul_ne_zero hc.ne_zero hb.ne_zero)
  have hz₀ : (z : ℕ) < a * b * c := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hz
  have hzc : c ∣ (z : ℕ) := Nat.modEq_zero_iff_dvd.mp
    ((z.property.2.of_dvd (dvd_mul_right c b)).trans (Nat.modEq_zero_iff_dvd.mpr hcx))
  have hzb : b ∣ (z : ℕ) + 1 := Nat.modEq_zero_iff_dvd.mp
    (((z.property.2.of_dvd (dvd_mul_left b c)).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr hbx))
  have avoid {m r : ℕ} (hm : m ≡ r [MOD a]) (hr : 0 < r) (hr' : r < a) : a.Coprime m := by
    apply ha.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
    exact (not_le_of_gt hr') (Nat.le_of_dvd hr this)
  have h₁ : Nat.gcd (a * b * c) (z : ℕ) = c :=
    Nat.gcd_mul_of_coprime_of_dvd
      ((avoid z.property.1 (by decide) (by omega)).mul_left (coprime_of_dvd_succ hzb)) hzc
  have h₂ : Nat.gcd (a * b * c) ((z : ℕ) + 1) = b := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using Nat.gcd_mul_of_coprime_of_dvd
      ((avoid (z.property.1.add_right 1) (by decide) ha₂).mul_left (coprime_succ_of_dvd hzc)) hzb
  exact (unit_interval (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) (by omega) h₁ h₂).congr
    fun _ _ => or_comm

/-- The size downsets on the three prime sizes and their three pairwise products. -/
private def downsetPatterns : List (List Bool) :=
  [[false, false, false, false, false, false],
   [true, false, false, false, false, false],
   [false, true, false, false, false, false],
   [false, false, true, false, false, false],
   [true, true, false, true, false, false],
   [true, false, true, false, true, false],
   [false, true, true, false, false, true],
   [true, true, false, false, false, false],
   [true, false, true, false, false, false],
   [false, true, true, false, false, false],
   [true, true, true, true, false, false],
   [true, true, true, false, true, false],
   [true, true, true, false, false, true],
   [true, true, true, true, true, false],
   [true, true, true, true, false, true],
   [true, true, true, false, true, true],
   [true, true, true, false, false, false],
   [true, true, true, true, true, true]]

private theorem patterns_complete :
    ∀ a b c ab ac bc : Bool,
      (ab = true → a = true ∧ b = true) →
      (ac = true → a = true ∧ c = true) →
      (bc = true → b = true ∧ c = true) →
      [a, b, c, ab, ac, bc] ∈ downsetPatterns := by
  decide

private theorem downsetPatterns_exact : downsetPatterns.Nodup ∧ downsetPatterns.length = 18 := by
  decide

private theorem product_dvd_iff {a b t : ℕ} (h : a.Coprime b) :
    a * b ∣ t ↔ a ∣ t ∧ b ∣ t :=
  ⟨fun ht => ⟨(dvd_mul_right a b).trans ht, (dvd_mul_left b a).trans ht⟩,
    fun ht => h.mul_dvd_of_dvd_of_dvd ht.1 ht.2⟩

private theorem smaller_not_in_pair {a b c : ℕ} (ha : Nat.Prime a) (hc : Nat.Prime c)
    (hac : a ≠ c) (hcb : c < b) : ¬ InPair a b c := by
  rintro ⟨u, v, h⟩
  have hv : v = 0 := by
    by_contra hv
    have := Nat.mul_le_mul_right b (show 1 ≤ v by omega)
    simp only [one_mul] at this
    omega
  apply not_dvd_other_prime ha hc hac
  exact ⟨u, by simpa [hv, mul_comm] using h.symm⟩

private theorem in_pair_of_two {q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hq₂ : 2 < q) (hqr : q < r) : InPair 2 q r := by
  have hoq := hq.eq_two_or_odd.resolve_left (by omega)
  have hor := hr.eq_two_or_odd.resolve_left (by omega)
  exact ⟨(r - q) / 2, 1, by omega⟩

private noncomputable def encodeSizes (p q r : ℕ) (D : ℕ → Prop) : List Bool := by
  classical
  exact [decide (D p), decide (D q), decide (D r), decide (D (p * q)),
    decide (D (p * r)), decide (D (q * r))]

private noncomputable def encodeProfile (p q r : ℕ) (U : Set ℕ) : List Bool :=
  encodeSizes p q r (fun t => p * q * r / t ∈ U)

private theorem encode_mem_patterns {p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) {U : Set ℕ} (hU : ProperDivisorUpset (p * q * r) U) :
    encodeProfile p q r U ∈ downsetPatterns := by
  classical
  obtain ⟨href₁, href₂, href₃, href₄, href₅, href₆⟩ := triple_factors hp.one_lt hq.one_lt hr.one_lt
  let S (t : ℕ) : Prop := p * q * r / t ∈ U
  have hab : S (p * q) → S p ∧ S q := fun hm =>
    ⟨size_downward hU href₁ href₄ (dvd_mul_right _ _) hm,
      size_downward hU href₂ href₄ (dvd_mul_left _ _) hm⟩
  have hac : S (p * r) → S p ∧ S r := fun hm =>
    ⟨size_downward hU href₁ href₅ (dvd_mul_right _ _) hm,
      size_downward hU href₃ href₅ (dvd_mul_left _ _) hm⟩
  have hbc : S (q * r) → S q ∧ S r := fun hm =>
    ⟨size_downward hU href₂ href₆ (dvd_mul_right _ _) hm,
      size_downward hU href₃ href₆ (dvd_mul_left _ _) hm⟩
  exact patterns_complete (decide (S p)) (decide (S q)) (decide (S r))
    (decide (S (p * q))) (decide (S (p * r))) (decide (S (q * r)))
    (by simpa only [decide_eq_true_eq] using hab)
    (by simpa only [decide_eq_true_eq] using hac)
    (by simpa only [decide_eq_true_eq] using hbc)

private theorem encode_inj {p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) {U V : Set ℕ}
    (hU : U ⊆ { k | Proper (p * q * r) k }) (hV : V ⊆ { k | Proper (p * q * r) k })
    (h : encodeProfile p q r U = encodeProfile p q r V) : U = V := by
  classical
  simp only [encodeProfile, encodeSizes, List.cons.injEq,
    and_true, decide_eq_decide] at h
  have hn := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have aux (k : ℕ) (hk : Proper (p * q * r) k) : k ∈ U ↔ k ∈ V := by
    have hinv := Nat.div_div_self hk.2.2 hn.ne'
    rw [← hinv]
    rcases proper_triple_cases hp hq hr hk.complement with he | he | he | he | he | he <;>
      simp_all only
  exact Set.ext fun k =>
    ⟨fun hk => (aux k (hU hk)).mp hk, fun hk => (aux k (hV hk)).mpr hk⟩

private theorem realize_pattern {p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hpq : p < q) (hqr : q < r) (h : ¬ InPair p q r)
    (pattern : List Bool) (hpat : pattern ∈ downsetPatterns) :
    ∃ π : Equiv.Perm (Fin (p * q * r)), encodeProfile p q r (RootProfile π) = pattern := by
  classical
  have hn := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have pr : p ≠ r := (hpq.trans hqr).ne
  have hp₂ : 2 < p := by
    have := hp.two_le
    by_contra! ht
    have he : p = 2 := by omega
    subst p
    exact h (in_pair_of_two hq hr hpq hqr)
  have hq₂ := hp₂.trans hpq
  have hr₂ := hq₂.trans hqr
  have cpq := coprime_of_primes hp hq hpq.ne
  have cpr := coprime_of_primes hp hr pr
  have cqr := coprime_of_primes hq hr hqr.ne
  have dpq := not_dvd_other_prime hp hq hpq.ne
  have dpr := not_dvd_other_prime hp hr pr
  have dqp := not_dvd_other_prime hq hp hpq.ne.symm
  have dqr := not_dvd_other_prime hq hr hqr.ne
  have drp := not_dvd_other_prime hr hp pr.symm
  have drq := not_dvd_other_prime hr hq hqr.ne.symm
  have hrpq : r < p * q := by
    by_contra! hh
    have hlt : p * q - p - q < r := by have := hp.pos; omega
    exact h (pair_of_frobenius hp hq hpq.ne hlt)
  have above₁ : r + 1 ≤ q * r := by
    have := Nat.mul_lt_mul_of_pos_right hq.one_lt hr.pos
    simpa using this
  have above₂ : r + 1 ≤ p * r := by
    have := Nat.mul_lt_mul_of_pos_right hp.one_lt hr.pos
    simpa using this
  have above₃ : r + 1 ≤ p * q := hrpq
  have below₁ : ¬ (r + 1 ≤ r) := by omega
  have below₂ : ¬ (r + 1 ≤ q) := by omega
  have below₃ : ¬ (r + 1 ≤ p) := by omega
  have div₁ : p * q * r / p = q * r := Nat.div_eq_of_eq_mul_left hp.pos (by ac_rfl)
  have div₂ : p * q * r / q = p * r := Nat.div_eq_of_eq_mul_left hq.pos (by ac_rfl)
  have div₃ : p * q * r / r = p * q := Nat.div_eq_of_eq_mul_left hr.pos (by ac_rfl)
  have div₄ : p * q * r / (p * q) = r :=
    Nat.div_eq_of_eq_mul_left (Nat.mul_pos hp.pos hq.pos) (by ac_rfl)
  have div₅ : p * q * r / (p * r) = q :=
    Nat.div_eq_of_eq_mul_left (Nat.mul_pos hp.pos hr.pos) (by ac_rfl)
  have div₆ : p * q * r / (q * r) = p :=
    Nat.div_eq_of_eq_mul_left (Nat.mul_pos hq.pos hr.pos) (by ac_rfl)
  have prime_sizes_p := two_prime_sizes hp hq hr hpq.ne pr hqr.ne hp₂
  have prime_sizes_q : SizeWitness (p * q * r) (fun t => t ∣ p ∨ t ∣ r) := by
    simpa [mul_comm q p] using two_prime_sizes hq hp hr hpq.ne.symm hqr.ne pr hq₂
  have prime_sizes_r : SizeWitness (p * q * r) (fun t => t ∣ p ∨ t ∣ q) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      two_prime_sizes hr hp hq pr.symm hqr.ne.symm hpq.ne hr₂
  have complement_p := complementary_interval hp hq hr hpq.ne pr
  have complement_q : SizeWitness (p * q * r) (fun t => t ∣ q ∨ t ∣ p * r) := by
    simpa [mul_comm q p] using complementary_interval hq hp hr hpq.ne.symm hqr.ne
  have complement_r : SizeWitness (p * q * r) (fun t => t ∣ r ∨ t ∣ p * q) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      complementary_interval hr hp hq pr.symm hqr.ne.symm
  have two_products_p : SizeWitness (p * q * r) (fun t => t ∣ p * q ∨ t ∣ p * r) := by
    have h' := smaller_not_in_pair hq hp hpq.ne.symm (hpq.trans hqr)
    simpa [mul_comm, mul_assoc, mul_left_comm] using prime_interval hq hr hp hqr.ne h'
  have two_products_q : SizeWitness (p * q * r) (fun t => t ∣ p * q ∨ t ∣ q * r) := by
    have h' := smaller_not_in_pair hp hq hpq.ne hqr
    simpa [mul_comm, mul_assoc, mul_left_comm] using prime_interval hp hr hq pr h'
  have two_products_r := prime_interval hp hq hr hpq.ne h
  obtain ⟨href₁, href₂, href₃, href₄, href₅, href₆⟩ := triple_factors hp.one_lt hq.one_lt hr.one_lt
  have encode_witness {D : ℕ → Prop} (hw : SizeWitness (p * q * r) D) :
      ∃ π : Equiv.Perm (Fin (p * q * r)),
        encodeProfile p q r (RootProfile π) = encodeSizes p q r D := by
    obtain ⟨π, hπ⟩ := hw
    refine ⟨π, ?_⟩
    simp only [encodeProfile, encodeSizes, List.cons.injEq, and_true]
    exact ⟨decide_eq_decide.mpr (hπ _ href₁), decide_eq_decide.mpr (hπ _ href₂), decide_eq_decide.mpr (hπ _ href₃),
      decide_eq_decide.mpr (hπ _ href₄), decide_eq_decide.mpr (hπ _ href₅), decide_eq_decide.mpr (hπ _ href₆)⟩
  have realize_as {D : ℕ → Prop} {row : List Bool} (hw : SizeWitness (p * q * r) D)
      (hrow : encodeSizes p q r D = row) :
      ∃ π : Equiv.Perm (Fin (p * q * r)), encodeProfile p q r (RootProfile π) = row :=
    hrow ▸ encode_witness hw
  simp only [downsetPatterns, List.mem_cons, List.not_mem_nil, or_false] at hpat
  rcases hpat with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- Empty and principal size downsets.
  apply realize_as (singleton_witness hn (b := p * q * r) le_rfl)
  rotate_left
  apply realize_as (principal_witness hn href₁.2.2)
  rotate_left
  apply realize_as (principal_witness hn href₂.2.2)
  rotate_left
  apply realize_as (principal_witness hn href₃.2.2)
  rotate_left
  apply realize_as (principal_witness hn href₄.2.2)
  rotate_left
  apply realize_as (principal_witness hn href₅.2.2)
  rotate_left
  apply realize_as (principal_witness hn href₆.2.2)
  rotate_left
  -- Two maximal prime sizes.
  apply realize_as prime_sizes_r
  rotate_left
  apply realize_as prime_sizes_q
  rotate_left
  apply realize_as prime_sizes_p
  rotate_left
  -- A maximal prime size and its complementary product.
  apply realize_as complement_r
  rotate_left
  apply realize_as complement_q
  rotate_left
  apply realize_as complement_p
  rotate_left
  -- Two maximal products.
  apply realize_as two_products_p
  rotate_left
  apply realize_as two_products_q
  rotate_left
  apply realize_as two_products_r
  rotate_left
  -- All three prime sizes, followed by the full size downset.
  apply realize_as (singleton_witness hn (b := r + 1) (by have := href₃.2.1; omega))
  rotate_left
  apply realize_as (principal_witness hn (d := p * q * r) dvd_rfl)
  rotate_left
  all_goals
    simp_all only [encodeSizes, and_true, decide_true, decide_false,
      product_dvd_iff cpq, product_dvd_iff cpr, product_dvd_iff cqr,
      hp.dvd_mul, hq.dvd_mul, hr.dvd_mul, dvd_rfl, or_true, or_false, and_false,
      Nat.not_le.mpr href₁.2.1, Nat.not_le.mpr href₂.2.1, Nat.not_le.mpr href₃.2.1,
      Nat.not_le.mpr href₄.2.1, Nat.not_le.mpr href₅.2.1, Nat.not_le.mpr href₆.2.1]

/-- Every proper-divisor upset has an actual permutation realizer for a prime triple passing
the nonnegative additive condition. -/
private theorem all_profiles_of_three_primes {p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hpq : p < q) (hqr : q < r) (h : ¬ InPair p q r) :
    AllProfiles (p * q * r) := by
  intro U hU
  obtain ⟨π, hπ⟩ := realize_pattern hp hq hr hpq hqr h _ (encode_mem_patterns hp hq hr hU)
  have hn := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  exact ⟨π, encode_inj hp hq hr (actual_upset hn π).1 hU.1 hπ⟩

/-- The positive triple case has exactly eighteen distinct proper-divisor root profiles. -/
private theorem realized_profiles_card_three_primes {p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hpq : p < q) (hqr : q < r) (h : ¬ InPair p q r) :
    (Set.range (RootProfile (n := p * q * r))).ncard = 18 := by
  have hn := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  calc
    _ = (↑downsetPatterns.toFinset : Set (List Bool)).ncard := by
      apply Set.ncard_congr (fun U _ => encodeProfile p q r U)
      · rintro _ ⟨π, rfl⟩
        exact List.mem_toFinset.mpr (encode_mem_patterns hp hq hr (actual_upset hn π))
      · rintro _ _ ⟨π, rfl⟩ ⟨ρ, rfl⟩ hcode
        exact encode_inj hp hq hr (actual_upset hn π).1 (actual_upset hn ρ).1 hcode
      · intro code hcode
        obtain ⟨π, hπ⟩ := realize_pattern hp hq hr hpq hqr h code (List.mem_toFinset.mp hcode)
        exact ⟨RootProfile π, ⟨π, rfl⟩, hπ⟩
    _ = 18 := by rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup downsetPatterns_exact.1,
      downsetPatterns_exact.2]

/-- A triple having eighteen realized profiles has a realizer for every proper-divisor upset. -/
private theorem all_profiles_of_card_three_primes {p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (h : (Set.range (RootProfile (n := p * q * r))).ncard = 18) :
    AllProfiles (p * q * r) := by
  have hn := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  let P := Set.range (RootProfile (n := p * q * r))
  let f := encodeProfile p q r
  let T : Set (List Bool) := ↑downsetPatterns.toFinset
  have hsub : f '' P ⊆ T := by
    rintro _ ⟨_, ⟨π, rfl⟩, rfl⟩
    exact List.mem_toFinset.mpr (encode_mem_patterns hp hq hr (actual_upset hn π))
  have hinj : Set.InjOn f P := by
    rintro _ ⟨π, rfl⟩ _ ⟨ρ, rfl⟩ he
    exact encode_inj hp hq hr (actual_upset hn π).1 (actual_upset hn ρ).1 he
  have hcount : T.ncard = 18 := by
    rw [show T = (↑downsetPatterns.toFinset : Set (List Bool)) from rfl, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup downsetPatterns_exact.1, downsetPatterns_exact.2]
  have heq : f '' P = T :=
    Set.eq_of_subset_of_ncard_le hsub
      (by rw [hinj.ncard_image, hcount, show P.ncard = 18 from h])
      (Finset.finite_toSet _)
  intro U hU
  have hm : f U ∈ f '' P := heq ▸ List.mem_toFinset.mpr (encode_mem_patterns hp hq hr hU)
  obtain ⟨_, ⟨π, rfl⟩, he⟩ := hm
  exact ⟨π, encode_inj hp hq hr (actual_upset hn π).1 hU.1 he⟩

private theorem not_all_profiles_of_pair {n a b c : ℕ} (ha : Proper n a) (hb : Proper n b)
    (hc : Proper n c) (hac : ¬ a ∣ c) (hbc : ¬ b ∣ c) (hs : InPair a b c) :
    ¬ AllProfiles n := by
  let U : Set ℕ := { k | Proper n k ∧ (a ∣ k ∨ b ∣ k) }
  have hU : ProperDivisorUpset n U :=
    ⟨fun _ h => h.1, fun _ _ h hd h' => ⟨hd, h.2.imp (fun h => h.trans h') (fun h => h.trans h')⟩⟩
  intro h
  obtain ⟨π, hπ⟩ := h U hU
  have hpa : a ∈ RootProfile π := hπ ▸ (show a ∈ U from ⟨ha, Or.inl dvd_rfl⟩)
  have hpb : b ∈ RootProfile π := hπ ▸ (show b ∈ U from ⟨hb, Or.inr dvd_rfl⟩)
  have hpc : c ∈ U := hπ ▸ root_profile_of_pair π hpa hpb hc hs
  exact hpc.2.elim hac hbc

/-- A prime triple realizes every upset exactly when its largest prime is outside the span. -/
theorem all_profiles_three_primes_iff {p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hpq : p < q) (hqr : q < r) :
    AllProfiles (p * q * r) ↔ ¬ InPair p q r := by
  refine ⟨?_, all_profiles_of_three_primes hp hq hr hpq hqr⟩
  intro h hsum
  obtain ⟨ha, hb, hc, _, _, _⟩ := triple_factors hp.one_lt hq.one_lt hr.one_lt
  exact not_all_profiles_of_pair ha hb hc (not_dvd_other_prime hp hr (hpq.trans hqr).ne)
    (not_dvd_other_prime hq hr hqr.ne) hsum h

/-- At a product of three increasing primes, exactly eighteen profiles occur if and only
if the largest prime is outside the nonnegative additive semigroup of the other two. -/
theorem realized_profiles_card_three_primes_iff {p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hpq : p < q) (hqr : q < r) :
    (Set.range (RootProfile (n := p * q * r))).ncard = 18 ↔ ¬ InPair p q r :=
  ⟨fun h => (all_profiles_three_primes_iff hp hq hr hpq hqr).mp
    (all_profiles_of_card_three_primes hp hq hr h),
    realized_profiles_card_three_primes hp hq hr hpq hqr⟩

private theorem Proper.of_dvd_length {m n k : ℕ} (hk : Proper m k) (hn : 0 < n)
    (hmn : m ∣ n) : Proper n k :=
  ⟨hk.1, hk.2.1.trans_le (Nat.le_of_dvd hn hmn), hk.2.2.trans hmn⟩

/-- Four distinct prime factors already exclude an upset, regardless of multiplicity. -/
theorem not_all_profiles_of_four_primes {n p q r s : ℕ} (hn : 0 < n)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (hs : Nat.Prime s)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hd : p * q * r * s ∣ n) :
    ¬ AllProfiles n := by
  have p_lt_r := hpq.trans hqr
  have q_lt_s := hqr.trans hrs
  have hrₛ := (proper_factor hr.one_lt hs.one_lt).2.1
  have hrs₁ := hr.one_lt.trans hrₛ
  have hlt : p * q < r * s :=
    Nat.mul_lt_mul_of_pos_right p_lt_r hq.pos |>.trans
      (Nat.mul_lt_mul_of_pos_left q_lt_s hr.pos)
  have hgt : p * q - p - q < r * s := lt_of_le_of_lt (by omega) hlt
  have hm : p * q * (r * s) ∣ n := by simpa [mul_assoc] using hd
  obtain ⟨ha, hb, hc, _, _, _⟩ := triple_factors hp.one_lt hq.one_lt hrs₁
  exact not_all_profiles_of_pair (ha.of_dvd_length hn hm) (hb.of_dvd_length hn hm)
    (hc.of_dvd_length hn hm)
    (hp.not_dvd_mul (not_dvd_other_prime hp hr p_lt_r.ne)
      (not_dvd_other_prime hp hs (p_lt_r.trans hrs).ne))
    (hq.not_dvd_mul (not_dvd_other_prime hq hr hqr.ne)
      (not_dvd_other_prime hq hs q_lt_s.ne))
    (pair_of_frobenius hp hq hpq.ne hgt)

private theorem all_profiles_of_no_proper {n : ℕ} (hn : 0 < n)
    (h : ∀ k, ¬ Proper n k) : AllProfiles n := by
  intro U hU
  apply realize_of_size hn hU
  exact ⟨Equiv.refl _, fun t ht => (h t ht).elim⟩

private theorem all_profiles_one : AllProfiles 1 :=
  all_profiles_of_no_proper (by decide) fun _ ht => (lt_asymm ht.1 ht.2.1).elim

private theorem all_profiles_prime {p : ℕ} (hp : Nat.Prime p) : AllProfiles p :=
  all_profiles_of_no_proper hp.pos fun _ ht =>
    ((Nat.dvd_prime hp).mp ht.2.2).elim ht.1.ne' ht.2.1.ne

private theorem proper_pair_cases {p q t : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (ht : Proper (p * q) t) : t = p ∨ t = q := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ht.2.2
  rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hb with rfl | rfl <;> simp_all [Proper]

private theorem all_profiles_two_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) : AllProfiles (p * q) := by
  classical
  have hn := Nat.mul_pos hp.pos hq.pos
  intro U hU
  apply realize_of_size hn hU
  let S (t : ℕ) : Prop := p * q / t ∈ U
  change SizeWitness (p * q) S
  by_cases h₁ : S p <;> by_cases h₂ : S q
  · apply (principal_witness hn (d := p * q) dvd_rfl).congr
    intro t ht
    rcases proper_pair_cases hp hq ht with rfl | rfl
    · simp [h₁, dvd_mul_right]
    · simp [h₂, dvd_mul_left]
  · apply (principal_witness hn (dvd_mul_right p q)).congr
    intro t ht
    rcases proper_pair_cases hp hq ht with rfl | rfl
    · simp [h₁]
    · simp [h₂, not_dvd_other_prime hq hp hne.symm]
  · apply (principal_witness hn (dvd_mul_left q p)).congr
    intro t ht
    rcases proper_pair_cases hp hq ht with rfl | rfl
    · simp [h₁, not_dvd_other_prime hp hq hne]
    · simp [h₂]
  · apply (singleton_witness hn (b := p * q) le_rfl).congr
    intro t ht
    rcases proper_pair_cases hp hq ht with rfl | rfl
    · simp [h₁, Nat.not_le.mpr ht.complement.2.1]
    · simp [h₂, Nat.not_le.mpr ht.complement.2.1]

/-- Factor-count form of the four-prime obstruction. -/
theorem not_all_profiles_of_four_prime_factors {n : ℕ} (hn : 0 < n)
    (hcard : 4 ≤ n.primeFactors.card) : ¬ AllProfiles n := by
  let l := n.primeFactors.sort (· ≤ ·)
  have hlen : 4 ≤ l.length := by simpa [l] using hcard
  obtain ⟨p, q, r, s, rest, hl⟩ : ∃ p q r s rest, l = p :: q :: r :: s :: rest := by
    match l with
    | p :: q :: r :: s :: rest => exact ⟨p, q, r, s, rest, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] => simp at hlen
  have hsort : (p :: q :: r :: s :: rest).Pairwise (· < ·) := by
    rw [← hl]
    exact n.primeFactors.sortedLT_sort.pairwise
  have hpq := (List.pairwise_cons.mp hsort).1 q (by simp)
  have hqr := (List.pairwise_cons.mp hsort.tail).1 r (by simp)
  have hrs := (List.pairwise_cons.mp hsort.tail.tail).1 s (by simp)
  have mem {t : ℕ} (h : t ∈ p :: q :: r :: s :: rest) : t ∈ n.primeFactors :=
    (Finset.mem_sort _).mp (hl.symm ▸ h)
  have hp := Nat.mem_primeFactors.mp (mem (t := p) (by simp))
  have hq := Nat.mem_primeFactors.mp (mem (t := q) (by simp))
  have hr := Nat.mem_primeFactors.mp (mem (t := r) (by simp))
  have hs := Nat.mem_primeFactors.mp (mem (t := s) (by simp))
  have hsubset : ({p, q, r, s} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    apply mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  have hprod := (Finset.prod_dvd_prod_of_subset _ _ id hsubset).trans n.prod_primeFactors_dvd
  have hd : p * q * r * s ∣ n := by
    simpa [Finset.prod_insert, hpq.ne, hqr.ne, hrs.ne, (hpq.trans hqr).ne,
      (hqr.trans hrs).ne, (hpq.trans (hqr.trans hrs)).ne, mul_assoc] using hprod
  exact not_all_profiles_of_four_primes hn hp.1 hq.1 hr.1 hs.1 hpq hqr hrs hd

private theorem sorted_triple_of_squarefree {n : ℕ} (hsq : Squarefree n)
    (hcard : n.primeFactors.card = 3) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p * q * r = n := by
  classical
  let l := n.primeFactors.sort (· ≤ ·)
  have hlen : l.length = 3 := by simpa [l] using hcard
  obtain ⟨p, q, r, hl⟩ : ∃ p q r, l = [p, q, r] := by
    match l with
    | [p, q, r] => exact ⟨p, q, r, rfl⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen
  have hsort : [p, q, r].Pairwise (· < ·) := by
    rw [← hl]
    exact n.primeFactors.sortedLT_sort.pairwise
  have hpq := (List.pairwise_cons.mp hsort).1 q (by simp)
  have hqr := (List.pairwise_cons.mp hsort.tail).1 r (by simp)
  have hset : n.primeFactors = {p, q, r} := by
    ext x
    rw [← Finset.mem_sort (· ≤ ·), show n.primeFactors.sort (· ≤ ·) = l from rfl, hl]
    simp
  have prime {x : ℕ} (hx : x ∈ ({p, q, r} : Finset ℕ)) : Nat.Prime x :=
    (Nat.mem_primeFactors.mp (hset ▸ hx)).1
  refine ⟨p, q, r, prime (by simp), prime (by simp), prime (by simp), hpq, hqr, ?_⟩
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  simpa [hset, Finset.prod_insert, hpq.ne, hqr.ne, (hpq.trans hqr).ne, mul_assoc] using hprod

/-- For a squarefree length, profile universality holds precisely for at most two prime
factors or for a prime triple whose largest prime is outside the additive monoid of the other two. -/
theorem all_profiles_squarefree_iff {n : ℕ} (hsq : Squarefree n) :
    AllProfiles n ↔ n.primeFactors.card ≤ 2 ∨
      ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
        p < q ∧ q < r ∧ p * q * r = n ∧ ¬ InPair p q r := by
  constructor
  · intro h
    by_cases hsmall : n.primeFactors.card ≤ 2
    · exact Or.inl hsmall
    · have hno₄ : ¬ 4 ≤ n.primeFactors.card := fun hfour =>
        not_all_profiles_of_four_prime_factors (Nat.pos_of_ne_zero hsq.ne_zero) hfour h
      have hthree : n.primeFactors.card = 3 := by omega
      obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, hn⟩ := sorted_triple_of_squarefree hsq hthree
      exact Or.inr ⟨p, q, r, hp, hq, hr, hpq, hqr, hn,
        (all_profiles_three_primes_iff hp hq hr hpq hqr).mp (hn ▸ h)⟩
  · rintro (hsmall | ⟨p, q, r, hp, hq, hr, hpq, hqr, rfl, h⟩)
    · have hc : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by
        omega
      rcases hc with hc | hc | hc
      · have hn : n = 1 := by
          simpa [Finset.card_eq_zero.mp hc] using (Nat.prod_primeFactors_of_squarefree hsq).symm
        exact hn ▸ all_profiles_one
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
        have hp' := (Nat.mem_primeFactors.mp (hp ▸ (by simp : p ∈ ({p} : Finset ℕ)))).1
        have hn : p = n := by simpa [hp] using Nat.prod_primeFactors_of_squarefree hsq
        exact hn ▸ all_profiles_prime hp'
      · obtain ⟨p, q, hpq, hp, hq, hn⟩ :=
          (Nat.squarefree_and_primeFactors_card_eq_two_iff n).mp ⟨hsq, hc⟩
        exact hn ▸ all_profiles_two_primes hp hq hpq.ne
    · exact (all_profiles_three_primes_iff hp hq hr hpq hqr).mpr h

end D5.S3.Combinatorics.Permutation.IncreasingRoots.SquarefreeClassification
