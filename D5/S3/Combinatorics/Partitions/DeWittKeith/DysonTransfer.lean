/- GID: D5/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/DeWittKeith/DysonTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Dyson-even count differs from the proposed even count by a divisor-sum difference. -/

import D5.S3.Combinatorics.Partitions.DeWittKeith.Progressions
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-!
# DeWitt–Keith's valuation swap

In Lemma 9 of arXiv:2507.13566v1, order the two products temporarily by
their residues modulo four. The valuation swap preserves that order.
-/

namespace D5.S3.Combinatorics.Partitions.DeWittKeith

open ArithmeticFunction

private abbrev Class (N : ℕ) (c : ℕ × ℕ × ℕ × ℕ) :=
  {x : AtWeight N // x.val.parityClass = c}

private abbrev OEOE (N : ℕ) := Class N (1, 0, 1, 0)
private abbrev EOEO (N : ℕ) := Class N (0, 1, 0, 1)

/-- The data of a pair, before imposing an order on sizes. -/
@[ext] private structure Row where
  size : ℕ
  mult : ℕ
  size_pos : 0 < size
  mult_pos : 0 < mult

private def Row.mass (r : Row) := r.size * r.mult

private def Partition.first (x : Partition) : Row :=
  ⟨x.a, x.m, x.b_pos.trans x.size_lt, x.m_pos⟩

private def Partition.second (x : Partition) : Row :=
  ⟨x.b, x.k, x.b_pos, x.k_pos⟩

private def ordered (r s : Row) (h : s.size < r.size) : Partition :=
  ⟨r.size, s.size, r.mult, s.mult, h, s.size_pos, r.mult_pos, s.mult_pos⟩

private def arrange (r s : Row) (h : r.size ≠ s.size) : Partition :=
  if hrs : s.size < r.size then ordered r s hrs else ordered s r (by omega)

private theorem arrange_weight (r s : Row) (h : r.size ≠ s.size) :
    (arrange r s h).weight = r.mass + s.mass := by
  unfold arrange
  split <;> simp [ordered, Partition.weight, Row.mass, Nat.add_comm]

private def Partition.heavy (x : Partition) : Row :=
  if x.first.mass % 4 = 0 then x.first else x.second

private def Partition.light (x : Partition) : Row :=
  if x.first.mass % 4 = 0 then x.second else x.first

private theorem even_product (r : Row) (h : r.size % 2 = 0 ∨ r.mult % 2 = 0) :
    r.mass % 2 = 0 := by
  rcases h with h | h <;> simp [Row.mass, Nat.mul_mod r.size r.mult 2, h]

private theorem residue_of_even (r : Row) (h : r.mass % 2 = 0) :
    r.mass % 4 = 0 ∨ r.mass % 4 = 2 := by omega

private theorem heavy_light (x : Partition) (hN : x.weight % 4 = 2)
    (h₁ : x.first.mass % 2 = 0) (h₂ : x.second.mass % 2 = 0) :
    x.heavy.mass % 4 = 0 ∧ x.light.mass % 4 = 2 := by
  change (x.first.mass + x.second.mass) % 4 = 2 at hN
  rcases residue_of_even _ h₁ with h | h <;> simp [Partition.heavy, Partition.light, h] <;> omega

private theorem arrange_heavy_light (r s : Row) (hne : r.size ≠ s.size)
    (hr : r.mass % 4 = 0) (hs : s.mass % 4 = 2) :
    (arrange r s hne).heavy = r ∧ (arrange r s hne).light = s := by
  have different : s.mass % 4 ≠ 0 := by omega
  unfold arrange
  split <;> simp [Partition.heavy, Partition.light, ordered, Partition.first, Partition.second, hr, different]

private theorem arrange_of_partition (x : Partition) (h : x.heavy.size ≠ x.light.size) :
    arrange x.heavy x.light h = x := by
  have hs := x.size_lt
  unfold Partition.heavy Partition.light at h ⊢
  split
  · simp [arrange, Partition.first, Partition.second, hs, ordered]
  · have hn : ¬ x.a < x.b := by omega
    simp [arrange, Partition.first, Partition.second, hn, ordered]

private def Row.HasParity (r : Row) (e : ℕ) : Prop :=
  r.size % 2 = e ∧ r.mult % 2 = 1 - e

private def Oriented (N e : ℕ) :=
  {rs : Row × Row // rs.1.mass + rs.2.mass = N ∧ rs.1.mass % 4 = 0 ∧
    rs.2.mass % 4 = 2 ∧ rs.1.HasParity e ∧ rs.2.HasParity e ∧ rs.1.size ≠ rs.2.size}

private def parityClassEquivOriented (N e : ℕ) (hN : N % 4 = 2) (he : e < 2) :
    Class N (e, 1 - e, e, 1 - e) ≃ Oriented N e := by
  let toOriented (x : Class N (e, 1 - e, e, 1 - e)) : Oriented N e := by
    have hp₁ : x.val.val.first.HasParity e := by
      have h := x.property
      simp [Partition.parityClass] at h
      exact ⟨h.1, h.2.1⟩
    have hp₂ : x.val.val.second.HasParity e := by
      have h := x.property
      simp [Partition.parityClass] at h
      exact ⟨h.2.2.1, h.2.2.2⟩
    have even_of_parity (r : Row) (h : r.HasParity e) : r.mass % 2 = 0 := by
      apply even_product
      obtain ⟨h₁, h₂⟩ := h
      omega
    have hv : x.val.val.weight % 4 = 2 := by rw [x.val.property, hN]
    obtain ⟨hh, hl⟩ := heavy_light _ hv (even_of_parity _ hp₁) (even_of_parity _ hp₂)
    have hw : x.val.val.first.mass + x.val.val.second.mass = N := x.val.property
    have ht := x.val.val.size_lt
    refine ⟨(x.val.val.heavy, x.val.val.light), ?_, hh, hl, ?_, ?_, ?_⟩
    · unfold Partition.heavy Partition.light
      split <;> simpa [Nat.add_comm] using hw
    · simp only [Partition.heavy]
      split <;> assumption
    · simp only [Partition.light]
      split <;> assumption
    · simp only [Partition.heavy, Partition.light]
      split <;> simp [Partition.first, Partition.second] <;> omega
  let fromOriented (rs : Oriented N e) : Class N (e, 1 - e, e, 1 - e) := by
    obtain ⟨hw, _, _, hr, hs, hne⟩ := rs.property
    refine ⟨⟨arrange rs.val.1 rs.val.2 hne, (arrange_weight _ _ _).trans hw⟩, ?_⟩
    unfold arrange
    split <;> simp [Partition.parityClass, ordered, hr.1, hr.2, hs.1, hs.2]
  refine ⟨toOriented, fromOriented, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    exact arrange_of_partition x.val.val (toOriented x).property.2.2.2.2.2
  · intro rs
    apply Subtype.ext
    obtain ⟨_, hr, hs, _, _, hne⟩ := rs.property
    exact Prod.ext (arrange_heavy_light _ _ hne hr hs).1
      (arrange_heavy_light _ _ hne hr hs).2

private abbrev power (n : ℕ) : ℕ := 2 ^ n.factorization 2
private abbrev oddPart (n : ℕ) : ℕ := n / power n

private theorem oddPart_mod_two {n : ℕ} (hn : 0 < n) : oddPart n % 2 = 1 := by
  have h := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  change ¬2 ∣ oddPart n at h
  rw [Nat.dvd_iff_mod_eq_zero] at h
  omega

private theorem oddPart_of_odd {n : ℕ} (hn : n % 2 = 1) : oddPart n = n :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).2
    (Or.inr (by rw [Nat.dvd_iff_mod_eq_zero, hn]; decide))

private theorem power_mul_oddPart (n : ℕ) : power n * oddPart n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

private theorem power_even {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) :
    power n % 2 = 0 := by
  have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero he
  have hf := (Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn.ne' hd)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  rw [show power n = 2 ^ (j + 1) by unfold power; rw [hj], pow_succ]
  exact Nat.mul_mod_left _ _

/-- Swap the valuations in a size–multiplicity pair. -/
private def Row.swapValuation (r : Row) : Row :=
  ⟨power r.mult * oddPart r.size, power r.size * oddPart r.mult,
    Nat.mul_pos (Nat.ordProj_pos _ 2) (Nat.ordCompl_pos 2 r.size_pos.ne'),
    Nat.mul_pos (Nat.ordProj_pos _ 2) (Nat.ordCompl_pos 2 r.mult_pos.ne')⟩

private theorem swapValuation_mass (r : Row) : r.swapValuation.mass = r.mass := by
  unfold Row.swapValuation Row.mass
  calc
    (power r.mult * oddPart r.size) * (power r.size * oddPart r.mult) =
        (power r.size * oddPart r.size) * (power r.mult * oddPart r.mult) := by ring
    _ = r.size * r.mult := by rw [power_mul_oddPart, power_mul_oddPart]

private theorem swapValuation_oddPart (r : Row) :
    oddPart r.swapValuation.size = oddPart r.size ∧
    oddPart r.swapValuation.mult = oddPart r.mult :=
  ⟨Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two
    (by rw [Nat.dvd_iff_mod_eq_zero, oddPart_mod_two r.size_pos]; decide),
   Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two
    (by rw [Nat.dvd_iff_mod_eq_zero, oddPart_mod_two r.mult_pos]; decide)⟩

private theorem power_swapValuation (r : Row) :
    power r.swapValuation.size = power r.mult ∧
    power r.swapValuation.mult = power r.size := by
  have h₁ := power_mul_oddPart r.swapValuation.size
  have h₂ := power_mul_oddPart r.swapValuation.mult
  rw [(swapValuation_oddPart r).1] at h₁
  rw [(swapValuation_oddPart r).2] at h₂
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.ordCompl_pos 2 r.size_pos.ne') h₁,
    Nat.eq_of_mul_eq_mul_right (Nat.ordCompl_pos 2 r.mult_pos.ne') h₂⟩

private theorem swapValuation_involutive : Function.Involutive Row.swapValuation := by
  intro r
  have hsz : r.swapValuation.swapValuation.size = r.size := by
    change power r.swapValuation.mult * oddPart r.swapValuation.size = r.size
    rw [(power_swapValuation r).2, (swapValuation_oddPart r).1, power_mul_oddPart]
  have hm : r.swapValuation.swapValuation.mult = r.mult := by
    change power r.swapValuation.size * oddPart r.swapValuation.mult = r.mult
    rw [(power_swapValuation r).1, (swapValuation_oddPart r).2, power_mul_oddPart]
  exact Row.ext hsz hm

private theorem swapValuation_parity (r : Row) (e : ℕ) (he : e < 2)
    (h : r.HasParity e) : r.swapValuation.HasParity (1 - e) := by
  have mod_eq (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
      (power n * oddPart m) % 2 = n % 2 := by
    rw [Nat.mul_mod, oddPart_mod_two hm, mul_one, Nat.mod_mod]
    by_cases h : n % 2 = 0
    · rw [power_even hn h, h]
    · have ho : n % 2 = 1 := by omega
      have hp : power n = 1 := by
        simp [Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero, ho]; decide : ¬2 ∣ n)]
      rw [hp, ho]
  obtain ⟨hs, hm⟩ := h
  unfold Row.HasParity
  change (power r.mult * oddPart r.size) % 2 = 1 - e ∧
    (power r.size * oddPart r.mult) % 2 = 1 - (1 - e)
  rw [mod_eq _ _ r.mult_pos r.size_pos, mod_eq _ _ r.size_pos r.mult_pos]
  omega

private def DistinctOddParts (N : ℕ) :=
  {rs : Oriented N 0 // oddPart rs.val.1.size ≠ oddPart rs.val.2.size}

private def EqualOddParts (N : ℕ) :=
  {rs : Oriented N 0 // oddPart rs.val.1.size = oddPart rs.val.2.size}

private def swapToDistinct {N : ℕ} (rs : Oriented N 1) : DistinctOddParts N := by
  obtain ⟨hw, h₁, h₂, hp₁, hp₂, hne⟩ := rs.property
  have hodd : oddPart rs.val.1.swapValuation.size ≠ oddPart rs.val.2.swapValuation.size := by
    rw [(swapValuation_oddPart _).1, (swapValuation_oddPart _).1,
      oddPart_of_odd hp₁.1, oddPart_of_odd hp₂.1]
    exact hne
  refine ⟨⟨(rs.val.1.swapValuation, rs.val.2.swapValuation), ?_⟩, hodd⟩
  exact ⟨by simpa only [swapValuation_mass] using hw,
    by simpa only [swapValuation_mass] using h₁,
    by simpa only [swapValuation_mass] using h₂,
    swapValuation_parity _ 1 (by decide) hp₁,
    swapValuation_parity _ 1 (by decide) hp₂,
    fun he => hodd (congrArg oddPart he)⟩

private def swapFromDistinct {N : ℕ} (rs : DistinctOddParts N) : Oriented N 1 := by
  obtain ⟨hw, h₁, h₂, hp₁, hp₂, _⟩ := rs.val.property
  have hodd₁ := swapValuation_parity _ 0 (by decide) hp₁
  have hodd₂ := swapValuation_parity _ 0 (by decide) hp₂
  refine ⟨(rs.val.val.1.swapValuation, rs.val.val.2.swapValuation), ?_⟩
  refine ⟨by simpa only [swapValuation_mass] using hw,
    by simpa only [swapValuation_mass] using h₁,
    by simpa only [swapValuation_mass] using h₂, hodd₁, hodd₂, ?_⟩
  intro he
  apply rs.property
  rw [← (swapValuation_oddPart rs.val.val.1).1,
    ← (swapValuation_oddPart rs.val.val.2).1, he]

private def swapEquivDistinct (N : ℕ) : Oriented N 1 ≃ DistinctOddParts N where
  toFun := swapToDistinct
  invFun := swapFromDistinct
  left_inv rs := Subtype.ext (Prod.ext (swapValuation_involutive rs.val.1)
    (swapValuation_involutive rs.val.2))
  right_inv rs := Subtype.ext (Subtype.ext (Prod.ext
    (swapValuation_involutive rs.val.val.1) (swapValuation_involutive rs.val.val.2)))

/-- Lemma 9's injection, swapping valuations in both pairs and sorting by size. -/
def valuationSwap {N : ℕ} (hN : N % 4 = 2) :
    OEOE N ↪ EOEO N :=
  ((parityClassEquivOriented N 1 hN (by decide)).trans
    (swapEquivDistinct N)).toEmbedding.trans
    ((Function.Embedding.subtype _).trans
      (parityClassEquivOriented N 0 hN (by decide)).symm.toEmbedding)

/-- The image of the valuation swap consists precisely of the distinct-odd-part tuples. -/
theorem mem_range_valuationSwap {N : ℕ} (hN : N % 4 = 2) (x : EOEO N) :
    x ∈ Set.range (valuationSwap hN) ↔ oddPart x.val.val.a ≠ oddPart x.val.val.b := by
  let toEven := parityClassEquivOriented N 0 hN (by decide)
  let toOdd := parityClassEquivOriented N 1 hN (by decide)
  have hswap : ∀ y : OEOE N, toEven (valuationSwap hN y) =
      (swapEquivDistinct N (toOdd y)).val := fun y => toEven.apply_symm_apply _
  have orientNe : oddPart (toEven x).val.1.size ≠ oddPart (toEven x).val.2.size ↔
      oddPart x.val.val.a ≠ oddPart x.val.val.b := by
    dsimp [toEven, parityClassEquivOriented]
    change (oddPart x.val.val.heavy.size ≠ oddPart x.val.val.light.size) ↔ _
    unfold Partition.heavy Partition.light
    split <;> simp [Partition.first, Partition.second, ne_comm]
  rw [← orientNe]
  constructor
  · rintro ⟨y, rfl⟩
    rw [hswap]
    exact (swapEquivDistinct N (toOdd y)).property
  · intro h
    let z : DistinctOddParts N := ⟨toEven x, h⟩
    refine ⟨toOdd.symm ((swapEquivDistinct N).symm z), toEven.injective ?_⟩
    rw [hswap, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem complement_mass_two (r : Row) (hm : r.mass % 4 = 2)
    (hp : r.HasParity 0) : power r.size = 2 := by
  have hpos := Nat.Prime.factorization_pos_of_dvd Nat.prime_two r.size_pos.ne'
    (Nat.dvd_of_mod_eq_zero hp.1)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  cases j with
  | zero => simp [power, hj]
  | succ j =>
    have hd : 4 ∣ r.size := by
      rw [← power_mul_oddPart r.size]
      refine dvd_mul_of_dvd_left ?_ _
      unfold power
      rw [hj, pow_succ, pow_succ]
      exact ⟨2 ^ j, by ring⟩
    have hh := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd r.mult)
    change r.mass % 4 = 0 at hh
    omega

private theorem factorization_pow_mul_odd {d : ℕ} (hd : d % 2 = 1) (j : ℕ) :
    (2 ^ j * d).factorization 2 = j := by
  have hd' : ¬2 ∣ d := by rw [Nat.dvd_iff_mod_eq_zero, hd]; decide
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) (by omega : d ≠ 0)]
  simp [Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hd']

private theorem power_pow_mul_odd {d : ℕ} (hd : d % 2 = 1) (j : ℕ) :
    power (2 ^ j * d) = 2 ^ j := by
  unfold power
  rw [factorization_pow_mul_odd hd]

private theorem oddPart_two_mul_odd {d : ℕ} (hd : d % 2 = 1) :
    oddPart (2 * d) = d := by
  have hd' : ¬2 ∣ d := by rw [Nat.dvd_iff_mod_eq_zero, hd]; decide
  simpa only [pow_one] using Nat.ordCompl_pow_mul_of_not_dvd 1 Nat.prime_two hd'

private theorem oddPart_pow_mul_odd {d : ℕ} (hd : d % 2 = 1) (j : ℕ) :
    oddPart (2 ^ j * d) = d :=
  Nat.ordCompl_pow_mul_of_not_dvd j Nat.prime_two
    (by rw [Nat.dvd_iff_mod_eq_zero, hd]; decide)

private theorem complement_exponent (r : Row) (hm : r.mass % 4 = 0)
    (hp : r.HasParity 0) : 2 ≤ r.size.factorization 2 := by
  have hpos := Nat.Prime.factorization_pos_of_dvd Nat.prime_two r.size_pos.ne'
    (Nat.dvd_of_mod_eq_zero hp.1)
  by_contra! hl
  have he : r.size.factorization 2 = 1 := by omega
  have hs : r.size = 2 * oddPart r.size := by
    simpa [power, he] using (power_mul_oddPart r.size).symm
  have hodd := oddPart_mod_two r.size_pos
  have hmult : r.mult % 2 = 1 := hp.2
  have ht : (oddPart r.size * r.mult) % 2 = 1 := by
    rw [Nat.mul_mod, hodd, hmult]
  change (r.size * r.mult) % 4 = 0 at hm
  rw [hs, Nat.mul_assoc] at hm
  omega

private theorem odd_quotient {M d : ℕ} (hM : M % 2 = 1) (hd : d ∣ M) :
    (M / d) % 2 = 1 ∧ d % 2 = 1 := by
  have h := Nat.mul_div_cancel' hd
  have hprod := congrArg (· % 2) h
  rw [Nat.mul_mod d (M / d), hM] at hprod
  rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with hz | ho
  · simp [hz] at hprod
  · simp [ho] at hprod
    exact ⟨hprod, ho⟩

private def EvenSplit (M : ℕ) :=
  Σ d : ↥M.divisors, {x : ℕ // 0 < x ∧ x % 2 = 0 ∧ x < M / d.val}

/-- Divisor and even product contribution recovered from a complement tuple. -/
private def complementToSplit {M : ℕ} (hM : M % 2 = 1)
    (rs : EqualOddParts (2 * M)) : EvenSplit M := by
  let r := rs.val.val.1
  let s := rs.val.val.2
  let d := oddPart s.size
  let t := r.size.factorization 2 - 1
  have hd : 0 < d := Nat.ordCompl_pos 2 s.size_pos.ne'
  have htd : 0 < t := by
    have h := complement_exponent r rs.val.property.2.1 rs.val.property.2.2.2.1
    omega
  have hexp : r.size.factorization 2 = t + 1 := by
    dsimp [t] at htd ⊢
    omega
  have hr : r.size = 2 * (2 ^ t) * d := by
    have he : oddPart r.size = d := rs.property
    rw [← power_mul_oddPart r.size, he]
    unfold power
    rw [hexp, pow_succ, Nat.mul_comm (2 ^ t) 2]
  have hs : s.size = 2 * d := by
    rw [← power_mul_oddPart s.size, complement_mass_two s
      rs.val.property.2.2.1 rs.val.property.2.2.2.2.1]
  let x := 2 ^ t * r.mult
  have hw : r.size * r.mult + s.size * s.mult = 2 * M := rs.val.property.1
  rw [hr, hs] at hw
  have hsum : d * (x + s.mult) = M := by
    have he : 2 * (d * (x + s.mult)) = 2 * M := by
      dsimp [x]
      linear_combination hw
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he
  have hdM : d ∣ M := ⟨x + s.mult, hsum.symm⟩
  have hq : M / d = x + s.mult := by
    rw [← hsum, Nat.mul_div_cancel_left _ hd]
  have hx : x % 2 = 0 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero htd.ne'
    dsimp [x]
    rw [hj, pow_succ, mul_comm (2 ^ j) 2, mul_assoc]
    exact Nat.mul_mod_right _ _
  exact ⟨⟨d, Nat.mem_divisors.mpr ⟨hdM, by omega⟩⟩,
    ⟨x, Nat.mul_pos (pow_pos (by decide) _) r.mult_pos, hx, by rw [hq]; exact Nat.lt_add_of_pos_right s.mult_pos⟩⟩

/-- Construct the same-odd-part tuple from the even contribution and the divisor. -/
private def complementFromSplit {M : ℕ} (hM : M % 2 = 1)
    (p : EvenSplit M) : EqualOddParts (2 * M) := by
  let d := p.1.val
  let x := p.2.val
  let y := M / d - x
  have hdiv := (Nat.mem_divisors.mp p.1.property).1
  change d ∣ M at hdiv
  obtain ⟨hqOdd, hdOdd⟩ := odd_quotient hM hdiv
  have hd : 0 < d := by omega
  have hx : 0 < x := p.2.property.1
  have hxEven : x % 2 = 0 := p.2.property.2.1
  have hxLt : x < M / d := p.2.property.2.2
  have hy : 0 < y := by dsimp [y]; omega
  have hyOdd : y % 2 = 1 := by dsimp [y]; omega
  have hpEven := power_even hx hxEven
  have hpower : 1 < power x := by
    have h := Nat.ordProj_pos x 2
    change 0 < power x at h
    omega
  let r : Row := ⟨2 * power x * d, oddPart x, by positivity, Nat.ordCompl_pos 2 hx.ne'⟩
  let s : Row := ⟨2 * d, y, by omega, hy⟩
  have hr : r.mass = 2 * d * x := by
    change 2 * power x * d * oddPart x = 2 * d * x
    calc
      2 * power x * d * oddPart x = 2 * d * (power x * oddPart x) := by ring
      _ = 2 * d * x := by rw [power_mul_oddPart]
  have hs : s.mass = 2 * d * y := rfl
  have hxSum : x + y = M / d := by dsimp [y]; omega
  have hw : r.mass + s.mass = 2 * M := by
    rw [hr, hs, ← Nat.mul_add, hxSum, mul_assoc, Nat.mul_div_cancel' hdiv]
  have hr4 : r.mass % 4 = 0 := by
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hxEven
    rw [hr, show 2 * d * x = 4 * (d * u) by rw [hu]; ring]
    simp
  have hs4 : s.mass % 4 = 2 := by
    have hdy : (d * y) % 2 = 1 := by rw [Nat.mul_mod, hdOdd, hyOdd]
    rw [hs, mul_assoc]
    omega
  have hlt : s.size < r.size := by
    change 2 * d < 2 * power x * d
    exact Nat.mul_lt_mul_of_pos_right (by omega) hd
  have hoddR : oddPart r.size = d := by
    change oddPart (2 * power x * d) = d
    rw [show 2 * power x = 2 ^ (x.factorization 2 + 1) by
      rw [pow_succ, mul_comm]]
    exact oddPart_pow_mul_odd hdOdd _
  have hoddS : oddPart s.size = d := oddPart_two_mul_odd hdOdd
  refine ⟨⟨(r,s), hw, hr4, hs4, ?_, ?_, hlt.ne'⟩, hoddR.trans hoddS.symm⟩
  · exact ⟨Nat.mod_eq_zero_of_dvd ⟨power x * d, by dsimp [r]; ring⟩, oddPart_mod_two hx⟩
  · exact ⟨by change 2 * d % 2 = 0; omega, hyOdd⟩

private def complementEquivEvenSplit {M : ℕ} (hM : M % 2 = 1) :
    EqualOddParts (2 * M) ≃ EvenSplit M where
  toFun := complementToSplit hM
  invFun := complementFromSplit hM
  left_inv rs := by
    let r := rs.val.val.1
    let s := rs.val.val.2
    let d := oddPart s.size
    let t := r.size.factorization 2 - 1
    let x := 2 ^ t * r.mult
    have hd := oddPart_mod_two s.size_pos
    have hrOdd : r.mult % 2 = 1 := rs.val.property.2.2.2.1.2
    have ht := complement_exponent r rs.val.property.2.1 rs.val.property.2.2.2.1
    have hexp : t + 1 = r.size.factorization 2 := by
      dsimp [t]
      omega
    have hr : 2 * power x * d = r.size := by
      change 2 * power (2 ^ t * r.mult) * d = r.size
      rw [power_pow_mul_odd hrOdd]
      calc
        2 * 2 ^ t * d = 2 ^ (t + 1) * d := by rw [pow_succ, mul_comm (2 ^ t) 2]
        _ = r.size := by
          rw [hexp, ← show oddPart r.size = d from rs.property, power_mul_oddPart]
    have hs : 2 * d = s.size := by
      have h := power_mul_oddPart s.size
      change power s.size * d = s.size at h
      rwa [complement_mass_two s rs.val.property.2.2.1 rs.val.property.2.2.2.2.1] at h
    have hsum : M / d = x + s.mult := by
      have hw : r.size * r.mult + s.size * s.mult = 2 * M := rs.val.property.1
      have hm : 2 * d * (x + s.mult) = 2 * M := by
        rw [← hr, ← hs, show power x = 2 ^ t from power_pow_mul_odd hrOdd t] at hw
        dsimp [x]
        linear_combination hw
      have hq : d * (x + s.mult) = M :=
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by simpa only [mul_assoc] using hm)
      rw [← hq, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
    have hm : oddPart x = r.mult := oddPart_pow_mul_odd hrOdd t
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact Row.ext hr hm
    · exact Row.ext hs (by change M / d - x = s.mult; rw [hsum]; omega)
  right_inv p := by
    let d := p.1.val
    let x := p.2.val
    have hdiv : d ∣ M := (Nat.mem_divisors.mp p.1.property).1
    have hd := (odd_quotient hM hdiv).2
    have he : (2 * power x * d).factorization 2 = x.factorization 2 + 1 := by
      rw [show 2 * power x = 2 ^ (x.factorization 2 + 1) by rw [pow_succ, mul_comm]]
      exact factorization_pow_mul_odd hd _
    apply Sigma.subtype_ext
    · apply Subtype.ext
      change oddPart (2 * d) = d
      exact oddPart_two_mul_odd hd
    · change 2 ^ ((2 * power x * d).factorization 2 - 1) * oddPart x = x
      rw [he, Nat.add_sub_cancel, power_mul_oddPart]

private def complementIndexEquiv (M : ℕ) (hM : M % 2 = 1) :
    EvenSplit M ≃ Σ d : ↥M.divisors, Fin ((M / d.val) / 2) :=
  Equiv.sigmaCongrRight fun d => by
    have hq := (odd_quotient hM (Nat.mem_divisors.mp d.property).1).1
    exact
      { toFun := fun x => ⟨x.val / 2 - 1, by
          obtain ⟨hx, he, hl⟩ := x.property
          omega⟩
        invFun := fun i => ⟨2 * (i.val + 1), by
          have hi := i.isLt
          omega⟩
        left_inv := fun x => Subtype.ext (by
          obtain ⟨hx, he, _⟩ := x.property
          change 2 * (x.val / 2 - 1 + 1) = x.val
          omega)
        right_inv := fun i => Fin.ext (by
          change 2 * (i.val + 1) / 2 - 1 = i.val
          omega) }

/-- The complement of the valuation swap is indexed by a divisor of M and
a positive even summand below the complementary divisor. -/
def valuationSwapComplementEquiv {M : ℕ} (hM : M % 2 = 1) :
    {x : EOEO (2 * M) // x ∉ Set.range (valuationSwap (by omega : (2 * M) % 4 = 2))} ≃
      Σ d : ↥M.divisors, Fin ((M / d.val) / 2) := by
  have hN : (2 * M) % 4 = 2 := by omega
  let toEven := parityClassEquivOriented (2 * M) 0 hN (by decide)
  have h (x : EOEO (2 * M)) :
      x ∉ Set.range (valuationSwap hN) ↔
        oddPart (toEven x).val.1.size = oddPart (toEven x).val.2.size := by
    rw [mem_range_valuationSwap, not_not]
    dsimp [toEven, parityClassEquivOriented]
    change oddPart x.val.val.a = oddPart x.val.val.b ↔
      oddPart x.val.val.heavy.size = oddPart x.val.val.light.size
    unfold Partition.heavy Partition.light
    split <;> simp [Partition.first, Partition.second, eq_comm]
  exact (toEven.subtypeEquiv h).trans
    (complementEquivEvenSplit hM |>.trans (complementIndexEquiv M hM))

open scoped Classical in
/-- Twice the complement count is the divisor sum minus the divisor count. -/
theorem twice_card_valuationSwapComplement {M : ℕ} (hM : M % 2 = 1) :
    2 * Fintype.card
      {x : EOEO (2 * M) // x ∉ Set.range (valuationSwap (by omega : (2 * M) % 4 = 2))} +
      M.divisors.card = sigma 1 M := by
  rw [Fintype.card_congr (valuationSwapComplementEquiv hM), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hs : (∑ _ ∈ M.divisors, (1 : ℕ)) = M.divisors.card := by simp
  rw [Finset.sum_coe_sort M.divisors (fun d => M / d / 2), Finset.mul_sum,
    ← hs, ← Finset.sum_add_distrib]
  rw [ArithmeticFunction.sigma_one_apply, ← Nat.sum_div_divisors M (fun d : ℕ => d)]
  apply Finset.sum_congr rfl
  intro d hd
  have hq := (odd_quotient hM (Nat.mem_divisors.mp hd).1).1
  change 2 * (M / d / 2) + 1 = M / d
  omega

/-- Lemma 9 in the equivalent form with natural-number cardinalities and no division. -/
theorem lemmaNine {M : ℕ} (hM : M % 2 = 1) :
    2 * Fintype.card (EOEO (2 * M)) + M.divisors.card =
      2 * Fintype.card (OEOE (2 * M)) + sigma 1 M := by
  classical
  have hN : (2 * M) % 4 = 2 := by omega
  let f := valuationSwap hN
  have hpart := Fintype.card_congr (Equiv.sumCompl (fun x : EOEO (2 * M) => x ∈ Set.range f))
  rw [Fintype.card_sum, Fintype.card_range f] at hpart
  have hc := twice_card_valuationSwapComplement hM
  change 2 * Fintype.card {x : EOEO (2 * M) // x ∉ Set.range f} +
    M.divisors.card = sigma 1 M at hc
  omega

private def conjugationEquiv {N : ℕ} {c d : ℕ × ℕ × ℕ × ℕ}
    (hcd : ∀ x : Partition, x.parityClass = c → x.conjugate.parityClass = d)
    (hdc : ∀ x : Partition, x.parityClass = d → x.conjugate.parityClass = c) :
    Class N c ≃ Class N d where
  toFun x := ⟨⟨x.val.val.conjugate, (Partition.weight_conjugate _).trans x.val.property⟩,
    hcd _ x.property⟩
  invFun x := ⟨⟨x.val.val.conjugate, (Partition.weight_conjugate _).trans x.val.property⟩,
    hdc _ x.property⟩
  left_inv x := Subtype.ext (Subtype.ext (Partition.conjugate_involutive x.val.val))
  right_inv x := Subtype.ext (Subtype.ext (Partition.conjugate_involutive x.val.val))

private theorem card_EOEE (N : ℕ) :
    Fintype.card (Class N (0, 1, 0, 0)) = Fintype.card (OEOE N) := by
  apply Fintype.card_congr
  apply conjugationEquiv
  all_goals
    intro x h
    have hlt := x.size_lt
    simp only [Partition.parityClass, Partition.conjugate, Prod.mk.injEq] at h ⊢
    omega

private theorem card_EEOE (N : ℕ) :
    Fintype.card (Class N (0, 0, 1, 0)) = Fintype.card (EOEO N) := by
  apply Fintype.card_congr
  apply conjugationEquiv
  all_goals
    intro x h
    have hlt := x.size_lt
    simp only [Partition.parityClass, Partition.conjugate, Prod.mk.injEq] at h ⊢
    omega

private theorem card_three_classes (N : ℕ) (c d e : ℕ × ℕ × ℕ × ℕ)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    Fintype.card {x : AtWeight N // x.val.parityClass = c ∨
      x.val.parityClass = d ∨ x.val.parityClass = e} =
      Fintype.card (Class N c) + Fintype.card (Class N d) + Fintype.card (Class N e) := by
  classical
  unfold Class
  simp only [Fintype.card_subtype, Finset.filter_or]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · omega
  · apply Finset.disjoint_filter.mpr
    intro x _ hd he
    exact hde (hd.symm.trans he)
  · rw [Finset.disjoint_union_right]
    constructor <;> apply Finset.disjoint_filter.mpr
    · intro x _ hc hd
      exact hcd (hc.symm.trans hd)
    · intro x _ hc he
      exact hce (hc.symm.trans he)

private theorem rankTwo_even_count {N : ℕ} (hN : N % 4 = 2) :
    rankCount N Partition.rankTwo 0 =
      2 * Fintype.card (OEOE N) + Fintype.card (Class N (1, 0, 0, 1)) := by
  have h := Fintype.card_congr (Equiv.subtypeEquivRight
    (fun x : AtWeight N => (x.val.even_rank_classes (by rw [x.property, hN])).1))
  change rankCount N Partition.rankTwo 0 = _ at h
  rw [h, card_three_classes N _ _ _ (by decide) (by decide) (by decide), card_EOEE, two_mul]

private theorem dyson_even_count {N : ℕ} (hN : N % 4 = 2) :
    rankCount N Partition.dyson 0 =
      2 * Fintype.card (EOEO N) + Fintype.card (Class N (1, 0, 0, 1)) := by
  have h := Fintype.card_congr (Equiv.subtypeEquivRight
    (fun x : AtWeight N => (x.val.even_rank_classes (by rw [x.property, hN])).2))
  change rankCount N Partition.dyson 0 = _ at h
  rw [h, card_three_classes N _ _ _ (by decide) (by decide) (by decide), card_EEOE, two_mul]

/-- The Dyson-even count exceeds the proposed-even count by exactly the
sum of positive divisors of M minus their number. -/
theorem dyson_even_eq_rankTwo_even_add_divisor_difference {M : ℕ} (hM : M % 2 = 1) :
    (rankCount (2 * M) Partition.dyson 0 : ℤ) =
      rankCount (2 * M) Partition.rankTwo 0 + sigma 1 M - M.divisors.card := by
  have hN : (2 * M) % 4 = 2 := by omega
  rw [dyson_even_count hN, rankTwo_even_count hN]
  have h := lemmaNine hM
  omega

/-- Supplies the Dyson input to the existing conjecture reduction. -/
theorem Progression.dyson_even_transfer (p : Progression) (n : ℕ) :
    (rankCount (p.weight n) Partition.dyson 0 : ℤ) =
      rankCount (p.weight n) Partition.rankTwo 0 +
        sigma 1 (p.halfWeight n) - (p.halfWeight n).divisors.card := by
  rw [p.weight_eq_twice_halfWeight]
  exact dyson_even_eq_rankTwo_even_add_divisor_difference (p.halfWeight_odd n)

end D5.S3.Combinatorics.Partitions.DeWittKeith
