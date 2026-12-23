/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nonnegative marginal readings: rank >= 1 + 16 C(N,2), with equality only for N = 2, 3. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank

/-! Least feature rank of a nonnegative marginal reading at a fixed number of cells.

A marginal reading of `N` unit-quaternion cells is `mixture c` for a unique fair law `c`; its
value at the flip configuration of `A` is `∑ S, c S * (-1) ^ |S ∩ A|`, and the reading is
nonnegative everywhere exactly when these flip values are nonnegative. For weights `c` with
nonnegative flip values the inversion `2 ^ N * c S = ∑ A, (-1) ^ |S ∩ A| * flip A` gives
`c S ≤ c ∅`, and for total weight one `1 ≤ 2 ^ N * c ∅` with equality only for the uniform
weights. For a fair law the weighted mean size of a set is `N / 2`, so some set of positive
weight contains more than half of the cells, and the flip value of a pair `{a, b}` of distinct
cells is `4 * w - 1`, where `w` is the weight of the sets containing both cells; so nonnegative
flip values put weight at least one quarter on the sets containing any given pair. Every pair of
cells therefore lies in a set of positive weight. A set of `k` cells contributes `4 ^ k` to the
least feature rank `∑ S with 0 < c S, 4 ^ |S|` and covers `C(k, 2)` pairs, and the empty set
contributes `1`. Hence for every nonempty set `T` of positive weight the rank is at least
`1 + 4 ^ |T| + 16 * (C(N, 2) - C(|T|, 2))`, and every nonnegative marginal reading of `N ≥ 1`
cells has least feature rank at least `1 + 16 * C(N, 2)`, with equality only for two or three
cells.

The bound is attained for two and three cells, each time by exactly one reading: for two
cells by the tensor reading `(1 + ⟪x 0, y 0⟫ * ⟪x 1, y 1⟫) / 2` (rank `17`), and for three cells
by the even reading `(1 + p 0 * p 1 + p 0 * p 2 + p 1 * p 2) / 4` with `p a = ⟪x a, y a⟫`
(rank `49`). -/

open scoped InnerProductSpace Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank

variable {N : ℕ} {c : Finset (Fin N) → ℝ}

/-- The gap between the weight of the empty set and the weight of `S`, scaled by `2 ^ N`, is
the sum of the flip values weighted by `1 - (-1) ^ |S ∩ A|`. -/
private theorem two_pow_mul_sub (c : Finset (Fin N) → ℝ) (S : Finset (Fin N)) :
    2 ^ N * (c ∅ - c S) =
      ∑ A : Finset (Fin N), (1 - (-1) ^ (S ∩ A).card) * mixture c 1 (signFlip A) := by
  have h0 := sum_mixture_one_flip c ∅
  have h1 := sum_mixture_one_flip c S
  simp only [Finset.empty_inter, Finset.card_empty, pow_zero, one_mul] at h0
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, h0, h1]
  ring

/-- The factor `1 - (-1) ^ n` is nonnegative. -/
private theorem one_sub_neg_one_pow_nonneg (n : ℕ) : 0 ≤ 1 - (-1 : ℝ) ^ n := by
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num

/-- If all flip values `∑ S, c S * (-1) ^ |S ∩ A|` are nonnegative, no set carries more weight
than the empty set. -/
theorem le_empty (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) (S : Finset (Fin N)) :
    c S ≤ c ∅ := by
  have h : 0 ≤ 2 ^ N * (c ∅ - c S) := (two_pow_mul_sub c S).symm ▸
    Finset.sum_nonneg fun A _ => mul_nonneg (one_sub_neg_one_pow_nonneg _) (hf A)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity)).mp h)

/-- If all flip values are nonnegative, the set `S` carries as much weight as the empty set
exactly when the flip value vanishes at every `A` meeting `S` in an odd number of cells. -/
theorem eq_empty_iff (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) (S : Finset (Fin N)) :
    c S = c ∅ ↔ ∀ A, Odd (S ∩ A).card → mixture c 1 (signFlip A) = 0 := by
  have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
  have hiff : c S = c ∅ ↔ 2 ^ N * (c ∅ - c S) = 0 := by
    rw [mul_eq_zero, or_iff_right h2, sub_eq_zero, eq_comm]
  rw [hiff, two_pow_mul_sub, Finset.sum_eq_zero_iff_of_nonneg fun A _ =>
    mul_nonneg (one_sub_neg_one_pow_nonneg _) (hf A)]
  refine forall_congr' fun A => ?_
  rcases Nat.even_or_odd (S ∩ A).card with he | ho
  · simp [he.neg_one_pow, Nat.not_odd_iff_even.mpr he]
  · simp only [Finset.mem_univ, true_implies, ho.neg_one_pow, ho]
    constructor
    · intro h
      linarith
    · intro h
      rw [h, mul_zero]

/-- A fair law has total weight one as soon as there is a cell. -/
private theorem sum_eq_one (hc : IsFairLaw c) (a : Fin N) : ∑ S, c S = 1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => a ∈ S), hc.sum_mem a,
    hc.sum_notMem a]
  norm_num

/-- For weights of total one with nonnegative flip values, the empty set carries weight at
least `2 ^ (-N)`, with equality exactly when every set carries weight `2 ^ (-N)`. -/
theorem one_le_two_pow_mul_empty (h1 : ∑ S, c S = 1)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) :
    1 ≤ 2 ^ N * c ∅ ∧ (2 ^ N * c ∅ = 1 ↔ ∀ S, c S = 1 / 2 ^ N) := by
  have hsum : ∑ _S : Finset (Fin N), c ∅ = 2 ^ N * c ∅ := by
    simp [Finset.card_univ, Fintype.card_finset]
  have hle : ∑ S, c S ≤ ∑ _S : Finset (Fin N), c ∅ :=
    Finset.sum_le_sum fun S _ => le_empty hf S
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  refine ⟨by linarith, fun h S => ?_, fun h => ?_⟩
  · have h0 : ∑ T, (c ∅ - c T) = 0 := by
      rw [Finset.sum_sub_distrib]
      linarith
    have hS := (Finset.sum_eq_zero_iff_of_nonneg fun T _ => sub_nonneg.mpr (le_empty hf T)).mp
      h0 S (Finset.mem_univ S)
    rw [eq_div_iff h2.ne', mul_comm, show c S = c ∅ by linarith]
    exact h
  · rw [h ∅]
    field_simp

/-- If the sets containing each cell carry total weight one half, the weights times the sizes
of the sets add up to `N / 2`. -/
theorem sum_mul_card (hc : ∀ a, ∑ S with a ∈ S, c S = 1 / 2) :
    ∑ S, c S * S.card = N / 2 := by
  have h : ∀ S : Finset (Fin N), c S * S.card = ∑ a, if a ∈ S then c S else 0 := by
    intro S
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_filter, hc]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For any weights the flip value of a pair of distinct cells `a, b` is the total weight,
minus twice the weight of the sets containing `a`, minus twice the weight of the sets
containing `b`, plus four times the weight of the sets containing both. -/
theorem mixture_one_flip_pair (c : Finset (Fin N) → ℝ) {a b : Fin N} (hab : a ≠ b) :
    mixture c 1 (signFlip {a, b}) = ∑ S, c S - 2 * ∑ S with a ∈ S, c S -
      2 * ∑ S with b ∈ S, c S + 4 * ∑ S with a ∈ S ∧ b ∈ S, c S := by
  have hS : ∀ S : Finset (Fin N), c S * (-1 : ℝ) ^ (S ∩ {a, b}).card =
      c S - 2 * (if a ∈ S then c S else 0) - 2 * (if b ∈ S then c S else 0) +
        4 * (if a ∈ S ∧ b ∈ S then c S else 0) := by
    intro S
    have hp : (-1 : ℝ) ^ (S ∩ {a, b}).card =
        ∏ x ∈ ({a, b} : Finset (Fin N)), if x ∈ S then -1 else 1 := by
      rw [Finset.prod_ite_mem, Finset.prod_const, Finset.inter_comm]
    rw [hp, Finset.prod_pair hab]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb] <;> ring
  rw [mixture_one_flip]
  simp only [hS, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter]

/-- For a fair law on `N ≥ 1` cells with nonnegative flip values, some set of positive weight
contains more than half of the cells. -/
theorem exists_lt_two_mul_card (hc : IsFairLaw c) (hN : 0 < N)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) : ∃ S, 0 < c S ∧ N < 2 * S.card := by
  by_contra h
  push Not at h
  have h1 := sum_eq_one hc ⟨0, hN⟩
  have h0 := (one_le_two_pow_mul_empty h1 hf).1
  have hc0 : 0 < c ∅ := by
    by_contra h'
    have h2 : (0 : ℝ) < 2 ^ N := by positivity
    nlinarith
  have hlt : ∑ S, c S * (2 * S.card : ℝ) < ∑ S, c S * N := by
    refine Finset.sum_lt_sum (fun S _ => ?_) ⟨∅, Finset.mem_univ _, ?_⟩
    · rcases (hc.nonneg S).lt_or_eq with hS | hS
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h S hS) hS.le
      · rw [← hS, zero_mul, zero_mul]
    · simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
      exact mul_pos hc0 (by exact_mod_cast hN)
  rw [← Finset.sum_mul, h1, one_mul] at hlt
  have hm := sum_mul_card hc.sum_mem
  have e : ∑ S, c S * (2 * S.card : ℝ) = 2 * ∑ S, c S * S.card := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [e, hm] at hlt
  linarith

/-- A set of `k ≠ 2` cells has a feature count `4 ^ k` larger than sixteen times its number
of pairs. -/
private theorem sixteen_mul_choose_lt {k : ℕ} (hk : k ≠ 2) : 16 * k.choose 2 < 4 ^ k := by
  rcases lt_or_ge k 4 with h4 | h4
  · interval_cases k <;> simp_all [Nat.choose]
  · have h2 : 16 ≤ 2 ^ k := (Nat.pow_le_pow_right (by norm_num) h4).trans' (by norm_num)
    have h3 := Nat.choose_lt_two_pow k 2 (by omega)
    calc 16 * k.choose 2 < 2 ^ k * 2 ^ k := by nlinarith
      _ = 4 ^ k := by rw [← mul_pow]; norm_num

/-- A set of `k` cells has a feature count `4 ^ k` at least sixteen times its number of
pairs. -/
private theorem sixteen_mul_choose_le (k : ℕ) : 16 * k.choose 2 ≤ 4 ^ k := by
  rcases eq_or_ne k 2 with rfl | hk
  · decide
  · exact (sixteen_mul_choose_lt hk).le

/-- For a fair law with nonnegative flip values and a nonempty set `T` of positive weight, the
least feature rank `∑ S with 0 < c S, 4 ^ |S|` of its mixture is at least
`1 + 4 ^ |T| + 16 * (C(N, 2) - C(|T|, 2))`. -/
theorem add_sixteen_mul_choose_sub_le (hc : IsFairLaw c)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) {T : Finset (Fin N)} (hT : T.Nonempty)
    (hcT : 0 < c T) :
    1 + 4 ^ T.card + 16 * (N.choose 2 - T.card.choose 2) ≤ ∑ S with 0 < c S, 4 ^ S.card := by
  obtain ⟨a₀, ha₀⟩ := hT
  have h1 := sum_eq_one hc a₀
  set P := Finset.univ.filter fun S : Finset (Fin N) => 0 < c S
  have hemp : ∅ ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := (one_le_two_pow_mul_empty h1 hf).1
    by_contra h
    have h2 : (0 : ℝ) < 2 ^ N := by positivity
    nlinarith
  have hcover : Finset.powersetCard 2 Finset.univ ⊆ P.biUnion (Finset.powersetCard 2) := by
    intro Q hQ
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hQ).2
    have hpos : ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin N) => a ∈ S ∧ b ∈ S), (0 : ℝ) <
        ∑ S with a ∈ S ∧ b ∈ S, c S := by
      rw [Finset.sum_const_zero]
      linarith [hf {a, b}, mixture_one_flip_pair c hab, hc.sum_mem a, hc.sum_mem b]
    obtain ⟨S, hS, hcS⟩ := Finset.exists_lt_of_sum_lt hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    refine Finset.mem_biUnion.mpr ⟨S, by simpa [P] using hcS, Finset.mem_powersetCard.mpr
      ⟨?_, Finset.card_pair hab⟩⟩
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact hS
  have hcount : N.choose 2 ≤ ∑ S ∈ P.erase ∅, S.card.choose 2 := by
    calc N.choose 2 = (Finset.powersetCard 2 (Finset.univ : Finset (Fin N))).card := by
          simp [Finset.card_powersetCard]
      _ ≤ (P.biUnion (Finset.powersetCard 2)).card := Finset.card_le_card hcover
      _ ≤ ∑ S ∈ P, (Finset.powersetCard 2 S).card := Finset.card_biUnion_le
      _ = ∑ S ∈ P.erase ∅, S.card.choose 2 := by
          rw [← Finset.add_sum_erase P _ hemp]
          simp [Finset.card_powersetCard]
  have hTP : T ∈ P.erase ∅ := by
    simp only [P, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.ne_empty_of_mem ha₀, hcT⟩
  have hle : ∑ S ∈ (P.erase ∅).erase T, 16 * S.card.choose 2 ≤
      ∑ S ∈ (P.erase ∅).erase T, 4 ^ S.card :=
    Finset.sum_le_sum fun S _ => sixteen_mul_choose_le _
  rw [← Finset.mul_sum] at hle
  rw [← Finset.add_sum_erase _ _ hTP] at hcount
  rw [← Finset.add_sum_erase P _ hemp, ← Finset.add_sum_erase _ _ hTP, Finset.card_empty,
    pow_zero]
  omega

/-- For a fair law on `N ≥ 1` cells with nonnegative flip values, the least feature rank
`∑ S with 0 < c S, 4 ^ |S|` of its mixture is at least `1 + 16 * C(N, 2)`, and equality forces
`N = 2` or `N = 3`. -/
theorem one_add_sixteen_mul_choose_le (hc : IsFairLaw c) (hN : 0 < N)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) :
    1 + 16 * N.choose 2 ≤ ∑ S with 0 < c S, 4 ^ S.card ∧
      (∑ S with 0 < c S, 4 ^ S.card = 1 + 16 * N.choose 2 → N = 2 ∨ N = 3) := by
  obtain ⟨T, hcT, hT⟩ := exists_lt_two_mul_card hc hN hf
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have h := add_sixteen_mul_choose_sub_le hc hf hTne hcT
  have hTN : T.card ≤ N := (Finset.card_le_univ T).trans_eq (Fintype.card_fin N)
  have hch := Nat.choose_le_choose 2 hTN
  have hle := sixteen_mul_choose_le T.card
  refine ⟨by omega, fun heq => ?_⟩
  rcases eq_or_ne T.card 2 with h2 | h2
  · omega
  · have := sixteen_mul_choose_lt h2
    omega

/-- A sum over the four sets of two cells. -/
private theorem sum_fin_two {M : Type*} [AddCommMonoid M] (g : Finset (Fin 2) → M) :
    ∑ S, g S = g ∅ + g {0} + g {1} + g {0, 1} := by
  rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [add_assoc]

/-- A fair law on two cells with nonnegative flip values has least feature rank `17` exactly
when it is the tensor law, with weight one half on the empty set and on the set of both
cells. -/
theorem rank_eq_seventeen_iff {c : Finset (Fin 2) → ℝ} (hc : IsFairLaw c)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) :
    ∑ S with 0 < c S, 4 ^ S.card = 17 ↔ c = fun S => if Even S.card then 1 / 2 else 0 := by
  have h0 := (one_le_two_pow_mul_empty (sum_eq_one hc 0) hf).1
  have hp := mixture_one_flip_pair c (a := 0) (b := 1) (by decide)
  have hf01 := hf {0, 1}
  have hm0 := hc.sum_mem 0
  have hn0 := hc.sum_notMem 0
  have hm1 := hc.sum_mem 1
  have h1 := sum_eq_one hc 0
  have hnn := hc.nonneg
  rw [hm0, hm1, h1, Finset.sum_filter, sum_fin_two] at hp
  rw [Finset.sum_filter, sum_fin_two] at hm0 hn0 hm1
  simp at hp hm0 hn0 hm1
  rw [Finset.sum_filter, sum_fin_two]
  constructor
  · intro h
    have hc0 : 0 < c ∅ := by linarith
    have hc01 : 0 < c {0, 1} := by linarith
    simp only [hc0, hc01, ite_true, Finset.card_empty, Finset.card_singleton,
      Finset.card_pair (show (0 : Fin 2) ≠ 1 by decide)] at h
    have e0 : c {0} = 0 := by
      refine le_antisymm (not_lt.mp fun hp0 => ?_) (hnn _)
      simp only [hp0, ite_true] at h
      split_ifs at h <;> norm_num at h
    have e1 : c {1} = 0 := by
      refine le_antisymm (not_lt.mp fun hp1 => ?_) (hnn _)
      simp only [hp1, ite_true] at h
      split_ifs at h <;> norm_num at h
    funext S
    have hS := Finset.mem_univ S
    rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide] at hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl <;> simp <;> linarith
  · rintro rfl
    simp

/-- A sum over the eight sets of three cells. -/
private theorem sum_fin_three {M : Type*} [AddCommMonoid M] (g : Finset (Fin 3) → M) :
    ∑ S, g S = g ∅ + g {0} + g {1} + g {2} + g {0, 1} + g {0, 2} + g {1, 2} + g {0, 1, 2} := by
  rw [show (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

/-- A fair law on three cells with nonnegative flip values has least feature rank `49` exactly
when it is the even law, with weight one quarter on the empty set and on each pair of cells. -/
theorem rank_eq_fortyNine_iff {c : Finset (Fin 3) → ℝ} (hc : IsFairLaw c)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) :
    ∑ S with 0 < c S, 4 ^ S.card = 49 ↔ c = fun S => if Even S.card then 1 / 4 else 0 := by
  have h1 := sum_eq_one hc 0
  have h0 := (one_le_two_pow_mul_empty h1 hf).1
  have hp01 := mixture_one_flip_pair c (a := 0) (b := 1) (by decide)
  have hp02 := mixture_one_flip_pair c (a := 0) (b := 2) (by decide)
  have hp12 := mixture_one_flip_pair c (a := 1) (b := 2) (by decide)
  have hf01 := hf {0, 1}
  have hf02 := hf {0, 2}
  have hf12 := hf {1, 2}
  have hm0 := hc.sum_mem 0
  have hm1 := hc.sum_mem 1
  have hm2 := hc.sum_mem 2
  have hnn := hc.nonneg
  rw [hm0, hm1, h1, Finset.sum_filter, sum_fin_three] at hp01
  rw [hm0, hm2, h1, Finset.sum_filter, sum_fin_three] at hp02
  rw [hm1, hm2, h1, Finset.sum_filter, sum_fin_three] at hp12
  rw [Finset.sum_filter, sum_fin_three] at hm0 hm1 hm2
  rw [sum_fin_three] at h1
  simp at hp01 hp02 hp12 hm0 hm1 hm2
  rw [Finset.sum_filter, sum_fin_three]
  constructor
  · intro h
    have hc0 : 0 < c ∅ := by linarith
    simp only [hc0, ite_true, Finset.card_empty, Finset.card_singleton,
      show ({0, 1} : Finset (Fin 3)).card = 2 by decide,
      show ({0, 2} : Finset (Fin 3)).card = 2 by decide,
      show ({1, 2} : Finset (Fin 3)).card = 2 by decide,
      show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide] at h
    have e012 : c {0, 1, 2} = 0 := by
      refine le_antisymm (not_lt.mp fun hq => ?_) (hnn _)
      simp only [hq, ite_true] at h
      omega
    have hq01 : 0 < c {0, 1} := by linarith
    have hq02 : 0 < c {0, 2} := by linarith
    have hq12 : 0 < c {1, 2} := by linarith
    simp only [hq01, hq02, hq12, ite_true] at h
    have e0 : c {0} = 0 := by
      refine le_antisymm (not_lt.mp fun hq => ?_) (hnn _)
      simp only [hq, ite_true] at h
      omega
    have e1 : c {1} = 0 := by
      refine le_antisymm (not_lt.mp fun hq => ?_) (hnn _)
      simp only [hq, ite_true] at h
      omega
    have e2 : c {2} = 0 := by
      refine le_antisymm (not_lt.mp fun hq => ?_) (hnn _)
      simp only [hq, ite_true] at h
      omega
    funext S
    have hS := Finset.mem_univ S
    rw [show (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} by decide] at hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Nat.even_iff] <;>
      linarith
  · rintro rfl
    simp [Nat.even_iff]

/-- Every feature map of a nonnegative marginal reading of `N ≥ 1` unit-quaternion cells into a
real Euclidean space has dimension at least `1 + 16 * C(N, 2)`. -/
theorem one_add_sixteen_mul_choose_le_dim (hN : 0 < N)
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ} (hκ : IsMarginalReading κ)
    (h0 : ∀ x y, 0 ≤ κ x y) {r : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)}
    (hφ : ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) : 1 + 16 * N.choose 2 ≤ r := by
  obtain ⟨c, ⟨hc, rfl⟩, -⟩ := (isMarginalReading_iff κ).mp hκ
  exact (one_add_sixteen_mul_choose_le hc hN fun A => h0 1 (signFlip A)).1.trans
    ((least_feature_rank hc.nonneg).2 ⟨φ, hφ⟩)

/-- If a fair law `c₀` with nonnegative flip values has least feature rank `1 + 16 * C(N, 2)`,
this number is the least feature dimension over all nonnegative marginal readings of `N`
cells. -/
private theorem isLeast_of {c₀ : Finset (Fin N) → ℝ} (hN : 0 < N) (hc₀ : IsFairLaw c₀)
    (hf₀ : ∀ A, 0 ≤ mixture c₀ 1 (signFlip A))
    (hr : ∑ S with 0 < c₀ S, 4 ^ S.card = 1 + 16 * N.choose 2) :
    IsLeast {r : ℕ | ∃ κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ,
      IsMarginalReading κ ∧ (∀ x y, 0 ≤ κ x y) ∧
        ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r), ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ}
      (1 + 16 * N.choose 2) := by
  have hκ := hc₀.isMarginalReading_mixture
  refine ⟨⟨mixture c₀, hκ, fun x y => (Finset.le_inf' _ _ fun A _ => hf₀ A).trans
    (hκ.isLeast.2 ⟨(x, y), rfl⟩), ?_⟩,
    fun r ⟨κ, hκ, h0, φ, hφ⟩ => one_add_sixteen_mul_choose_le_dim hN hκ h0 hφ⟩
  have h := (least_feature_rank hc₀.nonneg).1
  rw [Set.mem_ofPred_eq, hr] at h
  exact h

/-- The tensor law on two cells is a fair law with nonnegative flip values. -/
private theorem even_two :
    IsFairLaw (fun S : Finset (Fin 2) => if Even S.card then (1 / 2 : ℝ) else 0) ∧
      ∀ A, 0 ≤ mixture (fun S : Finset (Fin 2) => if Even S.card then (1 / 2 : ℝ) else 0) 1
        (signFlip A) := by
  refine ⟨⟨fun S => by split_ifs <;> norm_num, fun a => ?_, fun a => ?_⟩, fun A => ?_⟩
  · fin_cases a <;> rw [Finset.sum_filter, sum_fin_two] <;> simp [Nat.even_iff]
  · fin_cases a <;> rw [Finset.sum_filter, sum_fin_two] <;> simp [Nat.even_iff]
  · have hA := Finset.mem_univ A
    rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide] at hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rw [mixture_one_flip, sum_fin_two]
    rcases hA with rfl | rfl | rfl | rfl <;> simp [Nat.even_iff]

/-- The even law on three cells is a fair law with nonnegative flip values. -/
private theorem even_three :
    IsFairLaw (fun S : Finset (Fin 3) => if Even S.card then (1 / 4 : ℝ) else 0) ∧
      ∀ A, 0 ≤ mixture (fun S : Finset (Fin 3) => if Even S.card then (1 / 4 : ℝ) else 0) 1
        (signFlip A) := by
  refine ⟨⟨fun S => by split_ifs <;> norm_num, fun a => ?_, fun a => ?_⟩, fun A => ?_⟩
  · fin_cases a <;> rw [Finset.sum_filter, sum_fin_three] <;> simp [Nat.even_iff] <;> norm_num
  · fin_cases a <;> rw [Finset.sum_filter, sum_fin_three] <;> simp [Nat.even_iff] <;> norm_num
  · have hA := Finset.mem_univ A
    rw [show (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} by decide] at hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rw [mixture_one_flip, sum_fin_three]
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Nat.even_iff] <;>
      norm_num

/-- For `N ≥ 1` unit-quaternion cells, `1 + 16 * C(N, 2)` is the least dimension of a real
Euclidean space carrying a feature map of a nonnegative marginal reading exactly when `N = 2`
or `N = 3`; the least dimensions are then `17` and `49`. -/
theorem isLeast_feature_dim_iff (hN : 0 < N) :
    IsLeast {r : ℕ | ∃ κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ,
      IsMarginalReading κ ∧ (∀ x y, 0 ≤ κ x y) ∧
        ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r), ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ}
      (1 + 16 * N.choose 2) ↔ N = 2 ∨ N = 3 := by
  constructor
  · rintro ⟨⟨κ, hκ, h0, φ, hφ⟩, -⟩
    obtain ⟨c, ⟨hc, rfl⟩, -⟩ := (isMarginalReading_iff κ).mp hκ
    have hb := one_add_sixteen_mul_choose_le hc hN fun A => h0 1 (signFlip A)
    exact hb.2 (le_antisymm ((least_feature_rank hc.nonneg).2 ⟨φ, hφ⟩) hb.1)
  · rintro (rfl | rfl)
    · exact isLeast_of hN even_two.1 even_two.2
        ((rank_eq_seventeen_iff even_two.1 even_two.2).mpr rfl)
    · exact isLeast_of hN even_three.1 even_three.2
        ((rank_eq_fortyNine_iff even_three.1 even_three.2).mpr rfl)

/-- If the fair laws with nonnegative flip values of least feature rank `1 + 16 * C(N, 2)` are
exactly `c₀`, a nonnegative marginal reading has a feature map of that dimension exactly when
it is the mixture of `c₀`. -/
private theorem exists_feature_iff_of {c₀ : Finset (Fin N) → ℝ} (hN : 0 < N)
    (hr : ∀ c : Finset (Fin N) → ℝ, IsFairLaw c → (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
      (∑ S with 0 < c S, 4 ^ S.card = 1 + 16 * N.choose 2 ↔ c = c₀))
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ} (hκ : IsMarginalReading κ)
    (h0 : ∀ x y, 0 ≤ κ x y) :
    (∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin (1 + 16 * N.choose 2)),
      ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) ↔ κ = mixture c₀ := by
  obtain ⟨c, ⟨hc, rfl⟩, -⟩ := (isMarginalReading_iff κ).mp hκ
  have hf : ∀ A, 0 ≤ mixture c 1 (signFlip A) := fun A => h0 1 (signFlip A)
  rw [mixture_injective.eq_iff, ← hr c hc hf]
  constructor
  · rintro ⟨φ, hφ⟩
    exact le_antisymm ((least_feature_rank hc.nonneg).2 ⟨φ, hφ⟩)
      (one_add_sixteen_mul_choose_le hc hN hf).1
  · intro h
    have h' := (least_feature_rank hc.nonneg).1
    rw [Set.mem_ofPred_eq, h] at h'
    exact h'

/-- A nonnegative marginal reading of two unit-quaternion cells has a feature map into
`17`-dimensional real Euclidean space exactly when it is the tensor reading
`(1 + ⟪x 0, y 0⟫ * ⟪x 1, y 1⟫) / 2`. -/
theorem exists_feature_seventeen_iff
    {κ : (Fin 2 → unitary ℍ[ℝ]) → (Fin 2 → unitary ℍ[ℝ]) → ℝ} (hκ : IsMarginalReading κ)
    (h0 : ∀ x y, 0 ≤ κ x y) :
    (∃ φ : (Fin 2 → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin 17), ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) ↔
      κ = tensorReading 2 := by
  have h := exists_feature_iff_of (by norm_num) (fun c hc hf => rank_eq_seventeen_iff hc hf) hκ h0
  have hm : mixture (fun S : Finset (Fin 2) => if Even S.card then (1 / 2 : ℝ) else 0) =
      tensorReading 2 := by
    funext x y
    rw [mixture, sum_fin_two, tensorReading, Fin.prod_univ_two]
    simp [Nat.even_iff]
    ring
  rw [← hm]
  exact h

/-- A nonnegative marginal reading of three unit-quaternion cells has a feature map into
`49`-dimensional real Euclidean space exactly when it is the even reading
`(1 + p 0 * p 1 + p 0 * p 2 + p 1 * p 2) / 4` with `p a = ⟪x a, y a⟫`. -/
theorem exists_feature_fortyNine_iff
    {κ : (Fin 3 → unitary ℍ[ℝ]) → (Fin 3 → unitary ℍ[ℝ]) → ℝ} (hκ : IsMarginalReading κ)
    (h0 : ∀ x y, 0 ≤ κ x y) :
    (∃ φ : (Fin 3 → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin 49), ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) ↔
      κ = fun x y =>
        (1 + ⟪(x 0 : ℍ[ℝ]), (y 0 : ℍ[ℝ])⟫_ℝ * ⟪(x 1 : ℍ[ℝ]), (y 1 : ℍ[ℝ])⟫_ℝ +
          ⟪(x 0 : ℍ[ℝ]), (y 0 : ℍ[ℝ])⟫_ℝ * ⟪(x 2 : ℍ[ℝ]), (y 2 : ℍ[ℝ])⟫_ℝ +
          ⟪(x 1 : ℍ[ℝ]), (y 1 : ℍ[ℝ])⟫_ℝ * ⟪(x 2 : ℍ[ℝ]), (y 2 : ℍ[ℝ])⟫_ℝ) / 4 := by
  have h := exists_feature_iff_of (by norm_num) (fun c hc hf => rank_eq_fortyNine_iff hc hf) hκ h0
  have hm : mixture (fun S : Finset (Fin 3) => if Even S.card then (1 / 4 : ℝ) else 0) =
      fun x y =>
        (1 + ⟪(x 0 : ℍ[ℝ]), (y 0 : ℍ[ℝ])⟫_ℝ * ⟪(x 1 : ℍ[ℝ]), (y 1 : ℍ[ℝ])⟫_ℝ +
          ⟪(x 0 : ℍ[ℝ]), (y 0 : ℍ[ℝ])⟫_ℝ * ⟪(x 2 : ℍ[ℝ]), (y 2 : ℍ[ℝ])⟫_ℝ +
          ⟪(x 1 : ℍ[ℝ]), (y 1 : ℍ[ℝ])⟫_ℝ * ⟪(x 2 : ℍ[ℝ]), (y 2 : ℍ[ℝ])⟫_ℝ) / 4 := by
    funext x y
    rw [mixture, sum_fin_three]
    simp [Nat.even_iff]
    ring
  rw [← hm]
  exact h

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
