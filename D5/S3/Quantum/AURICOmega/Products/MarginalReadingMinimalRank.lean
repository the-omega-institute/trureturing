/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rank of a nonnegative fair law via one positive set; ranks 17 and 49 at 2 and 3 cells. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound

/-! Least feature rank of nonnegative marginal readings of two and three cells.

A marginal reading of `N` unit-quaternion cells is `mixture c` for a unique fair law `c`, and it
is nonnegative everywhere exactly when its flip values are nonnegative. For such a law the empty
set has positive weight and every pair of cells lies in a set of positive weight
(`MarginalReadingWeightBounds`). A set of `k` cells contributes `4 ^ k` to the least feature rank
`∑ S with 0 < c S, 4 ^ |S|` and covers `C(k, 2)` pairs, and the empty set contributes `1`. Hence
for every nonempty set `T` of positive weight the rank is at least
`1 + 4 ^ |T| + 16 * (C(N, 2) - C(|T|, 2))`.

The general lower bound `1 + 2 ^ (N - 1) * rankFactor N` on the rank is proved in
`MarginalReadingRankBound`; it is `17` for two cells and `49` for three cells. This module
describes the equality cases there: for two and three cells the bound is attained by exactly one
reading each, for two cells by the tensor reading `(1 + ⟪x 0, y 0⟫ * ⟪x 1, y 1⟫) / 2` and for
three cells by the even reading `(1 + p 0 * p 1 + p 0 * p 2 + p 1 * p 2) / 4` with
`p a = ⟪x a, y a⟫`. -/

open scoped InnerProductSpace Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
open D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank

variable {N : ℕ} {c : Finset (Fin N) → ℝ}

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

/-- If the bound `n = 1 + 2 ^ (N - 1) * rankFactor N` is the least feature rank exactly of the
fair law `c₀` among the fair laws with nonnegative flip values, a nonnegative marginal reading
has a feature map of dimension `n` exactly when it is the mixture of `c₀`. -/
private theorem exists_feature_iff_of {c₀ : Finset (Fin N) → ℝ} {n : ℕ} (hN : 1 ≤ N)
    (hn : 1 + 2 ^ (N - 1) * rankFactor N = n)
    (hr : ∀ c : Finset (Fin N) → ℝ, IsFairLaw c → (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
      (∑ S with 0 < c S, 4 ^ S.card = n ↔ c = c₀))
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ} (hκ : IsMarginalReading κ)
    (h0 : ∀ x y, 0 ≤ κ x y) :
    (∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin n), ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) ↔
      κ = mixture c₀ := by
  obtain ⟨c, ⟨hc, rfl⟩, -⟩ := (isMarginalReading_iff κ).mp hκ
  have hf : ∀ A, 0 ≤ mixture c 1 (signFlip A) := fun A => h0 1 (signFlip A)
  rw [mixture_injective.eq_iff, ← hr c hc hf]
  constructor
  · rintro ⟨φ, hφ⟩
    exact le_antisymm ((least_feature_rank hc.nonneg).2 ⟨φ, hφ⟩)
      (hn ▸ rank_lower_bound hN hc (le_empty hf) (hf _))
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
  have h := exists_feature_iff_of (by norm_num) (by decide)
    (fun c hc hf => rank_eq_seventeen_iff hc hf) hκ h0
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
  have h := exists_feature_iff_of (by norm_num) (by decide)
    (fun c hc hf => rank_eq_fortyNine_iff hc hf) hκ h0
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
