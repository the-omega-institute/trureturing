/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingTripleBound
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingTripleBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For N = 3 * 2^p - 3 with p >= 2 the rank bound improves by 2^p * 2^(N - 1). -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds

/-! The gap above the rank bound for `N = 3 * 2 ^ p - 3` cells, `p ≥ 2`.

For these `N` the rank of a fair law with nonnegative flip values is at least
`1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1)`.

Write `P = 2 ^ p`, so that `windowModulus N = 3 P / 2`, and let `m` be the number of sets of
positive weight with at least `N / 2` cells. If `m + 1 ≤ P`, the weight bound gives the claim, and
if `m + 1 ≥ 7 P / 4`, the count bound does. In between put `a = m + 1 - P`. The mass bound caps the
weight of these `m` sets, relative to the empty set, by `P - 1 + P / (P - a) * W`, where `W` is the
relative weight of the smaller nonempty sets. If `P / (P - a) ≤ 7 / 2`, this and the weight bound
suffice. Otherwise `a > 5 P / 7`, and the certificate with coefficients `3 + t`, `3 - t` and `4`,
where `t = (P - a) / (2 a)`, together with the cap bounds the excess below by `4 a - 2 P + t P`,
which is at least `P`. -/

noncomputable section

open scoped InnerProductSpace Quaternion Finset

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingTripleBound

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds

variable {N : ℕ}

/-- The mixed certificate for `N ≡ 1 (mod 4)`. For `0 ≤ t ≤ 1 / 5` the excess of the rank is
at least `4 m + (3 + t) N - (3 - t) - 2 t X + (1 + 2 t) W - rankFactor N`, where `m` is the number
of large sets and `X` and `W` are the weights of the large and of the small sets relative to the
empty set. -/
private theorem mixed_bound (hN : 1 ≤ N) (h4 : N % 4 = 1) {c : Finset (Fin N) → ℝ}
    (hc : IsFairLaw c) (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) {t : ℝ} (ht : 0 ≤ t)
    (ht5 : t ≤ 1 / 5) :
    4 * #(largeSets c) + (3 + t) * N - (3 - t) - 2 * t * largeMass c + (1 + 2 * t) * smallMass c -
      rankFactor N ≤ rankExcess c := by
  refine le_rankExcess hN hc hf (by linarith) (fun k j hk => ?_) fun k j hk hj0 => ?_
  · rcases lt_or_ge j 5 with hj | hj
    · rcases Nat.even_or_odd k with hs | hs <;> rw [hs.neg_one_pow] <;> obtain ⟨r, hr⟩ := hs <;>
        interval_cases j <;> first | omega | (constructor <;> norm_num; linarith)
    · have h1 := twelve_mul_add_four_le hj
      have h5 : (5 : ℝ) ≤ j := by exact_mod_cast hj
      have h6 : t * j ≤ 1 / 5 * j := mul_le_mul_of_nonneg_right ht5 (by linarith)
      rcases neg_one_pow_eq_or ℝ k with hs | hs <;> rw [hs] <;> constructor <;> linarith
  · rcases lt_or_ge j 3 with hj | hj
    · rcases Nat.even_or_odd k with hs | hs <;> rw [hs.neg_one_pow] <;> obtain ⟨r, hr⟩ := hs <;>
        interval_cases j <;> first | omega | (norm_num; linarith)
    · have h3 : (3 : ℝ) ≤ j := by exact_mod_cast hj
      have h6 : 0 ≤ t * j := mul_nonneg ht (by linarith)
      refine le_trans ?_ (by positivity : (0 : ℝ) ≤ 2 / 2 ^ j)
      rcases neg_one_pow_eq_or ℝ k with hs | hs <;> rw [hs] <;> linarith

/-- For `N = 3 * 2 ^ p - 3` with `p ≥ 2` the excess of the rank is at least `2 ^ p`. -/
private theorem two_pow_le_rankExcess {p : ℕ} (hp : 2 ≤ p) (hNp : N = 3 * 2 ^ p - 3)
    {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c) (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) :
    2 ^ p ≤ rankExcess c := by
  obtain ⟨q, hq, hq1⟩ : ∃ q, 2 ^ p = 4 * q ∧ 1 ≤ q :=
    ⟨2 ^ (p - 2), by rw [← pow_mul_pow_sub 2 hp]; norm_num, Nat.one_le_two_pow⟩
  have hN : 1 ≤ N := by omega
  have h4 : N % 4 = 1 := by omega
  obtain ⟨hr, hM⟩ := (rankFactor_windowModulus_cast hN).2.1 h4
  have hNR : (N : ℝ) = 3 * 2 ^ p - 3 := by
    have : N + 3 = 3 * 2 ^ p := by omega
    have : (N + 3 : ℝ) = 3 * 2 ^ p := by exact_mod_cast this
    linarith
  have hcount := count_bound_odd hN (by omega) hc hf
  have hweight := weight_bound_odd hN (by omega) hc hf
  have hXm := largeMass_le_card hc.nonneg hf
  have hW := smallMass_nonneg hc.nonneg
  have hmass := largeMass_le hN hc hf (p := p)
  have hlt : #(largeSets c) + 1 < 2 * 2 ^ p ↔ (#(largeSets c) : ℝ) + 1 < 2 * 2 ^ p := by
    exact_mod_cast Iff.rfl
  have hmix := fun t : ℝ => mixed_bound hN h4 hc hf (t := t)
  rw [hlt] at hmass
  rw [hr] at hmix
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  generalize (2 : ℝ) ^ p = P at *
  generalize (windowModulus N : ℝ) = M at *
  generalize (N : ℝ) = n at *
  generalize (#(largeSets c) : ℝ) = m at *
  generalize largeMass c = X at *
  generalize smallMass c = W at *
  generalize rankExcess c = E at *
  subst hNR
  rcases le_or_gt (m + 1) P with h1 | h1
  · linarith
  rcases le_or_gt (7 * P) (4 * (m + 1)) with h2 | h2
  · linarith
  obtain ⟨a, rfl⟩ : ∃ a, m = P - 1 + a := ⟨m + 1 - P, by ring⟩
  have ha : 0 < a := by linarith
  have hg : 0 < P - a := by linarith
  have hcap := hmass (by linarith)
  rw [show 2 * P - 1 - (P - 1 + a) = P - a by ring] at hcap
  rcases le_or_gt (P / (P - a)) (7 / 2) with h3 | h3
  · have := mul_le_mul_of_nonneg_right h3 hW
    linarith
  · rw [lt_div_iff₀ hg] at h3
    have ht0 : 0 ≤ (P - a) / (2 * a) := by positivity
    have ht5 : (P - a) / (2 * a) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h5 := hmix _ ht0 ht5
    have h6 := mul_le_mul_of_nonneg_left hcap (mul_nonneg zero_le_two ht0)
    have h7 : 2 * ((P - a) / (2 * a)) * (P / (P - a) * W) = (1 + 2 * ((P - a) / (2 * a))) * W := by
      field_simp
      ring
    have h8 : 3 * P - 4 * a ≤ (P - a) / (2 * a) * P := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_pos (by linarith : 0 < 7 * a - 5 * P) ha, sq_nonneg (7 * a - 5 * P)]
    rw [mul_add, h7] at h6
    linarith

/-- The gap for `N = 3 * 2 ^ p - 3` cells, `p ≥ 2`. The rank `∑ S with 0 < c S, 4 ^ |S|` of a fair
law with nonnegative flip values exceeds the bound `1 + 2 ^ (N - 1) * rankFactor N` by at least
`2 ^ p * 2 ^ (N - 1)`. -/
theorem rank_add_two_pow_le {p : ℕ} (hp : 2 ≤ p) (hN : N = 3 * 2 ^ p - 3)
    {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c) (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) :
    1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1) ≤ ∑ S with 0 < c S, 4 ^ #S := by
  have h := mul_le_mul_of_nonneg_left (two_pow_le_rankExcess hp hN hc hf)
    (by positivity : (0 : ℝ) ≤ 2 ^ (N - 1))
  have h1 : ((1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1) : ℕ) : ℝ) ≤
      ((∑ S with 0 < c S, 4 ^ #S : ℕ) : ℝ) := by
    rw [rank_eq]
    push_cast
    linarith
  exact_mod_cast h1

/-- The gap for feature maps. For `N = 3 * 2 ^ p - 3` with `p ≥ 2`, every feature map of a
nonnegative marginal reading of `N` cells into a Euclidean space has dimension at least
`1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1)`. -/
theorem rank_add_two_pow_le_dim {p : ℕ} (hp : 2 ≤ p) (hN : N = 3 * 2 ^ p - 3)
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ} (hκ : IsMarginalReading κ)
    (h0 : ∀ x y, 0 ≤ κ x y) {r : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)}
    (hφ : ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) :
    1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1) ≤ r := by
  obtain ⟨c, ⟨hc, rfl⟩, -⟩ := (isMarginalReading_iff κ).mp hκ
  exact (rank_add_two_pow_le hp hN hc fun A => h0 1 (signFlip A)).trans
    ((least_feature_rank hc.nonneg).2 ⟨φ, hφ⟩)

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingTripleBound
