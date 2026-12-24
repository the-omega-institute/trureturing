/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The gap above the rank bound grows linearly with the distance of N from the windows. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds

/-! The gap above the rank bound grows linearly outside the windows.

Let `d` be at most the distance from `windowModulus N` to every power of two. The rank of a fair
law of `N ≥ 1` cells with nonnegative flip values is at least
`1 + 2 ^ (N - 1) * rankFactor N + κ * d * 2 ^ (N - 1)`, where `κ` is `1` for `N ≡ 0 (mod 4)`,
`7 / 6` for odd `N` and `49 / 72` for `N ≡ 2 (mod 4)`.

Let `P` be the largest power of two that is at most `windowModulus N`, and put
`D = windowModulus N - P`, so that `d ≤ D` and `d ≤ P - D`. Let `m` be the number of sets of
positive weight with at least `N / 2` cells. If `m + 1 ≤ P`, the weight bound gives a multiple of
`D`, and if `m + 1 ≥ 2 P`, the count bound gives a multiple of `P - D`. In between put
`a = m + 1 - P`. The mass bound caps the weight of these `m` sets, and with this cap the weight
bound is at least a multiple of `D`, or a multiple of `D - a` plus a multiple of
`a * (P - a) / P`. In the second case this suffices for `a ≤ D`, a weighted mean of it and of the
count bound suffices for `D ≤ a ≤ (P + D) / 2`, and the count bound alone for larger `a`. -/

noncomputable section

open scoped InnerProductSpace Quaternion Finset

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds

variable {N : ℕ}

/-- The weight bound under the cap of the mass bound. If `0 < a < P`, `Y ≤ a` and
`Y ≤ P / (P - a) * W`, then `β * (D - Y) + γ * W` is at least `β * D` or at least
`β * (D - a) + γ * (a * (P - a) / P)`. -/
private theorem capped {β γ a P D W Y : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (ha : 0 < a) (haP : a < P)
    (hW : 0 ≤ W) (hYa : Y ≤ a) (hY : Y ≤ P / (P - a) * W) :
    β * D ≤ β * (D - Y) + γ * W ∨
      β * (D - a) + γ * (a * (P - a) / P) ≤ β * (D - Y) + γ * W := by
  have hP : 0 < P := ha.trans haP
  have hg : 0 < P - a := sub_pos.mpr haP
  set s := (P - a) / P with hs
  have hs0 : 0 < s := div_pos hg hP
  have hYW : s * Y ≤ W := by
    have h := mul_le_mul_of_nonneg_left hY hs0.le
    have h1 : s * (P / (P - a) * W) = W := by
      rw [hs]
      field_simp
    linarith
  have hγW := mul_le_mul_of_nonneg_left hYW hγ.le
  have e : a * (P - a) / P = s * a := by
    rw [hs]
    ring
  rw [e]
  rcases le_or_gt Y 0 with h0 | h0
  · left
    have h1 := mul_nonpos_of_nonneg_of_nonpos hβ.le h0
    have h2 := mul_nonneg hγ.le hW
    linarith
  · rcases le_or_gt β (γ * s) with h | h
    · left
      have := mul_le_mul_of_nonneg_right h h0.le
      linarith
    · right
      have := mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr hYa)
      linarith

/-- The case analysis. From the count bound `β' * (m + 1 - M) ≤ E`, the weight bound
`β * (M - 1 - X) + γ * W ≤ E`, `X ≤ m`, and the cap of `X` in terms of `W` when `m + 1 < 2 P`, it
follows that `κ * d ≤ E` if `d ≤ M - P` and `d ≤ 2 P - M` and `κ` satisfies four inequalities. -/
private theorem case_bound {β β' γ κ d m X W M P E : ℝ} (hβ : 0 < β) (hβ' : 0 < β') (hγ : 0 < γ)
    (hκ : 0 ≤ κ) (h1 : 2 * κ ≤ β') (h2 : κ ≤ β) (h3 : 2 * κ ≤ γ)
    (h4 : 4 * (κ * (β + β')) ≤ β' * γ) (hd : 0 < d) (hdM : d ≤ M - P) (hdP : d ≤ 2 * P - M)
    (hW : 0 ≤ W) (hXm : X ≤ m)
    (hcap : m + 1 < 2 * P → X ≤ P - 1 + P / (2 * P - 1 - m) * W)
    (hR : β' * (m + 1 - M) ≤ E) (hA : β * (M - 1 - X) + γ * W ≤ E) : κ * d ≤ E := by
  obtain ⟨D, rfl⟩ : ∃ D, M = P + D := ⟨M - P, by ring⟩
  obtain ⟨a, rfl⟩ : ∃ a, m = P - 1 + a := ⟨m + 1 - P, by ring⟩
  have hdD : d ≤ D := by linarith
  have hdPD : d ≤ P - D := by linarith
  have hP : 0 < P := by linarith
  have hκd : 0 ≤ κ * d := mul_nonneg hκ hd.le
  have hβD : κ * d ≤ β * D := mul_le_mul h2 hdD hd.le hβ.le
  have hR' : β' * (a - D) ≤ E := by linarith
  rcases le_or_gt a 0 with ha | ha
  · have h5 := mul_nonneg hβ.le (by linarith : 0 ≤ P - 1 - X)
    have h6 := mul_nonneg hγ.le hW
    linarith
  rcases le_or_gt P a with haP | haP
  · have h5 := mul_le_mul_of_nonneg_left (by linarith : d ≤ a - D) hβ'.le
    have h6 := mul_le_mul_of_nonneg_right (by linarith : κ ≤ β') hd.le
    linarith
  have hcap' := hcap (by linarith)
  rw [show 2 * P - 1 - (P - 1 + a) = P - a by ring] at hcap'
  have hE : κ * d ≤ E ∨ β * (D - a) + γ * (a * (P - a) / P) ≤ E := by
    rcases capped (D := D) hβ hγ ha haP hW (by linarith : X - (P - 1) ≤ a)
      (by linarith : X - (P - 1) ≤ P / (P - a) * W) with h | h
    · left
      linarith
    · right
      linarith
  rcases hE with hE | hE
  · exact hE
  have hdiv : ∀ x y : ℝ, x * P ≤ y → x ≤ y / P := fun x y h => (le_div_iff₀ hP).mpr h
  rcases le_or_gt a D with haD | haD
  · -- `a ≤ D`: linear interpolation between `a = 0` and `a = D`
    have hD : 0 < D := ha.trans_le haD
    have h5 : d / 2 ≤ D * (P - D) / P := by
      refine hdiv _ _ ?_
      rcases le_total D (P - D) with h | h
      · nlinarith
      · nlinarith
    have h6 : κ * d ≤ γ * (D * (P - D) / P) := by
      have := mul_le_mul_of_nonneg_left h5 hγ.le
      have := mul_le_mul_of_nonneg_right h3 hd.le
      linarith
    have h7 : a / D * (D * (P - D) / P) ≤ a * (P - a) / P := by
      rw [show a / D * (D * (P - D) / P) = a * (P - D) / P by field_simp]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) ha.le) hP.le
    have h8 := mul_le_mul_of_nonneg_left h7 hγ.le
    have h9 : 0 ≤ a / D := by positivity
    have h10 : 0 ≤ 1 - a / D := sub_nonneg.mpr ((div_le_one hD).mpr haD)
    have h11 := mul_le_mul_of_nonneg_left h6 h9
    have h12 := mul_le_mul_of_nonneg_left hβD h10
    have h13 : (1 - a / D) * (β * D) = β * (D - a) := by field_simp
    rw [h13] at h12
    linarith
  rcases le_or_gt (2 * a) (P + D) with h2a | h2a
  · have h5 : d / 4 ≤ a * (P - a) / P := by
      refine hdiv _ _ ?_
      rcases le_total (2 * a) P with h | h
      · nlinarith
      · nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hβ'.le hγ.le)
    have h7 := mul_le_mul_of_nonneg_right h4 hd.le
    have h8 := mul_le_mul_of_nonneg_left hR' hβ.le
    have h9 := mul_le_mul_of_nonneg_left hE hβ'.le
    refine le_of_mul_le_mul_left ?_ (add_pos hβ hβ')
    linarith
  · have h5 := mul_le_mul_of_nonneg_left (by linarith : d / 2 ≤ a - D) hβ'.le
    have h6 := mul_le_mul_of_nonneg_right h1 hd.le
    linarith

/-- The excess of the rank is nonnegative. -/
private theorem rankExcess_nonneg (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) : 0 ≤ rankExcess c := by
  have h := rank_lower_bound hN hc (le_empty hf) (hf _)
  have h1 : ((1 + 2 ^ (N - 1) * rankFactor N : ℕ) : ℝ) ≤
      ((∑ S with 0 < c S, 4 ^ #S : ℕ) : ℝ) := by exact_mod_cast h
  rw [rank_eq] at h1
  push_cast at h1
  exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 2 ^ (N - 1))).mp (by linarith)

/-- The excess of the rank from a count bound and a weight bound with coefficients `β'`, `β` and
`γ`. -/
private theorem mul_le_rankExcess (hN : 1 ≤ N) {d : ℕ}
    (hd : ∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|) {c : Finset (Fin N) → ℝ}
    (hc : IsFairLaw c) (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) {β β' γ κ : ℝ} (hβ : 0 < β)
    (hβ' : 0 < β') (hγ : 0 < γ) (hκ : 0 ≤ κ) (h1 : 2 * κ ≤ β') (h2 : κ ≤ β) (h3 : 2 * κ ≤ γ)
    (h4 : 4 * (κ * (β + β')) ≤ β' * γ)
    (hR : β' * ((#(largeSets c) : ℝ) + 1 - windowModulus N) ≤ rankExcess c)
    (hA : β * (windowModulus N - 1 - largeMass c) + γ * smallMass c ≤ rankExcess c) :
    κ * d ≤ rankExcess c := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simpa using rankExcess_nonneg hN hc hf
  have hM : windowModulus N ≠ 0 := by
    unfold windowModulus
    split_ifs <;> omega
  set p := Nat.log 2 (windowModulus N)
  have hlo : 2 ^ p ≤ windowModulus N := Nat.pow_log_le_self 2 hM
  have hhi : windowModulus N < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hlo' : (2 : ℤ) ^ p ≤ windowModulus N := by exact_mod_cast hlo
  have hhi' : (windowModulus N : ℤ) < 2 ^ (p + 1) := by exact_mod_cast hhi
  have hd1 := hd p
  have hd2 := hd (p + 1)
  rw [abs_of_nonneg (by linarith)] at hd1
  rw [abs_of_neg (by linarith), pow_succ] at hd2
  have hd1' : (d : ℝ) ≤ windowModulus N - 2 ^ p := by exact_mod_cast hd1
  have hd2' : (d : ℝ) ≤ -(windowModulus N - 2 ^ p * 2) := by exact_mod_cast hd2
  exact case_bound hβ hβ' hγ hκ h1 h2 h3 h4 (by exact_mod_cast hd0) hd1' (by linarith)
    (smallMass_nonneg (hc.nonneg ∅)) (largeMass_le_card (le_empty hf))
    (fun h => largeMass_le hc.nonneg hf (by exact_mod_cast h)) hR hA

/-- The linear gap for `N ≡ 0 (mod 4)`. If `d` is at most the distance from `windowModulus N` to
every power of two, the rank of a fair law with nonnegative flip values exceeds the bound
`1 + 2 ^ (N - 1) * rankFactor N` by at least `d * 2 ^ (N - 1)`. -/
theorem rank_add_mul_le_of_mod_zero (hN : 1 ≤ N) (h4 : N % 4 = 0) {d : ℕ}
    (hd : ∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|) {c : Finset (Fin N) → ℝ}
    (hc : IsFairLaw c) (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) :
    1 + 2 ^ (N - 1) * rankFactor N + d * 2 ^ (N - 1) ≤ ∑ S with 0 < c S, 4 ^ #S := by
  have h := mul_le_rankExcess hN hd hc hf (κ := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (count_bound_even hN (by omega) hc (le_empty hf))
    (weight_bound_zero h4 hc (le_empty hf) (hf _))
  simpa using (add_le_mul_rank_iff c d 1).mpr (by simpa using h)

/-- The linear gap for odd `N`. If `d` is at most the distance from `windowModulus N` to every power
of two, the rank of a fair law with nonnegative flip values exceeds the bound
`1 + 2 ^ (N - 1) * rankFactor N` by at least `7 / 6 * d * 2 ^ (N - 1)`; here multiplied by `6`. -/
theorem rank_add_mul_le_of_odd (h2 : N % 2 = 1) {d : ℕ}
    (hd : ∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|) {c : Finset (Fin N) → ℝ}
    (hc : IsFairLaw c) (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) :
    6 * (1 + 2 ^ (N - 1) * rankFactor N) + 7 * d * 2 ^ (N - 1) ≤
      6 * ∑ S with 0 < c S, 4 ^ #S := by
  have h := mul_le_rankExcess (by omega) hd hc hf (κ := 7 / 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (count_bound_odd h2 hc (le_empty hf) (hf _)) (weight_bound_odd h2 hc (le_empty hf))
  exact (add_le_mul_rank_iff c (7 * d) 6).mpr (by push_cast; linarith)

/-- The linear gap for `N ≡ 2 (mod 4)`. If `d` is at most the distance from `windowModulus N` to
every power of two, the rank of a fair law with nonnegative flip values exceeds the bound
`1 + 2 ^ (N - 1) * rankFactor N` by at least `49 / 72 * d * 2 ^ (N - 1)`; here multiplied by
`72`. -/
theorem rank_add_mul_le_of_mod_two (h4 : N % 4 = 2) {d : ℕ}
    (hd : ∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|) {c : Finset (Fin N) → ℝ}
    (hc : IsFairLaw c) (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) :
    72 * (1 + 2 ^ (N - 1) * rankFactor N) + 49 * d * 2 ^ (N - 1) ≤
      72 * ∑ S with 0 < c S, 4 ^ #S := by
  have h := mul_le_rankExcess (by omega) hd hc hf (κ := 49 / 72) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (count_bound_even (by omega) (by omega) hc (le_empty hf))
    (weight_bound_two h4 hc (le_empty hf))
  exact (add_le_mul_rank_iff c (49 * d) 72).mpr (by push_cast; linarith)

/-- The linear gap. If `N ≥ 1` and `d` is at most the distance from `windowModulus N` to every power
of two, the rank `∑ S with 0 < c S, 4 ^ |S|` of a fair law with nonnegative flip values exceeds the
bound `1 + 2 ^ (N - 1) * rankFactor N` by at least `49 / 72 * d * 2 ^ (N - 1)`; here multiplied by
`72`. -/
theorem rank_add_mul_le (hN : 1 ≤ N) {d : ℕ}
    (hd : ∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|) {c : Finset (Fin N) → ℝ}
    (hc : IsFairLaw c) (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) :
    72 * (1 + 2 ^ (N - 1) * rankFactor N) + 49 * d * 2 ^ (N - 1) ≤
      72 * ∑ S with 0 < c S, 4 ^ #S := by
  have hN4 : N % 4 = 0 ∨ N % 2 = 1 ∨ N % 4 = 2 := by omega
  have h0 : 0 ≤ d * 2 ^ (N - 1) := Nat.zero_le _
  rcases hN4 with h | h | h
  · have := rank_add_mul_le_of_mod_zero hN h hd hc hf
    linarith
  · have := rank_add_mul_le_of_odd h hd hc hf
    linarith
  · exact rank_add_mul_le_of_mod_two h hd hc hf

/-- The linear gap for feature maps, for `N ≡ 0 (mod 4)`. If `N ≥ 1` and `d` is at most the
distance from `windowModulus N` to every power of two, the dimension `r` of every feature map of a
nonnegative marginal reading of `N` cells into a Euclidean space exceeds
`1 + 2 ^ (N - 1) * rankFactor N` by at least `d * 2 ^ (N - 1)`. -/
theorem rank_add_mul_le_dim_of_mod_zero (hN : 1 ≤ N) (h4 : N % 4 = 0) {d : ℕ}
    (hd : ∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|)
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ} (hκ : IsMarginalReading κ)
    (h0 : ∀ x y, 0 ≤ κ x y) {r : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)}
    (hφ : ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) :
    1 + 2 ^ (N - 1) * rankFactor N + d * 2 ^ (N - 1) ≤ r := by
  obtain ⟨c, ⟨hc, rfl⟩, -⟩ := (isMarginalReading_iff κ).mp hκ
  exact (rank_add_mul_le_of_mod_zero hN h4 hd hc fun A => h0 1 (signFlip A)).trans
    ((least_feature_rank hc.nonneg).2 ⟨φ, hφ⟩)

/-- The linear gap for feature maps, for odd `N`. If `d` is at most the distance from
`windowModulus N` to every power of two, the dimension `r` of every feature map of a nonnegative
marginal reading of `N` cells into a Euclidean space exceeds `1 + 2 ^ (N - 1) * rankFactor N` by at
least `7 / 6 * d * 2 ^ (N - 1)`; here multiplied by `6`. -/
theorem rank_add_mul_le_dim_of_odd (h2 : N % 2 = 1) {d : ℕ}
    (hd : ∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|)
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ} (hκ : IsMarginalReading κ)
    (h0 : ∀ x y, 0 ≤ κ x y) {r : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)}
    (hφ : ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) :
    6 * (1 + 2 ^ (N - 1) * rankFactor N) + 7 * d * 2 ^ (N - 1) ≤ 6 * r := by
  obtain ⟨c, ⟨hc, rfl⟩, -⟩ := (isMarginalReading_iff κ).mp hκ
  exact (rank_add_mul_le_of_odd h2 hd hc fun A => h0 1 (signFlip A)).trans
    (Nat.mul_le_mul_left _ ((least_feature_rank hc.nonneg).2 ⟨φ, hφ⟩))

/-- The linear gap for feature maps, for `N ≡ 2 (mod 4)`. If `d` is at most the distance from
`windowModulus N` to every power of two, the dimension `r` of every feature map of a nonnegative
marginal reading of `N` cells into a Euclidean space exceeds `1 + 2 ^ (N - 1) * rankFactor N` by at
least `49 / 72 * d * 2 ^ (N - 1)`; here multiplied by `72`. -/
theorem rank_add_mul_le_dim_of_mod_two (h4 : N % 4 = 2) {d : ℕ}
    (hd : ∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|)
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ} (hκ : IsMarginalReading κ)
    (h0 : ∀ x y, 0 ≤ κ x y) {r : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)}
    (hφ : ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) :
    72 * (1 + 2 ^ (N - 1) * rankFactor N) + 49 * d * 2 ^ (N - 1) ≤ 72 * r := by
  obtain ⟨c, ⟨hc, rfl⟩, -⟩ := (isMarginalReading_iff κ).mp hκ
  exact (rank_add_mul_le_of_mod_two h4 hd hc fun A => h0 1 (signFlip A)).trans
    (Nat.mul_le_mul_left _ ((least_feature_rank hc.nonneg).2 ⟨φ, hφ⟩))

/-- The linear gap for feature maps. If `N ≥ 1` and `d` is at most the distance from
`windowModulus N` to every power of two, the dimension `r` of every feature map of a nonnegative
marginal reading of `N` cells into a Euclidean space exceeds `1 + 2 ^ (N - 1) * rankFactor N` by at
least `49 / 72 * d * 2 ^ (N - 1)`; here multiplied by `72`. -/
theorem rank_add_mul_le_dim (hN : 1 ≤ N) {d : ℕ}
    (hd : ∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|)
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ} (hκ : IsMarginalReading κ)
    (h0 : ∀ x y, 0 ≤ κ x y) {r : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)}
    (hφ : ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) :
    72 * (1 + 2 ^ (N - 1) * rankFactor N) + 49 * d * 2 ^ (N - 1) ≤ 72 * r := by
  obtain ⟨c, ⟨hc, rfl⟩, -⟩ := (isMarginalReading_iff κ).mp hκ
  exact (rank_add_mul_le hN hd hc fun A => h0 1 (signFlip A)).trans
    (Nat.mul_le_mul_left _ ((least_feature_rank hc.nonneg).2 ⟨φ, hφ⟩))

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap
