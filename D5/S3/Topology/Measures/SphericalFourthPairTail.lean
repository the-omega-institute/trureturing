/- GID: D5/S3/Topology/Measures/SphericalFourthPairTail
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/SphericalFourthPairTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The attained joint closed tail for two distinct coordinates at a prescribed fourth moment. -/

import D5.S3.Topology.Measures.SphericalFourthTail
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-! The upper boundary for the second factorial moment of the closed threshold
count gives the sharp simultaneous tail of two distinct spherical coordinates. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace D5.S3.Topology.Measures.SphericalFourthPairTail
open SphericalFourthTail

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

/-- The number of ordered distinct pairs in a threshold count of size `k`. -/
def pairCount (k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) - 1)

private theorem pairCount_nonneg (k : ℕ) : 0 ≤ pairCount k := by
  cases k with
  | zero => simp [pairCount]
  | succ k => simp [pairCount, Nat.cast_succ]; positivity

private theorem pairCount_mono {k K : ℕ} (hk : k ≤ K) : pairCount k ≤ pairCount K := by
  by_cases h : k = 0
  · simpa [h, pairCount] using pairCount_nonneg K
  · have hk' : (k : ℝ) ≤ K := by exact_mod_cast hk
    have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact mul_le_mul hk' (sub_le_sub_right hk' 1) (sub_nonneg.mpr h₁) (Nat.cast_nonneg K)

private def pairFirst (d K : ℕ) : ℕ := min K (d / 2 + 1)

/-- The last maximizing count for the secant slope from the uniform profile. -/
private theorem pairFirst_max {d K k : ℕ} (hk : k ≤ K) :
    ((k : ℝ) - 1) * ((d : ℝ) - k) ≤
      ((pairFirst d K : ℝ) - 1) * ((d : ℝ) - pairFirst d K) := by
  let J := pairFirst d K
  have hJ : J ≤ d / 2 + 1 := min_le_right _ _
  have hprod : 0 ≤ ((J : ℝ) - k) * ((d : ℝ) + 1 - J - k) := by
    by_cases h : k < J
    · have h₁ : (k : ℝ) ≤ J := by exact_mod_cast h.le
      have h₂ : (J : ℝ) + k ≤ (d : ℝ) + 1 := by
        exact_mod_cast (show J + k ≤ d + 1 by omega)
      exact mul_nonneg (by linarith) (by linarith)
    · by_cases heq : k = J
      · simp [heq]
      · have hlt : J < k := by omega
        have hcap : J = d / 2 + 1 := by
          have hmin : J = min K (d / 2 + 1) := rfl
          omega
        have h₁ : (J : ℝ) ≤ k := by exact_mod_cast hlt.le
        have h₂ : (d : ℝ) + 1 ≤ (J : ℝ) + k := by
          exact_mod_cast (show d + 1 ≤ J + k by omega)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  change ((k : ℝ) - 1) * ((d : ℝ) - k) ≤ ((J : ℝ) - 1) * ((d : ℝ) - J)
  nlinarith only [hprod]

/-- The initial secant dominates every lower-energy count profile. -/
private theorem pairFirst_support {d K k : ℕ} {t : ℝ} (hK : K < d) (hk : k ≤ K) :
    pairCount k * (lowerEnergy d t (pairFirst d K) - lowerEnergy d t 0) ≤
      pairCount (pairFirst d K) * (lowerEnergy d t k - lowerEnergy d t 0) := by
  have hd : 0 < d := by omega
  let J := pairFirst d K
  have hJ : J < d := (min_le_left K _).trans_lt hK
  have hk' := hk.trans_lt hK
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hJR : (J : ℝ) < d := by exact_mod_cast hJ
  have hkR : (k : ℝ) < d := by exact_mod_cast hk'
  have hgap := sub_nonneg.mpr (pairFirst_max (d := d) hk)
  change 0 ≤ ((J : ℝ) - 1) * ((d : ℝ) - J) - ((k : ℝ) - 1) * ((d : ℝ) - k) at hgap
  change pairCount k * (lowerEnergy d t J - lowerEnergy d t 0) ≤
    pairCount J * (lowerEnergy d t k - lowerEnergy d t 0)
  rw [lowerEnergy_sub hd hJ, lowerEnergy_sub hd hk', Nat.cast_zero, sub_zero, sub_zero, sub_zero,
    ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (mul_pos (sub_pos.mpr hJR) hdR) (mul_pos (sub_pos.mpr hkR) hdR)]
  unfold pairCount
  have hh := mul_nonneg (show 0 ≤ (1 - (d : ℝ) * t)^2 * (k : ℝ) * J * d by positivity) hgap
  linarith only [hh, show
    (1 - (d : ℝ) * t)^2 * (k : ℝ) * J * d *
      (((J : ℝ) - 1) * ((d : ℝ) - J) - ((k : ℝ) - 1) * ((d : ℝ) - k)) =
    (J : ℝ) * ((J : ℝ) - 1) * ((1 - (d : ℝ) * t)^2 * k) * (((d : ℝ) - J) * d) -
    (k : ℝ) * ((k : ℝ) - 1) * ((1 - (d : ℝ) * t)^2 * J) * (((d : ℝ) - k) * d) by ring]

/-- Beyond the initial secant, consecutive knots give supporting lines. The
cross-multiplied gap has the sign of `(k-j)(k-j-1)(k+2j-d)`. -/
private theorem pairAdjacent_support {d j k : ℕ} {t : ℝ} (hj : j + 1 < d) (hk : k < d)
    (hhalf : d < 2 * j) :
    (pairCount k - pairCount j) * (lowerEnergy d t (j + 1) - lowerEnergy d t j) ≤
      (pairCount (j + 1) - pairCount j) * (lowerEnergy d t k - lowerEnergy d t j) := by
  have hjR : (j : ℝ) + 1 < d := by exact_mod_cast hj
  have hkR : (k : ℝ) < d := by exact_mod_cast hk
  have hhR : (d : ℝ) < 2 * j := by exact_mod_cast hhalf
  have h₁ : 0 < (d : ℝ) - ((j : ℝ) + 1) := by linarith
  have h₂ : 0 < (d : ℝ) - j := by linarith
  have h₃ := sub_pos.mpr hkR
  have hint : 0 ≤ ((k : ℝ) - j) * ((k : ℝ) - j - 1) := by
    by_cases h : k ≤ j
    · have h' : (k : ℝ) ≤ j := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast (show j + 1 ≤ k by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have hthird : 0 ≤ (k : ℝ) + 2 * j - d := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [lowerEnergy_sub (by omega : j < d) hj, lowerEnergy_sub (by omega : j < d) hk]
  unfold pairCount
  rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (mul_pos h₁ h₂) (mul_pos h₃ h₂)]
  have hp := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (1 - (d : ℝ) * t)) h₂.le)
    hint) hthird
  linarith only [hp, show
    (1 - (d : ℝ) * t)^2 * ((d : ℝ) - j) * (((k : ℝ) - j) * ((k : ℝ) - j - 1)) *
        ((k : ℝ) + 2 * j - d) =
      (((j : ℝ) + 1) * ((j : ℝ) + 1 - 1) - (j : ℝ) * ((j : ℝ) - 1)) *
          ((1 - (d : ℝ) * t)^2 * ((k : ℝ) - j)) *
          (((d : ℝ) - ((j : ℝ) + 1)) * ((d : ℝ) - j)) -
        ((k : ℝ) * ((k : ℝ) - 1) - (j : ℝ) * ((j : ℝ) - 1)) *
          ((1 - (d : ℝ) * t)^2 * ((j : ℝ) + 1 - j)) *
          (((d : ℝ) - k) * ((d : ℝ) - j)) by ring]

private theorem pairFinal_support {d : ℕ} {t : ℝ} {y : Fin d → ℝ}
    (ht : 0 < t) (hy : simplex y) :
    pairCount (counted t y).card ≤
      (maxCount d t : ℝ) * (1 - energy y) / (2 * t - (maxCount d t : ℝ) * t^2) := by
  apply (le_div_iff₀ (final_den_pos d ht)).mpr
  calc
    _ = ((counted t y).card : ℝ) *
        ((((counted t y).card : ℝ) - 1) * (2 * t - (maxCount d t : ℝ) * t^2)) := by
      unfold pairCount
      ring
    _ ≤ ((counted t y).card : ℝ) * (1 - energy y) :=
      mul_le_mul_of_nonneg_left (final_support ht hy) (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast counted_card_le hy)
      (sub_nonneg.mpr (energy_range hy).2)

/-- The closed event that both squared coordinates meet the common threshold. -/
def pairEvent {d : ℕ} (i j : Fin d) (t : ℝ) : Set (Fin d → ℝ) :=
  {x | t ≤ (x i)^2} ∩ {x | t ≤ (x j)^2}

private theorem measurable_pairEvent {d : ℕ} (i j : Fin d) (t : ℝ) :
    MeasurableSet (pairEvent i j t) :=
  (measurable_event i t).inter (measurable_event j t)

private def pairFun {d : ℕ} (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  pairCount (counted t (squared x)).card

private theorem pairCount_eq_card {α : Type*} (s : Finset α) :
    pairCount s.card = (s.offDiag.card : ℝ) := by
  rw [Finset.offDiag_card, Nat.cast_sub (by
    simpa [Nat.mul_one] using (Nat.le_mul_self s.card)), Nat.cast_mul, pairCount]
  ring

private theorem pairFun_eq {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    pairFun t x = ∑ p ∈ (Finset.univ : Finset (Fin d)).offDiag,
      (pairEvent p.1 p.2 t).indicator (fun _ => (1 : ℝ)) x := by
  classical
  rw [pairFun, pairCount_eq_card, show (counted t (squared x)).offDiag =
    ((Finset.univ : Finset (Fin d)).offDiag).filter (fun p => x ∈ pairEvent p.1 p.2 t) by
      ext p
      have mem (i : Fin d) : i ∈ counted t (squared x) ↔ t ≤ (x i)^2 :=
        ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and, mem,
        pairEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto, Finset.natCast_card_filter]
  rfl

private theorem integrable_pairFun {d : ℕ} {μ : Measure (Fin d → ℝ)} (h : SphereLaw μ) (t : ℝ) :
    Integrable (pairFun t) μ := by
  let := h.probability
  rw [show pairFun t = _ from funext (pairFun_eq t)]
  exact integrable_finsetSum _ (fun p _ => (integrable_const 1).indicator (measurable_pairEvent p.1 p.2 t))

/-- The expected number of ordered distinct threshold pairs equals the number
of ordered coordinate pairs times the probability of any one such pair. -/
private theorem integral_pairFun {d : ℕ} {μ : Measure (Fin d → ℝ)}
    (h : SphereLaw μ) {i j : Fin d} (hij : i ≠ j) (t : ℝ) :
    (∫ x, pairFun t x ∂μ) = pairCount d * μ.real (pairEvent i j t) := by
  let := h.probability
  have eq (a b : Fin d) (hab : a ≠ b) : μ.real (pairEvent a b t) = μ.real (pairEvent i j t) := by
    obtain ⟨σ, hi, hj⟩ :=
      (MulAction.is_two_pretransitive_iff.mp (Equiv.Perm.isMultiplyPretransitive (Fin d) 2)) hij hab
    change σ i = a at hi
    change σ j = b at hj
    have heq := integral_perm h σ
      ((measurable_const : Measurable (fun _ : Fin d → ℝ => (1 : ℝ))).indicator
        (measurable_pairEvent i j t))
    rw [show (fun x : Fin d → ℝ => (pairEvent i j t).indicator (fun _ => (1 : ℝ))
        (fun l => x (σ l))) = (pairEvent a b t).indicator (fun _ => (1 : ℝ)) by
      ext x
      simp [Set.indicator, pairEvent, hi, hj]] at heq
    exact (integral_indicator_one (measurable_pairEvent a b t) (μ := μ)).symm.trans
      (heq.trans (integral_indicator_one (measurable_pairEvent i j t)))
  rw [show pairFun t = _ from funext (pairFun_eq t)]
  rw [integral_finsetSum _ (fun p _ => (integrable_const 1).indicator (measurable_pairEvent p.1 p.2 t))]
  calc
    _ = ∑ _p ∈ (Finset.univ : Finset (Fin d)).offDiag, μ.real (pairEvent i j t) :=
      Finset.sum_congr rfl (fun p hp =>
        (integral_indicator_one (measurable_pairEvent p.1 p.2 t)).trans
          (eq p.1 p.2 (Finset.mem_offDiag.mp hp).2.2))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← pairCount_eq_card, Finset.card_univ, Fintype.card_fin]

private theorem pairLaw_support {d : ℕ} {μ : Measure (Fin d → ℝ)} (h : SphereLaw μ)
    {t c r m : ℝ} (hc : (∫ x, fourthSum x ∂μ) = c)
    (hs : ∀ y : Fin d → ℝ, simplex y → pairCount (counted t y).card ≤ r + m * (energy y - c)) :
    (∫ x, pairFun t x ∂μ) ≤ r := by
  let := h.probability
  have hi := (integrable_const r).add (((integrable_fourthSum h).sub (integrable_const c)).const_mul m)
  have hle := integral_mono_ae (integrable_pairFun h t) hi (μ := μ) (by
    filter_upwards [h.sphere] with x hx
    change pairCount (counted t (squared x)).card ≤ r + m * (fourthSum x - c)
    rw [fourthSum_eq]
    exact hs (squared x) ⟨fun _ => sq_nonneg _, hx⟩)
  rw [integral_add' (integrable_const r)
    (((integrable_fourthSum h).sub (integrable_const c)).const_mul m),
    integral_const_mul, integral_sub' (integrable_fourthSum h) (integrable_const c)] at hle
  simpa [hc] using hle

private theorem integral_pairOrbit {d : ℕ} {y : Fin d → ℝ} (hy : simplex y) (t : ℝ) :
    (∫ x, pairFun t x ∂orbit (rootProfile y)) = pairCount (counted t y).card := by
  obtain ⟨h, hc⟩ := orbit_root_count hy t
  let := h.probability
  calc
    _ = ∫ _x, pairCount (counted t y).card ∂orbit (rootProfile y) := by
      apply integral_congr_ae
      filter_upwards [hc] with x hx
      simp only [pairFun, hx]
    _ = _ := by simp

private theorem integral_pairMix {d : ℕ} {a b : Fin d → ℝ} {w : ℝ} (ha : simplex a) (hb : simplex b)
    (hw : w ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    (∫ x, pairFun t x ∂orbitMix (rootProfile a) (rootProfile b) w) =
      (1-w) * pairCount (counted t a).card + w * pairCount (counted t b).card := by
  have hiA := integrable_pairFun (orbit_root_count ha t).1 t
  have hiB := integrable_pairFun (orbit_root_count hb t).1 t
  rw [orbitMix, integral_add_measure (hiA.smul_measure ENNReal.ofReal_ne_top)
    (hiB.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hw.2), ENNReal.toReal_ofReal hw.1,
    smul_eq_mul, smul_eq_mul, integral_pairOrbit ha, integral_pairOrbit hb]

private def pairSlope (d : ℕ) (t : ℝ) (a b : ℕ) : ℝ :=
  (pairCount b - pairCount a) / (lowerEnergy d t b - lowerEnergy d t a)

/-- The graph of the optimum expected number of ordered distinct threshold pairs. -/
def PairBoundary (d : ℕ) (t c r : ℝ) : Prop :=
  let K := maxCount d t
  let J := pairFirst d K
  let U := upperEnergy t K
  (K ≤ 1 ∧ r = 0) ∨
  (1 / (d : ℝ) < t ∧ c ∈ Icc (lowerEnergy d t 0) (lowerEnergy d t J) ∧
    r = pairSlope d t 0 J * (c - lowerEnergy d t 0)) ∨
  (∃ j : ℕ, J ≤ j ∧ j < K ∧ 1 / (d : ℝ) < t ∧
    c ∈ Icc (lowerEnergy d t j) (lowerEnergy d t (j+1)) ∧
    r = pairCount j + pairSlope d t j (j+1) * (c - lowerEnergy d t j)) ∨
  (c ∈ Icc (plateauStart d t) U ∧ r = pairCount K) ∨
  (c ∈ Icc U 1 ∧ r = ((K : ℝ) / (2*t - (K : ℝ)*t^2)) * (1-c))

private theorem pairBoundary_exists {d : ℕ} {t c : ℝ}
    (hc : c ∈ Icc (1 / (d : ℝ)) 1) : ∃ r, PairBoundary d t c r := by
  let K := maxCount d t
  let J := pairFirst d K
  let U := upperEnergy t K
  by_cases hK : K ≤ 1
  · exact ⟨0, Or.inl ⟨hK, rfl⟩⟩
  by_cases hf : U ≤ c
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hf, hc.2⟩, rfl⟩)))⟩
  by_cases hp : plateauStart d t ≤ c
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hp, le_of_not_ge hf⟩, rfl⟩)))⟩
  have ht : 1 / (d : ℝ) < t := by
    by_contra h
    apply hp
    rw [plateauStart, ite_eq_right h]
    exact hc.1
  by_cases hJ : c ≤ lowerEnergy d t J
  · exact ⟨_, Or.inr (Or.inl ⟨ht, ⟨by simpa only [lowerEnergy_zero] using hc.1, hJ⟩, rfl⟩)⟩
  have hp' : c ≤ lowerEnergy d t K := by
    rw [plateauStart, ite_eq_left ht] at hp
    exact le_of_not_ge hp
  have interval (k : ℕ) : J ≤ k → c ≤ lowerEnergy d t k →
      ∃ j, J ≤ j ∧ j < k ∧ c ∈ Icc (lowerEnergy d t j) (lowerEnergy d t (j+1)) := by
    induction k with
    | zero =>
      intro h hc'
      have heq : J = 0 := by omega
      exact (hJ (heq ▸ hc')).elim
    | succ k ih =>
      intro h hk
      have hjk : J ≤ k := by
        by_contra h'
        have heq : J = k+1 := by omega
        exact hJ (heq ▸ hk)
      by_cases hj : lowerEnergy d t k ≤ c
      · exact ⟨k, hjk, Nat.lt_succ_self k, hj, hk⟩
      · obtain ⟨j, hj₁, hj₂, hr⟩ := ih hjk (le_of_not_ge hj)
        exact ⟨j, hj₁, hj₂.trans (Nat.lt_succ_self k), hr⟩
  obtain ⟨j, hj, hjK, hjc⟩ := interval K (min_le_left _ _) hp'
  exact ⟨_, Or.inr (Or.inr (Or.inl ⟨j, hj, hjK, ht, hjc, rfl⟩))⟩

private theorem pairBoundary_profiles {d : ℕ} {t c r : ℝ} (hd : 0 < d) (ht : 0 < t)
    (ht₁ : t ≤ 1) (hc : c ∈ Icc (1 / (d : ℝ)) 1) (hr : PairBoundary d t c r) :
    ∃ (a b : Fin d → ℝ) (w : ℝ), simplex a ∧ simplex b ∧ w ∈ Icc (0 : ℝ) 1 ∧
      (1-w) * energy a + w * energy b = c ∧
      (1-w) * pairCount (counted t a).card + w * pairCount (counted t b).card = r ∧
      ∃ m : ℝ, ∀ y : Fin d → ℝ, simplex y → pairCount (counted t y).card ≤ r + m * (energy y-c) := by
  let K := maxCount d t
  let J := pairFirst d K
  have hK₁ : 1 ≤ K := le_maxCount hd (by simpa using ht₁)
  have hKd : K ≤ d := maxCount_le d t
  have hKt : (K : ℝ) * t ≤ 1 := maxCount_mul d t
  have axis := upper_profile (d := d) (k := 1) le_rfl hd (by simpa using ht₁) ht
  have fromEndpoints {a b : Fin d → ℝ} {m : ℝ} (ha : simplex a) (hb : simplex b)
      (hinterval : c ∈ Icc (energy a) (energy b))
      (hea : pairCount (counted t a).card = r + m * (energy a - c))
      (heb : pairCount (counted t b).card = r + m * (energy b - c))
      (hm : ∀ y : Fin d → ℝ, simplex y → pairCount (counted t y).card ≤ r + m * (energy y-c)) :
      ∃ (a b : Fin d → ℝ) (w : ℝ), simplex a ∧ simplex b ∧ w ∈ Icc (0 : ℝ) 1 ∧
        (1-w) * energy a + w * energy b = c ∧
        (1-w) * pairCount (counted t a).card + w * pairCount (counted t b).card = r ∧
        ∃ m : ℝ, ∀ y : Fin d → ℝ, simplex y → pairCount (counted t y).card ≤ r + m * (energy y-c) := by
    obtain ⟨w, hw, he⟩ := mix_parameters hinterval
    exact ⟨a, b, w, ha, hb, hw, he, by rw [hea, heb]; linear_combination m * he, m, hm⟩
  have fromLower {a b : ℕ} (ha : a ≤ b) (hb : b ≤ K) (hdt : 1 / (d : ℝ) < t)
      (hgap : 0 < lowerEnergy d t b - lowerEnergy d t a)
      (hi : c ∈ Icc (lowerEnergy d t a) (lowerEnergy d t b))
      (heq : r = pairCount a + pairSlope d t a b * (c - lowerEnergy d t a))
      (hs : ∀ k ≤ K, (pairCount k - pairCount a) * (lowerEnergy d t b - lowerEnergy d t a) ≤
        (pairCount b - pairCount a) * (lowerEnergy d t k - lowerEnergy d t a)) :
      ∃ (a b : Fin d → ℝ) (w : ℝ), simplex a ∧ simplex b ∧ w ∈ Icc (0 : ℝ) 1 ∧
        (1-w) * energy a + w * energy b = c ∧
        (1-w) * pairCount (counted t a).card + w * pairCount (counted t b).card = r ∧
        ∃ m : ℝ, ∀ y : Fin d → ℝ, simplex y → pairCount (counted t y).card ≤ r + m * (energy y-c) := by
    have hKlt := (maxCount_lt_iff hd).2 hdt
    have hjt {k : ℕ} (hk : k ≤ K) : (k : ℝ) * t ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ht.le).trans hKt
    obtain ⟨y, hy, hye, hyc⟩ := lower_profile ((ha.trans hb).trans_lt hKlt) (hjt (ha.trans hb)) hdt
    obtain ⟨z, hz, hze, hzc⟩ := lower_profile (hb.trans_lt hKlt) (hjt hb) hdt
    have hm : 0 ≤ pairSlope d t a b := div_nonneg (sub_nonneg.mpr (pairCount_mono ha)) hgap.le
    have hline (e : ℝ) :
        r + pairSlope d t a b * (e-c) = pairCount a + pairSlope d t a b * (e-lowerEnergy d t a) := by
      rw [heq]
      ring
    refine fromEndpoints (m := pairSlope d t a b) hy hz (by simpa only [hye, hze]) ?_ ?_ ?_
    · rw [hyc, hye, hline, sub_self, mul_zero, add_zero]
    · rw [hzc, hze, hline, pairSlope, div_mul_cancel₀ _ hgap.ne']
      ring
    · intro p hp
      rw [hline]
      have hs' := (le_div_iff₀ hgap).mpr (hs (counted t p).card (counted_card_le hp))
      have ht' := mul_le_mul_of_nonneg_left
        (sub_le_sub_right (lowerEnergy_le hdt hKlt hp) (lowerEnergy d t a)) hm
      unfold pairSlope
      rw [pairSlope, div_mul_eq_mul_div] at ht'
      linarith only [hs', ht']
  rcases hr with ⟨hK₀, heq⟩ | ⟨hdt, hi, heq⟩ | ⟨j, hj, hjK, hdt, hi, heq⟩ |
    ⟨hi, heq⟩ | ⟨hi, heq⟩
  · obtain ⟨a, ha, hae, _⟩ := uniform_profile hd (t := 0) (by positivity)
    obtain ⟨b, hb, hbe, _⟩ := axis
    have hbe' : energy b = 1 := by simpa [upperEnergy] using hbe
    have hz (y : Fin d → ℝ) (hy : simplex y) : pairCount (counted t y).card = 0 := by
      have h := (counted_card_le hy).trans hK₀
      have hcases : (counted t y).card = 0 ∨ (counted t y).card = 1 := by omega
      rcases hcases with hzero | hone
      · simp [hzero, pairCount]
      · simp [hone, pairCount]
    exact fromEndpoints (m := 0) ha hb (by simpa only [hae, hbe'] using hc)
      (by simp [heq, hz a ha]) (by simp [heq, hz b hb]) (fun y hy => by simp [heq, hz y hy])
  · have hKlt := (maxCount_lt_iff hd).2 hdt
    have hJK : J ≤ K := min_le_left _ _
    have hJ : 0 < J := lt_min (by omega) (by omega)
    have hJd := hJK.trans_lt hKlt
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hJR : (J : ℝ) < d := by exact_mod_cast hJd
    have hmul := (div_lt_iff₀ hdR).mp hdt
    have hgap : 0 < lowerEnergy d t J - lowerEnergy d t 0 := by
      rw [lowerEnergy_sub hd hJd, Nat.cast_zero, sub_zero, sub_zero]
      exact div_pos (mul_pos (sq_pos_of_ne_zero (by linarith [mul_comm t (d : ℝ)]))
        (by exact_mod_cast hJ)) (mul_pos (sub_pos.mpr hJR) hdR)
    apply fromLower (Nat.zero_le J) hJK hdt hgap hi (by simpa [pairCount] using heq)
    intro k hk
    simpa only [show pairCount 0 = 0 by simp [pairCount], sub_zero] using
      (pairFirst_support (t := t) hKlt hk)
  · have hjd := (Nat.succ_le_of_lt hjK).trans_lt ((maxCount_lt_iff hd).2 hdt)
    have hhalf : d < 2 * j := by
      change min K (d / 2 + 1) ≤ j at hj
      omega
    exact fromLower (Nat.le_succ j) hjK hdt (lowerEnergy_step_pos hjd hdt) hi heq
      (fun _ hk => pairAdjacent_support hjd (hk.trans_lt ((maxCount_lt_iff hd).2 hdt)) hhalf)
  · obtain ⟨a, ha, hae, hac⟩ := plate_profile hd (maxCount_lt_iff hd) (t := t)
    obtain ⟨b, hb, hbe, hbc⟩ := upper_profile hK₁ hKd hKt ht
    exact fromEndpoints (m := 0) ha hb (by simpa only [hae, hbe] using hi)
      (by simp [hac, heq]) (by simp [hbc, heq, K])
      (fun _ hy => by simpa [heq] using pairCount_mono (counted_card_le hy))
  · obtain ⟨a, ha, hae, hac⟩ := upper_profile hK₁ hKd hKt ht
    obtain ⟨b, hb, hbe, hbc⟩ := axis
    have hbe' : energy b = 1 := by simpa [upperEnergy] using hbe
    let Δ := 2*t - (K : ℝ)*t^2
    have hΔ : 0 < Δ := final_den_pos d ht
    have hline (e : ℝ) : r + (-((K : ℝ) / Δ)) * (e-c) = (K : ℝ) / Δ * (1-e) := by
      rw [heq]
      change (K : ℝ) / Δ * (1-c) + (-((K : ℝ) / Δ)) * (e-c) = _
      ring
    refine fromEndpoints (m := -((K : ℝ) / Δ)) ha hb (by simpa only [hae, hbe'] using hi) ?_ ?_ ?_
    · rw [hac, hae, hline, final_endpoint, pairCount]
      change (K : ℝ) * ((K : ℝ)-1) = (K : ℝ) / Δ * (((K : ℝ)-1) * Δ)
      field_simp [hΔ.ne']
    · rw [hbc, hbe', hline]
      simp [pairCount]
    · intro y hy
      rw [hline, div_mul_eq_mul_div]
      exact pairFinal_support ht hy

/-- At each feasible scaled fourth moment, the closed two-coordinate tail has an
attained maximum. Each affine segment is realized by mixing two signed-permutation
orbit laws on the unit sphere. -/
theorem sharp_closed_pair_tail {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) {c : ℝ} (hc : c ∈ Icc (1/(d : ℝ)) 1) :
    (∃ r, PairBoundary d t c r) ∧
    ∀ r, PairBoundary d t c r →
      (∀ μ : Measure (Fin d → ℝ), SphereLaw μ →
        (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c → μ.real (pairEvent i j t) ≤ r / pairCount d) ∧
      (∃ (a b : Fin d → ℝ) (w : ℝ), (∑ l, (a l)^2) = 1 ∧ (∑ l, (b l)^2) = 1 ∧
        w ∈ Icc (0 : ℝ) 1 ∧
        let μ := orbitMix a b w
        SphereLaw μ ∧ SignInvariant μ ∧
          (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c ∧ μ.real (pairEvent i j t) = r / pairCount d) := by
  have hd : 1 < d := by
    by_contra hn
    apply hij
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (by omega)
  have hdR : (1 : ℝ) < d := by exact_mod_cast hd
  have hpos : 0 < pairCount d := mul_pos (by linarith) (sub_pos.mpr hdR)
  refine ⟨pairBoundary_exists hc, ?_⟩
  intro r hr
  obtain ⟨a, b, w, ha, hb, hw, he, hp, m, hs⟩ :=
    pairBoundary_profiles i.pos ht ht₁ hc hr
  constructor
  · intro μ hm hc'
    have hu := pairLaw_support hm ((integral_fourthSum hm i).trans hc') hs
    rw [integral_pairFun hm hij, mul_comm] at hu
    exact (le_div_iff₀ hpos).mpr hu
  · obtain ⟨hm, hsign, hem⟩ := orbitMix_root_moment ha hb hw
    refine ⟨rootProfile a, rootProfile b, w, ?_, ?_, hw, hm, hsign, ?_, ?_⟩
    · simp [rootProfile, Real.sq_sqrt (ha.1 _), ha.2]
    · simp [rootProfile, Real.sq_sqrt (hb.1 _), hb.2]
    · exact (integral_fourthSum hm i).symm.trans (hem.trans he)
    · apply (eq_div_iff hpos.ne').mpr
      rw [mul_comm, ← integral_pairFun hm hij, integral_pairMix ha hb hw, hp]

end

end D5.S3.Topology.Measures.SphericalFourthPairTail
