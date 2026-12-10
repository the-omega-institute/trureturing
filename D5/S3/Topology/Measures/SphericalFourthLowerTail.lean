/- GID: D5/S3/Topology/Measures/SphericalFourthLowerTail
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/SphericalFourthLowerTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lower supports for the coordinate threshold count on the simplex. -/

import D5.S3.Topology.Measures.SphericalFourthTail

/-! Lower threshold-count bounds at prescribed simplex energy. -/

open Set
open scoped BigOperators

namespace D5.S3.Topology.Measures.SphericalFourthLowerTail

open SphericalFourthTail

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private theorem sum_deviations {d : ℕ} {t : ℝ} {y : Fin d → ℝ} (hy : simplex y) :
    ∑ i, (y i - t) = 1 - (d : ℝ) * t := by
  simp [Finset.sum_sub_distrib, hy.2]

private theorem sum_sq_deviations {d : ℕ} {t : ℝ} {y : Fin d → ℝ} (hy : simplex y) :
    ∑ i, (y i - t)^2 = energy y + (d : ℝ)*t^2 - 2*t := by
  simp_rw [show ∀ a : ℝ, (a - t)^2 = (t - a)^2 from fun a => by ring, sub_sq,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [energy, hy.2]
  ring

/-- Cauchy–Schwarz on the complement of a set of uncounted coordinates gives the
shifted lower energy. A strict deviation on that set gives strict inequality. -/
theorem low_energy {d : ℕ} {t : ℝ} {y : Fin d → ℝ} (hy : simplex y)
    (ht : (d : ℝ) * t < 1) (s : Finset (Fin d)) (hs : ∀ i ∈ s, y i ≤ t) :
    let e := energy y
    s.card < d ∧ lowerEnergy d t s.card ≤ e ∧
      ((∃ i ∈ s, y i < t) → lowerEnergy d t s.card < e) := by
  dsimp only
  classical
  let z : Fin d → ℝ := fun i => y i - t
  let p := Finset.univ \ s
  have hsum : ∑ i ∈ p, z i + ∑ i ∈ s, z i = 1 - (d : ℝ) * t :=
    (Finset.sum_sdiff (Finset.subset_univ s)).trans (sum_deviations (t := t) hy)
  have hs₀ : ∑ i ∈ s, z i ≤ 0 := Finset.sum_nonpos (fun i hi => sub_nonpos.mpr (hs i hi))
  have hp₀ : 0 < 1 - (d : ℝ) * t := sub_pos.mpr ht
  have hp : 1 - (d : ℝ) * t ≤ ∑ i ∈ p, z i := by linarith
  have hcard : p.card = d - s.card := by
    simp [p, Finset.card_sdiff_of_subset (Finset.subset_univ s)]
  have hd : s.card < d := by
    by_contra! h
    have hempty : p = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hempty] at hp
    linarith
  have hd' : (s.card : ℝ) < d := by exact_mod_cast hd
  have hden : 0 < (d : ℝ) - s.card := sub_pos.mpr hd'
  have hcs := sq_sum_le_card_mul_sum_sq (s := p) (f := z)
  rw [hcard, Nat.cast_sub hd.le] at hcs
  have hsq := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ p)
    (f := fun i => (z i)^2) (fun i _ _ => sq_nonneg _)
  have hbound := hcs.trans (mul_le_mul_of_nonneg_left hsq hden.le)
  have heq : lowerEnergy d t s.card = 2*t - (d : ℝ)*t^2 +
      (1 - (d : ℝ)*t)^2 / ((d : ℝ) - s.card) := by
    unfold lowerEnergy
    field_simp [hden.ne']
    ring
  have hz : ∑ i, (z i)^2 = energy y + (d : ℝ)*t^2 - 2*t := sum_sq_deviations hy
  refine ⟨hd, ?_, ?_⟩
  · have h := (pow_le_pow_left₀ hp₀.le hp 2).trans hbound
    have hdiv : (1 - (d : ℝ) * t)^2 / ((d : ℝ) - s.card) ≤ ∑ i, (z i)^2 :=
      (div_le_iff₀ hden).mpr (by simpa only [mul_comm] using h)
    rw [heq]
    linarith only [hdiv, hz]
  · rintro ⟨i, hi, hlt⟩
    have hneg : ∑ i ∈ s, z i < 0 :=
      Finset.sum_neg' (fun k hk => sub_nonpos.mpr (hs k hk)) ⟨i, hi, sub_neg.mpr hlt⟩
    have hp' : 1 - (d : ℝ) * t < ∑ i ∈ p, z i := by linarith
    have h := (pow_lt_pow_left₀ hp' hp₀.le (by decide : 2 ≠ 0)).trans_le hbound
    have hdiv : (1 - (d : ℝ) * t)^2 / ((d : ℝ) - s.card) < ∑ i, (z i)^2 :=
      (div_lt_iff₀ hden).mpr (by simpa only [mul_comm] using h)
    rw [heq]
    linarith only [hdiv, hz]

/-- The adjacent energy knots give supporting lines for the complementary count.
When an uncounted coordinate is strictly below the threshold, the line is strict. -/
theorem low_adjacent_support {d j : ℕ} {t : ℝ} {y : Fin d → ℝ} (hy : simplex y)
    (ht : (d : ℝ) * t < 1) (hj : j + 1 < d) (s : Finset (Fin d))
    (hs : ∀ i ∈ s, y i ≤ t) :
    let Δ := lowerEnergy d t (j+1) - lowerEnergy d t j
    let line := (d : ℝ) - j - (energy y - lowerEnergy d t j) / Δ
    0 < Δ ∧ line ≤ (d : ℝ) - s.card ∧
      ((∃ i ∈ s, y i < t) → line < (d : ℝ) - s.card) := by
  obtain ⟨hk, he, hstrict⟩ := low_energy hy ht s hs
  have hj₀ : j < d := by omega
  have h₁ : (j : ℝ) < d := by exact_mod_cast hj₀
  have h₂ : ((j+1 : ℕ) : ℝ) < d := by exact_mod_cast hj
  let Δ := lowerEnergy d t (j+1) - lowerEnergy d t j
  have hΔ : 0 < Δ := by
    dsimp [Δ]
    rw [lowerEnergy_sub hj₀ hj, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    exact div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr ht)) zero_lt_one)
      (mul_pos (sub_pos.mpr (by simpa using h₂)) (sub_pos.mpr h₁))
  have hsupp := initial_support (t := t) hj hk
  refine ⟨hΔ, ?_, ?_⟩
  · have h := (le_div_iff₀ hΔ).mpr (hsupp.trans (sub_le_sub_right he _))
    linarith only [h]
  · intro hlt
    have h := (lt_div_iff₀ hΔ).mpr (hsupp.trans_lt (sub_lt_sub_right (hstrict hlt) _))
    linarith only [h]

private theorem capped_sum {α : Type*} (s : Finset α) {f : α → ℝ} {t : ℝ}
    (ht : 0 < t) (hf : ∀ i ∈ s, f i ∈ Icc 0 t) :
    ∃ (q : ℕ) (r : ℝ), r ∈ Ico 0 t ∧ ∑ i ∈ s, f i = q*t + r ∧
      (∑ i ∈ s, (f i)^2) ≤ q*t^2 + r^2 ∧
      ((∀ i ∈ s, f i < t) → t ≤ (∑ i ∈ s, f i) →
        (∑ i ∈ s, (f i)^2) < q*t^2 + r^2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, ⟨le_rfl, ht⟩, by simp, by simp, ?_⟩
    simp [not_le.mpr ht]
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, f i ∈ Icc 0 t :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨q, r, hr, hmass, hsq, hstrict⟩ := ih hfs
    have hfa := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    by_cases hcarry : r + f a < t
    · have hinc : 0 ≤ 2*r*f a := by positivity [hr.1, hfa.1]
      refine ⟨q, r + f a, ⟨add_nonneg hr.1 hfa.1, hcarry⟩, by linarith only [hmass], ?_, ?_⟩
      · linarith only [hsq, hinc, show (r + f a)^2 = r^2 + (f a)^2 + 2*r*f a by ring]
      · intro hf' htotal
        have hq : q ≠ 0 := by
          intro hq
          simp [hq] at hmass
          linarith only [hcarry, htotal, hmass]
        have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
        have hbefore : t ≤ ∑ i ∈ s, f i := by
          linarith only [hmass, hr.1, mul_le_mul_of_nonneg_right hq₁ ht.le]
        have hs' := hstrict (fun i hi => hf' i (Finset.mem_insert_of_mem hi)) hbefore
        linarith only [hs', hinc, show (r + f a)^2 = r^2 + (f a)^2 + 2*r*f a by ring]
    · have hr' : r + f a - t ∈ Ico 0 t :=
        ⟨sub_nonneg.mpr (le_of_not_gt hcarry), by linarith [hr.2, hfa.2]⟩
      refine ⟨q+1, r + f a - t, hr', ?_, ?_, ?_⟩
      · push_cast
        linarith only [hmass]
      · push_cast
        have hinc := mul_nonneg (sub_pos.mpr hr.2).le (sub_nonneg.mpr hfa.2)
        linarith only [hsq, hinc, show ((q : ℝ) + 1)*t^2 + (r + f a - t)^2 =
          q*t^2 + r^2 + (f a)^2 + 2*((t-r)*(t-f a)) by ring]
      · intro hf' _
        push_cast
        have hinc := mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr (hf' a (Finset.mem_insert_self a s)))
        linarith only [hsq, hinc, show ((q : ℝ) + 1)*t^2 + (r + f a - t)^2 =
          q*t^2 + r^2 + (f a)^2 + 2*((t-r)*(t-f a)) by ring]

/-- If all coordinates are capped by the threshold, the energy is at most the
energy of the packed capped profile. A strict cap on every coordinate makes
the energy bound strict when the total mass reaches the cap. -/
theorem capped_energy {d : ℕ} {t : ℝ} {y : Fin d → ℝ} (hy : simplex y)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hcap : ∀ i, y i ≤ t) :
    let e := energy y
    e ≤ upperEnergy t (maxCount d t + 1) ∧
      ((∀ i, y i < t) → e < upperEnergy t (maxCount d t + 1)) := by
  dsimp only
  obtain ⟨q, r, hr, hmass, hsq, hstrict⟩ :=
    capped_sum Finset.univ ht (fun i _ => ⟨hy.1 i, hcap i⟩)
  have hmass' : 1 = (q : ℝ)*t + r := hy.2.symm.trans hmass
  have hqle : q ≤ d := by
    have hdt : 1 ≤ (d : ℝ)*t := calc
      1 = ∑ i, y i := hy.2.symm
      _ ≤ ∑ _i : Fin d, t := Finset.sum_le_sum (fun i _ => hcap i)
      _ = (d : ℝ)*t := by simp
    have h := le_of_mul_le_mul_right (show (q : ℝ)*t ≤ (d : ℝ)*t by linarith [hr.1]) ht
    exact_mod_cast h
  have hqK : q = maxCount d t := by
    apply le_antisymm (le_maxCount hqle (by linarith [hr.1]))
    by_contra! h
    have hq₁ : ((q : ℝ) + 1) ≤ maxCount d t := by exact_mod_cast Nat.succ_le_of_lt h
    have h := (mul_le_mul_of_nonneg_right hq₁ ht.le).trans (maxCount_mul d t)
    linarith [hr.2]
  have heq : upperEnergy t (maxCount d t + 1) = (q : ℝ)*t^2 + r^2 := by
    rw [← hqK, upperEnergy, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      show 1 - (q : ℝ)*t = r by linarith only [hmass']]
    ring
  rw [heq]
  exact ⟨hsq, fun h => hstrict (fun i _ => h i) (hy.2 ▸ ht₁)⟩

end

end D5.S3.Topology.Measures.SphericalFourthLowerTail
