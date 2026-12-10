/- GID: D5/S3/Topology/Measures/SphericalFourthLowerTail
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/SphericalFourthLowerTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lower supports for the coordinate threshold count on the simplex. -/

import D5.S3.Topology.Measures.SphericalFourthStrictTail
import Batteries.Tactic.OpenPrivate

/-! Lower threshold-count bounds at prescribed simplex energy. -/

open Filter MeasureTheory Set
open scoped Topology
open scoped BigOperators ENNReal

namespace D5.S3.Topology.Measures.SphericalFourthLowerTail

open SphericalFourthTail SphericalFourthStrictTail

open private firstIndices card_prefix two_values two_values_sq integral_countFun mix_stats from
  D5.S3.Topology.Measures.SphericalFourthTail
open private strictCount counted_eventually_eq strict_count_integral lowerEnergy_centered from
  D5.S3.Topology.Measures.SphericalFourthStrictTail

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

private theorem two_level_profile {d j : ℕ} {s : ℝ} (hj : j < d) (hs : 0 ≤ s)
    (hjs : (j : ℝ) * s ≤ 1) :
    let b := (1 - (j : ℝ) * s) / ((d : ℝ) - j)
    let y : Fin d → ℝ := fun i => if i ∈ firstIndices d j then s else b
    simplex y ∧ energy y = lowerEnergy d s j := by
  have hj' : (j : ℝ) < d := by exact_mod_cast hj
  have hden := sub_pos.mpr hj'
  dsimp only
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · dsimp only
    split
    · exact hs
    · exact div_nonneg (sub_nonneg.mpr hjs) hden.le
  · rw [two_values, card_prefix hj.le, mul_div_cancel₀ _ hden.ne']
    ring
  · rw [two_values_sq, card_prefix hj.le, lowerEnergy]
    field_simp

/-- Each low knot is realized by putting its uncounted coordinates exactly at the threshold. -/
theorem low_strict_profile {d j : ℕ} {t : ℝ} (hj : j < d) (ht : 0 ≤ t)
    (hdt : (d : ℝ) * t < 1) :
    ∃ y : Fin d → ℝ, simplex y ∧ energy y = lowerEnergy d t j ∧
      (strictCount t y).card = d - j := by
  have hj' : (j : ℝ) < d := by exact_mod_cast hj
  let b := (1 - (j : ℝ) * t) / ((d : ℝ) - j)
  have hb : t < b := (lt_div_iff₀ (sub_pos.mpr hj')).mpr (by linarith)
  let s := firstIndices d j
  let y : Fin d → ℝ := fun i => if i ∈ s then t else b
  obtain ⟨hy, he⟩ := two_level_profile hj ht
    ((mul_le_mul_of_nonneg_right hj'.le ht).trans hdt.le)
  refine ⟨y, hy, he, ?_⟩
  have hcount : strictCount t y = Finset.univ \ s := by
    ext i
    by_cases hi : i ∈ s <;> simp [strictCount, y, hi, hb]
  rw [hcount, Finset.card_sdiff_of_subset (Finset.subset_univ s)]
  simp [s, card_prefix hj.le]

/-- Lowering the uncounted coordinates gives the prescribed closed count even at
the mean threshold when the remaining coordinates lie above it. -/
theorem low_closed_profile {d j : ℕ} {s t : ℝ} (hj : j < d) (hs : 0 ≤ s)
    (hst : s < t) (hdt : (d : ℝ) * t ≤ 1)
    (h : (d : ℝ) * t < 1 ∨ 0 < j) :
    ∃ y : Fin d → ℝ, simplex y ∧ energy y = lowerEnergy d s j ∧
      (counted t y).card = d - j := by
  have hj' : (j : ℝ) < d := by exact_mod_cast hj
  have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hjs : (j : ℝ) * s ≤ 1 :=
    (mul_le_mul_of_nonneg_left hst.le hj₀).trans
      ((mul_le_mul_of_nonneg_right hj'.le (hs.trans hst.le)).trans hdt)
  let b := (1 - (j : ℝ) * s) / ((d : ℝ) - j)
  have hb : t < b := by
    apply (lt_div_iff₀ (sub_pos.mpr hj')).mpr
    rcases h with hlt | hj₀'
    · linarith [mul_le_mul_of_nonneg_left hst.le hj₀]
    · have hj₀' : 0 < (j : ℝ) := by exact_mod_cast hj₀'
      linarith [mul_lt_mul_of_pos_left hst hj₀']
  let p := firstIndices d j
  let y : Fin d → ℝ := fun i => if i ∈ p then s else b
  obtain ⟨hy, he⟩ := two_level_profile hj hs hjs
  refine ⟨y, hy, he, ?_⟩
  have hcount : counted t y = Finset.univ \ p := by
    ext i
    by_cases hi : i ∈ p <;> simp [counted, y, hi, not_le.mpr hst, hb.le]
  rw [hcount, Finset.card_sdiff_of_subset (Finset.subset_univ p)]
  simp [p, card_prefix hj.le]

/-- A cap above the uniform coordinate permits packing all full copies of the cap
and the residual into distinct coordinates. -/
theorem packed_cap_profile {d : ℕ} {t : ℝ} (ht : 0 < t) (hdt : 1 < (d : ℝ) * t) :
    ∃ y : Fin d → ℝ, simplex y ∧ energy y = upperEnergy t (maxCount d t + 1) ∧
      ∀ i, y i ≤ t := by
  classical
  let k := maxCount d t
  have hk : k < d := by
    refine lt_of_le_of_ne (maxCount_le d t) ?_
    intro heq
    exact (not_le_of_gt hdt) (heq ▸ maxCount_mul d t)
  let i₀ : Fin d := ⟨k, hk⟩
  let p := firstIndices d k
  have hp : p.card = k := card_prefix hk.le
  have hi₀ : i₀ ∉ p := by simp [i₀, p, firstIndices]
  let r := 1 - (k : ℝ) * t
  have hr : 0 ≤ r := sub_nonneg.mpr (maxCount_mul d t)
  have hrt : r < t := by
    by_contra! h
    have hm : ((k + 1 : ℕ) : ℝ) * t ≤ 1 := by push_cast; linarith [show r = 1-k*t from rfl]
    have hk' := le_maxCount (Nat.succ_le_of_lt hk) hm
    exact (Nat.not_succ_le_self k) hk'
  let y : Fin d → ℝ := fun i => if i ∈ p then t else if i = i₀ then r else 0
  have hsum (f : ℝ → ℝ) (hf : f 0 = 0) :
      (∑ i, f (y i)) = (k : ℝ) * f t + f r := by
    have hsplit (i : Fin d) :
        f (y i) = (if i ∈ p then f t else 0) + (if i = i₀ then f r else 0) := by
      by_cases h : i = i₀
      · subst i
        simp [y, hi₀]
      · by_cases hi : i ∈ p <;> simp [y, hi, h, hf]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, two_values, hp]
    simp
  refine ⟨y, ⟨fun i => ?_, ?_⟩, ?_, fun i => ?_⟩
  · dsimp [y]
    split <;> first | exact ht.le | split <;> first | exact hr | exact le_rfl
  · simpa [r] using hsum id rfl
  · rw [energy, hsum (fun x => x^2) (by simp), upperEnergy, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right]
    exact add_comm _ _
  · dsimp [y]
    split
    · exact le_rfl
    · split
      · exact hrt.le
      · exact ht.le

private theorem simplex_le_one {d : ℕ} {y : Fin d → ℝ} (hy : simplex y) (i : Fin d) :
    y i ≤ 1 :=
  hy.2 ▸ Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)

/-- The uniform profile has every coordinate equal to the smallest feasible energy. -/
theorem uniform_simplex {d : ℕ} (hd : 0 < d) :
    let y : Fin d → ℝ := fun _ => 1 / (d : ℝ)
    simplex y ∧ energy y = 1 / (d : ℝ) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  exact ⟨⟨fun _ => by positivity, by simp [hd']⟩, by simp [energy]; field_simp⟩

/-- An axis realizes energy one and is the only kind of profile at energy one. -/
theorem energy_eq_one_iff {d : ℕ} {y : Fin d → ℝ} (hy : simplex y) :
    energy y = 1 ↔ ∃ i : Fin d, y = fun j => if j = i then 1 else 0 := by
  constructor
  · intro he
    have hs : ∑ i, y i * (1 - y i) = 0 := by
      simp_rw [mul_sub, mul_one, ← pow_two]
      rw [Finset.sum_sub_distrib, hy.2, ← energy, he, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hy.1 i) (sub_nonneg.mpr (simplex_le_one hy i)))).mp hs
    have h01 (i : Fin d) : y i = 0 ∨ y i = 1 := by
      exact (mul_eq_zero.mp (hzero i (Finset.mem_univ i))).imp id (fun h => by linarith)
    obtain ⟨i, hi⟩ : ∃ i, y i = 1 := by
      by_contra! hn
      have haz (i : Fin d) : y i = 0 := (h01 i).resolve_right (hn i)
      simpa [haz] using hy.2
    refine ⟨i, funext fun j => ?_⟩
    by_cases hji : j = i
    · simp [hji, hi]
    · have hsum := Finset.sum_le_sum_of_subset_of_nonneg
        (s := {i, j}) (Finset.subset_univ _) (f := y) (fun k _ _ => hy.1 k)
      simp [ne_comm.mp hji, hi, hy.2] at hsum
      simp [hji, le_antisymm hsum (hy.1 j)]
  · rintro ⟨i, rfl⟩
    classical
    simp [energy, apply_ite (fun r : ℝ => r^2)]

/-- The energy is minimal exactly when the profile is uniform. -/
theorem energy_eq_uniform_iff {d : ℕ} (hd : 0 < d) {y : Fin d → ℝ} (hy : simplex y) :
    energy y = 1 / (d : ℝ) ↔ ∀ i, y i = 1 / (d : ℝ) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · intro he i
    have hs : ∑ j, (y j - 1 / (d : ℝ))^2 = 0 := by
      rw [sum_sq_deviations hy, he]
      field_simp
      ring
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg
      (y j - 1 / (d : ℝ)))).mp hs i (Finset.mem_univ i)
    exact sub_eq_zero.mp (by nlinarith only [hi] : y i - 1 / (d : ℝ) = 0)
  · intro h
    rw [show y = fun _ => 1 / (d : ℝ) from funext h]
    exact (uniform_simplex hd).2

private theorem axis_stats {d : ℕ} (i : Fin d) :
    let y : Fin d → ℝ := fun j => if j = i then 1 else 0
    simplex y ∧ energy y = 1 := by
  dsimp only
  exact ⟨⟨fun j => by dsimp only; split <;> positivity, by simp⟩,
    by simp [energy, apply_ite (fun r : ℝ => r^2)]⟩

private theorem simplex_interpolate {d : ℕ} {a b : Fin d → ℝ} (ha : simplex a)
    (hb : simplex b) {w : ℝ} (hw : w ∈ Icc 0 1) :
    simplex (fun i => (1 - w) * a i + w * b i) := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) (ha.1 i))
    (mul_nonneg hw.1 (hb.1 i)), ?_⟩
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, ha.2, hb.2]

/-- Interpolating a profile towards a strict cap yields strictly capped profiles
with energies arbitrarily close to the starting energy. -/
theorem strict_cap_approximation {d : ℕ} {a b : Fin d → ℝ} (ha : simplex a) (hb : simplex b)
    {t : ℝ} (hat : ∀ i, a i ≤ t) (hbt : ∀ i, b i < t) {c : ℝ} (hc : c < energy a) :
    ∃ y : Fin d → ℝ, simplex y ∧ c < energy y ∧ ∀ i, y i < t := by
  let y (w : ℝ) (i : Fin d) := (1 - w) * a i + w * b i
  have hcont : Continuous (fun w => energy (y w)) := by unfold energy y; fun_prop
  have h0 : y 0 = a := by funext i; simp [y]
  have hn : ∀ᶠ w in nhds (0 : ℝ), c < energy (y w) := by
    apply hcont.continuousAt.eventually
    exact lt_mem_nhds (by simpa only [h0] using hc)
  have hn' : ∀ᶠ w in 𝓝[>] (0 : ℝ), c < energy (y w) := hn.filter_mono nhdsWithin_le_nhds
  have hw' : ∀ᶠ w in 𝓝[>] (0 : ℝ), w ∈ Ioc 0 1 := Ioc_mem_nhdsGT (zero_lt_one' ℝ)
  obtain ⟨w, hw, hwe⟩ := (hw'.and hn').exists
  refine ⟨y w, simplex_interpolate ha hb ⟨hw.1.le, hw.2⟩, hwe, fun i => ?_⟩
  have hi := add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (hat i) (sub_nonneg.mpr hw.2))
    (mul_lt_mul_of_pos_left (hbt i) hw.1)
  dsimp [y]
  linarith

private theorem orbit_root_strict_count {d : ℕ} {y : Fin d → ℝ} (hy : simplex y) (t : ℝ) :
    ∀ᵐ x ∂orbit (rootProfile y), (strictCount t (squared x)).card = (strictCount t y).card := by
  let u (n : ℕ) : ℝ := t + 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h := tendsto_const_nhds (x := t) (f := (atTop : Filter ℕ))
      simpa [u] using h.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · change t < t + 1 / ((n : ℝ) + 1)
      exact lt_add_of_pos_right _ (by positivity)
  filter_upwards [ae_all_iff.mpr fun n : ℕ => (orbit_root_count hy (u n)).2] with x hx
  obtain ⟨n, hn₁, hn₂⟩ :=
    ((hu.eventually (counted_eventually_eq t (squared x))).and
      (hu.eventually (counted_eventually_eq t y))).exists
  rw [← hn₁, ← hn₂, hx n]

/-- A two-orbit law at the specified scaled coordinate moment and probability. -/
def OrbitWitness {d : ℕ} (i : Fin d) (f : Measure (Fin d → ℝ) → ℝ) (c p : ℝ) : Prop :=
  ∃ (a b : Fin d → ℝ) (w : ℝ), simplex a ∧ simplex b ∧ w ∈ Icc 0 1 ∧
    let μ := orbitMix (rootProfile a) (rootProfile b) w
    SphereLaw μ ∧ SignInvariant μ ∧ (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c ∧ f μ = p

private theorem closed_orbits {d : ℕ} (i : Fin d) {t c : ℝ} {a b : Fin d → ℝ}
    (ha : simplex a) (hb : simplex b) {w : ℝ} (hw : w ∈ Icc 0 1)
    (he : (1 - w) * energy a + w * energy b = c) :
    OrbitWitness i (fun μ => tail μ i t) c
      (((1 - w) * (counted t a).card + w * (counted t b).card) / (d : ℝ)) := by
  obtain ⟨hμ, hsign, hE, hC⟩ := mix_stats ha hb hw t
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  refine ⟨a, b, w, ha, hb, hw, hμ, hsign, ?_, ?_⟩
  · exact (integral_fourthSum hμ i).symm.trans (hE.trans he)
  · exact (eq_div_iff hd.ne').mpr (by rw [mul_comm, ← integral_countFun hμ i, hC])

private theorem strict_orbits {d : ℕ} (i : Fin d) {t c : ℝ} {a b : Fin d → ℝ}
    (ha : simplex a) (hb : simplex b) {w : ℝ} (hw : w ∈ Icc 0 1)
    (he : (1 - w) * energy a + w * energy b = c) :
    OrbitWitness i (fun μ => strictTail μ i t) c
      (((1 - w) * (strictCount t a).card + w * (strictCount t b).card) / (d : ℝ)) := by
  obtain ⟨hμ, hsign, hE⟩ := orbitMix_root_moment ha hb hw
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  have stats {y : Fin d → ℝ} (hy : simplex y) :
      let f (x : Fin d → ℝ) : ℝ := (strictCount t (squared x)).card
      Integrable f (orbit (rootProfile y)) ∧
        (∫ x, f x ∂orbit (rootProfile y)) = (strictCount t y).card := by
    let h := (orbit_root_count hy t).1
    let := h.probability
    exact ⟨(strict_count_integral h i t).1,
      (integral_congr_ae ((orbit_root_strict_count hy t).mono fun _ hx => by rw [hx])).trans
        (by simp)⟩
  obtain ⟨hiA, hcA⟩ := stats ha
  obtain ⟨hiB, hcB⟩ := stats hb
  refine ⟨a, b, w, ha, hb, hw, hμ, hsign, ?_, ?_⟩
  · exact (integral_fourthSum hμ i).symm.trans (hE.trans he)
  · apply (eq_div_iff hd.ne').mpr
    rw [mul_comm, ← (strict_count_integral hμ i t).2, orbitMix,
      integral_add_measure (hiA.smul_measure ENNReal.ofReal_ne_top)
        (hiB.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hw.2),
      ENNReal.toReal_ofReal hw.1, smul_eq_mul, smul_eq_mul, hcA, hcB]

theorem uniform_strict_count {d : ℕ} {t : ℝ} :
    (strictCount t (fun _ : Fin d => 1 / (d : ℝ))).card =
      if t < 1 / (d : ℝ) then d else 0 := by
  simp only [strictCount, Finset.filter_const]
  split <;> simp

theorem axis_strict_count {d : ℕ} (i : Fin d) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t < 1) :
    (strictCount t (fun j => if j = i then (1 : ℝ) else 0)).card = 1 := by
  classical
  rw [show strictCount t (fun j => if j = i then (1 : ℝ) else 0) = {i} by
    ext j
    by_cases hj : j = i <;> simp [strictCount, hj, ht₁, not_lt.mpr ht]]
  simp

theorem axis_closed_count {d : ℕ} (i : Fin d) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    (counted t (fun j => if j = i then (1 : ℝ) else 0)).card = 1 := by
  classical
  rw [show counted t (fun j => if j = i then (1 : ℝ) else 0) = {i} by
    ext j
    by_cases hj : j = i <;> simp [counted, hj, ht₁, not_le.mpr ht]]
  simp

private theorem closed_count_zero {d : ℕ} {t : ℝ} {y : Fin d → ℝ} (h : ∀ i, y i < t) :
    (counted t y).card = 0 := by simp [counted, fun i => not_le.mpr (h i)]

private theorem strict_count_zero {d : ℕ} {t : ℝ} {y : Fin d → ℝ} (h : ∀ i, y i ≤ t) :
    (strictCount t y).card = 0 := by simp [strictCount, fun i => not_lt.mpr (h i)]

theorem knot_spacing {d j : ℕ} {t : ℝ} (hj : j + 1 < d) (hdt : (d : ℝ) * t < 1) :
    0 < lowerEnergy d t (j + 1) - lowerEnergy d t j := by
  have hj₀ : j < d := by omega
  rw [lowerEnergy_sub hj₀ hj, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  have h₁ : (j : ℝ) < d := by exact_mod_cast hj₀
  have h₂ : ((j : ℝ) + 1) < d := by exact_mod_cast hj
  exact div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hdt)) zero_lt_one)
    (mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₁))

/-- Mixing consecutive low knots attains the interpolated strict count at the exact moment. -/
theorem low_adjacent_strict_orbits {d j : ℕ} (i : Fin d) {t c : ℝ} (ht : 0 ≤ t)
    (hdt : (d : ℝ) * t < 1) (hj : j + 1 < d)
    (hc : c ∈ Icc (lowerEnergy d t j) (lowerEnergy d t (j + 1))) :
    OrbitWitness i (fun μ => strictTail μ i t) c
      (((d : ℝ) - j - (c - lowerEnergy d t j) /
        (lowerEnergy d t (j + 1) - lowerEnergy d t j)) / (d : ℝ)) := by
  have hj₀ : j < d := by omega
  obtain ⟨a, ha, hae, hac⟩ := low_strict_profile hj₀ ht hdt
  obtain ⟨b, hb, hbe, hbc⟩ := low_strict_profile hj ht hdt
  obtain ⟨w, hw, he⟩ := mix_parameters hc
  have hw' : w = (c - lowerEnergy d t j) / (lowerEnergy d t (j + 1) - lowerEnergy d t j) :=
    (eq_div_iff (knot_spacing hj hdt).ne').mpr (by linarith only [he])
  have h := strict_orbits i (t := t) ha hb hw (by rw [hae, hbe, he])
  rw [hac, hbc, Nat.cast_sub hj₀.le, Nat.cast_sub hj.le, Nat.cast_add, Nat.cast_one] at h
  convert h using 2
  rw [← hw']
  ring

/-- From the last low knot to the axis, the strict count stays one at every mixed moment. -/
theorem low_final_strict_orbits {d : ℕ} (i : Fin d) {t c : ℝ} (ht : 0 ≤ t)
    (hdt : (d : ℝ) * t < 1) (hc : c ∈ Icc (lowerEnergy d t (d - 1)) 1) :
    OrbitWitness i (fun μ => strictTail μ i t) c (1 / (d : ℝ)) := by
  have hd := i.pos
  have ht₁ : t < 1 := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith [mul_le_mul_of_nonneg_right hd' ht]
  obtain ⟨a, ha, hae, hac⟩ := low_strict_profile (show d - 1 < d by omega) ht hdt
  obtain ⟨w, hw, he⟩ := mix_parameters hc
  obtain ⟨hb, hbe⟩ := axis_stats i
  have h := strict_orbits i (t := t) ha hb hw (by rw [hae, hbe, he])
  rw [hac, show d - (d - 1) = 1 by omega, axis_strict_count i ht ht₁, Nat.cast_one] at h
  convert h using 2
  ring

private theorem count_one_closed_orbits {d : ℕ} (i : Fin d) {t c : ℝ} {y : Fin d → ℝ}
    (hy : simplex y) (hcount : (counted t y).card = 1) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hc : c ∈ Icc (energy y) 1) :
    OrbitWitness i (fun μ => tail μ i t) c (1 / (d : ℝ)) := by
  obtain ⟨w, hw, he⟩ := mix_parameters hc
  obtain ⟨hb, hbe⟩ := axis_stats i
  have h := closed_orbits i (t := t) hy hb hw (by rw [hbe, he])
  rw [hcount, axis_closed_count i ht ht₁, Nat.cast_one] at h
  simpa using h

private theorem exists_low_knot_below {d j : ℕ} {t c : ℝ} (ht : 0 < t)
    (hc : lowerEnergy d t j < c) :
    ∃ s ∈ Ico 0 t, lowerEnergy d s j < c := by
  have hcont : Continuous (fun s : ℝ => lowerEnergy d s j) := by unfold lowerEnergy; fun_prop
  have hn : ∀ᶠ s in 𝓝[<] t, lowerEnergy d s j < c :=
    (hcont.continuousAt.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
  have hs : ∀ᶠ s in 𝓝[<] t, s ∈ Ico 0 t := Ico_mem_nhdsLT ht
  exact (hs.and hn).exists

/-- Above the final low knot, the closed count one is realized at the exact moment.
The same witness covers moments above the uniform moment at the mean threshold. -/
theorem low_final_closed_orbits {d : ℕ} (i : Fin d) {t c : ℝ} (ht : 0 < t)
    (ht₁ : t ≤ 1) (hdt : (d : ℝ) * t ≤ 1)
    (h : (d : ℝ) * t < 1 ∨ 1 < d)
    (hc : c ∈ Ioc (lowerEnergy d t (d - 1)) 1) :
    OrbitWitness i (fun μ => tail μ i t) c (1 / (d : ℝ)) := by
  have hd := i.pos
  obtain ⟨s, hs, hse⟩ := exists_low_knot_below ht hc.1
  obtain ⟨y, hy, he, hcount⟩ := low_closed_profile (show d - 1 < d by omega) hs.1 hs.2 hdt
    (h.imp_right fun h => by omega)
  rw [show d - (d - 1) = 1 by omega] at hcount
  exact count_one_closed_orbits i hy hcount ht ht₁ ⟨he ▸ hse.le, hc.2⟩

/-- The closed low segment is approached by two orbits of slightly perturbed profiles,
with the fourth moment held fixed. -/
theorem low_adjacent_closed_orbits {d j : ℕ} (i : Fin d) {t c : ℝ} (ht : 0 < t)
    (hdt : (d : ℝ) * t < 1) (hj : j + 1 < d)
    (hc : c ∈ Ioc (lowerEnergy d t j) (lowerEnergy d t (j + 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, OrbitWitness i (fun μ => tail μ i t) c p ∧
      p < ((d : ℝ) - j - (c - lowerEnergy d t j) /
        (lowerEnergy d t (j + 1) - lowerEnergy d t j)) / (d : ℝ) + ε := by
  have hj₀ : j < d := by omega
  let P (s : ℝ) := ((d : ℝ) - j - (c - lowerEnergy d s j) /
    (lowerEnergy d s (j + 1) - lowerEnergy d s j)) / (d : ℝ)
  have hcont (k : ℕ) : Continuous (fun s : ℝ => lowerEnergy d s k) := by
    unfold lowerEnergy
    fun_prop
  have hP : ContinuousAt P t := by
    dsimp [P]
    exact ((continuousAt_const.sub
      ((continuousAt_const.sub (hcont j).continuousAt).div
        ((hcont (j+1)).continuousAt.sub (hcont j).continuousAt)
        (knot_spacing hj hdt).ne')).div_const _)
  have hn : ∀ᶠ s in 𝓝[<] t, lowerEnergy d s j < c ∧ P s < P t + ε :=
    (((hcont j).continuousAt.eventually (gt_mem_nhds hc.1)).and
      (hP.eventually (gt_mem_nhds (lt_add_of_pos_right (P t) hε)))).filter_mono
        nhdsWithin_le_nhds
  have hs' : ∀ᶠ s in 𝓝[<] t, s ∈ Ico 0 t := Ico_mem_nhdsLT ht
  obtain ⟨s, hs, hsc, hPs⟩ := (hs'.and hn).exists
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  have hds : (d : ℝ) * s < 1 := (mul_lt_mul_of_pos_left hs.2 hd).trans hdt
  have hupper : lowerEnergy d t (j + 1) ≤ lowerEnergy d s (j + 1) := by
    rw [lowerEnergy_centered hj, lowerEnergy_centered hj]
    have hsq : ((d : ℝ) * t - 1)^2 ≤ ((d : ℝ) * s - 1)^2 := by
      have h := pow_le_pow_left₀ (sub_nonneg.mpr hdt.le)
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hs.2.le hd.le) 1) 2
      nlinarith only [h]
    have hj' : ((j + 1 : ℕ) : ℝ) < d := by exact_mod_cast hj
    have hcoef : 0 ≤ ((j+1 : ℕ) : ℝ) / ((d : ℝ) * ((d : ℝ) - ↑(j+1 : ℕ))) :=
      div_nonneg (Nat.cast_nonneg _) (mul_nonneg hd.le (sub_nonneg.mpr hj'.le))
    exact add_le_add_right (mul_le_mul_of_nonneg_left hsq hcoef) _
  obtain ⟨a, ha, hae, hac⟩ := low_closed_profile hj₀ hs.1 hs.2 hdt.le (Or.inl hdt)
  obtain ⟨b, hb, hbe, hbc⟩ := low_closed_profile hj hs.1 hs.2 hdt.le (Or.inl hdt)
  obtain ⟨w, hw, he⟩ := mix_parameters (a := lowerEnergy d s j)
    ⟨hsc.le, hc.2.trans hupper⟩
  have hw' : w = (c - lowerEnergy d s j) / (lowerEnergy d s (j + 1) - lowerEnergy d s j) :=
    (eq_div_iff (knot_spacing hj hds).ne').mpr (by linarith only [he])
  refine ⟨P s, ?_, hPs⟩
  have hwit := closed_orbits i (t := t) ha hb hw (by rw [hae, hbe, he])
  rw [hac, hbc, Nat.cast_sub hj₀.le, Nat.cast_sub hj.le, Nat.cast_add, Nat.cast_one] at hwit
  change OrbitWitness i (fun μ => tail μ i t) c (P s)
  dsimp only [P]
  convert hwit using 2
  rw [← hw']
  ring

/-- At the mean threshold the uniform orbit has strict count zero and the axis has one. -/
theorem mean_strict_orbits {d : ℕ} (i : Fin d) (hd : 1 < d) {c : ℝ}
    (hc : c ∈ Icc (1 / (d : ℝ)) 1) :
    OrbitWitness i (fun μ => strictTail μ i (1 / (d : ℝ))) c
      (((c - 1 / (d : ℝ)) / (1 - 1 / (d : ℝ))) / (d : ℝ)) := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hu : 1 / (d : ℝ) < 1 := (div_lt_iff₀ (by positivity)).mpr (by simpa using hd')
  obtain ⟨ha, hae⟩ := uniform_simplex i.pos
  obtain ⟨hb, hbe⟩ := axis_stats i
  obtain ⟨w, hw, he⟩ := mix_parameters hc
  have hw' : w = (c - 1 / (d : ℝ)) / (1 - 1 / (d : ℝ)) :=
    (eq_div_iff (sub_pos.mpr hu).ne').mpr (by linarith only [he])
  have h := strict_orbits i (t := 1 / (d : ℝ)) ha hb hw (by rw [hae, hbe, he])
  rw [uniform_strict_count, ite_eq_right (lt_irrefl _), axis_strict_count i (by positivity) hu] at h
  simpa [hw'] using h

theorem uniform_closed_count {d : ℕ} {t : ℝ} (h : t ≤ 1 / (d : ℝ)) :
    (counted t (fun _ : Fin d => 1 / (d : ℝ))).card = d := by
  simp only [counted, Finset.filter_const, ite_eq_left h, Finset.card_univ, Fintype.card_fin]

/-- The uniform orbit realizes the full closed count at the minimal moment. -/
theorem uniform_closed_orbit {d : ℕ} (i : Fin d) {t : ℝ} (ht : t ≤ 1 / (d : ℝ)) :
    OrbitWitness i (fun μ => tail μ i t) (1 / (d : ℝ)) 1 := by
  obtain ⟨ha, hae⟩ := uniform_simplex i.pos
  have h := closed_orbits i (t := t) ha ha (w := 0) ⟨le_rfl, zero_le_one⟩ (by simpa using hae)
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  rw [uniform_closed_count ht] at h
  simpa [hd] using h

/-- Every feasible moment at threshold one has a strict zero-count witness.
Below the top moment the closed count zero also has a witness. -/
theorem terminal_orbits {d : ℕ} (i : Fin d) {c : ℝ} (hc : c ∈ Icc (1 / (d : ℝ)) 1) :
    OrbitWitness i (fun μ => strictTail μ i 1) c 0 ∧
      (c < 1 → OrbitWitness i (fun μ => tail μ i 1) c 0) := by
  obtain ⟨ha, hae⟩ := uniform_simplex i.pos
  obtain ⟨hb, hbe⟩ := axis_stats i
  obtain ⟨w, hw, he⟩ := mix_parameters hc
  refine ⟨?_, fun hc₁ => ?_⟩
  · have h := strict_orbits i (t := 1) ha hb hw (by rw [hae, hbe, he])
    rw [strict_count_zero (simplex_le_one ha), strict_count_zero (simplex_le_one hb)] at h
    simpa using h
  · have hcap : ∀ _ : Fin d, (1 : ℝ) / d < 1 := fun _ => hae ▸ hc.1.trans_lt hc₁
    obtain ⟨y, hy, hye, hyt⟩ := strict_cap_approximation hb ha (simplex_le_one hb) hcap
      (hbe ▸ hc₁)
    obtain ⟨v, hv, he'⟩ := mix_parameters (a := 1 / (d : ℝ)) ⟨hc.1, hye.le⟩
    have h := closed_orbits i (t := 1) ha hy hv (by rw [hae, he'])
    rw [closed_count_zero hcap, closed_count_zero hyt] at h
    simpa using h

theorem cap_energy_lt_one {d : ℕ} {t : ℝ} {a : Fin d → ℝ} (ha : simplex a)
    (hat : ∀ i, a i ≤ t) (ht₁ : t < 1) : energy a < 1 := by
  have h : energy a ≤ t := calc
    _ ≤ ∑ i, t * a i := Finset.sum_le_sum fun i _ => by
      simpa [pow_two] using mul_le_mul_of_nonneg_right (hat i) (ha.1 i)
    _ = t := by rw [← Finset.mul_sum, ha.2, mul_one]
  exact h.trans_lt ht₁

/-- Above the mean and below one, the packed cap attains the zero strict count.
Its orbit interpolates to both the uniform and the axis moments. -/
theorem high_strict_orbits {d : ℕ} (i : Fin d) {t c : ℝ}
    (ht : 1 / (d : ℝ) < t) (ht₁ : t < 1) (hc : c ∈ Icc (1 / (d : ℝ)) 1) :
    let M := upperEnergy t (maxCount d t + 1)
    OrbitWitness i (fun μ => strictTail μ i t) c
      (max 0 ((c - M) / (1 - M)) / (d : ℝ)) := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  have ht₀ : 0 < t := (by positivity : 0 < 1 / (d : ℝ)).trans ht
  obtain ⟨a, ha, hae, hat⟩ :=
    packed_cap_profile (d := d) ht₀ (by simpa [mul_comm] using (div_lt_iff₀ hd).mp ht)
  have ha₁ := cap_energy_lt_one ha hat ht₁
  dsimp only
  rw [← hae]
  by_cases hca : c ≤ energy a
  · obtain ⟨b, hb⟩ := uniform_simplex i.pos
    obtain ⟨w, hw, he⟩ := mix_parameters ⟨hc.1, hca⟩
    have h := strict_orbits i (t := t) b ha hw (by rw [hb, he])
    rw [strict_count_zero (fun _ => ht.le), strict_count_zero hat] at h
    have hdiv := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hca)
      (sub_nonneg.mpr ha₁.le)
    simpa [max_eq_left hdiv] using h
  · have hca := lt_of_not_ge hca
    obtain ⟨b, hb⟩ := axis_stats i
    obtain ⟨w, hw, he⟩ := mix_parameters ⟨hca.le, hc.2⟩
    have hw' : w = (c - energy a) / (1 - energy a) :=
      (eq_div_iff (sub_pos.mpr ha₁).ne').mpr (by linarith only [he])
    have h := strict_orbits i (t := t) ha b hw (by rw [hb, he])
    rw [strict_count_zero hat, axis_strict_count i ht₀.le ht₁] at h
    simpa [hw', max_eq_right (div_nonneg (sub_nonneg.mpr hca.le) (sub_nonneg.mpr ha₁.le))]
      using h

/-- Below packed energy, even strict caps on the coordinates allow exact closed
probability zero at the prescribed moment. -/
theorem high_zero_closed_orbits {d : ℕ} (i : Fin d) {t c : ℝ}
    (ht : 1 / (d : ℝ) < t) (hc : 1 / (d : ℝ) ≤ c)
    (hcM : c < upperEnergy t (maxCount d t + 1)) :
    OrbitWitness i (fun μ => tail μ i t) c 0 := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  have ht₀ : 0 < t := (by positivity : 0 < 1 / (d : ℝ)).trans ht
  obtain ⟨a, ha, hae, hat⟩ :=
    packed_cap_profile (d := d) ht₀ (by simpa [mul_comm] using (div_lt_iff₀ hd).mp ht)
  obtain ⟨b, hb⟩ := uniform_simplex i.pos
  obtain ⟨y, hy, hye, hyt⟩ := strict_cap_approximation ha b hat (fun _ => ht) (hae ▸ hcM)
  obtain ⟨w, hw, he⟩ := mix_parameters ⟨hc, hye.le⟩
  have h := closed_orbits i (t := t) b hy hw (by rw [hb, he])
  rw [closed_count_zero (fun _ => ht), closed_count_zero hyt] at h
  simpa using h

/-- From the packed energy to the axis moment, strict caps approaching the packed
profile give closed probabilities approaching the affine boundary at exact moment. -/
theorem high_final_closed_orbits {d : ℕ} (i : Fin d) {t c : ℝ}
    (ht : 1 / (d : ℝ) < t) (ht₁ : t < 1)
    (hc : c ∈ Icc (upperEnergy t (maxCount d t + 1)) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, OrbitWitness i (fun μ => tail μ i t) c p ∧
      p < ((c - upperEnergy t (maxCount d t + 1)) /
        (1 - upperEnergy t (maxCount d t + 1))) / (d : ℝ) + ε := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  have ht₀ : 0 < t := (by positivity : 0 < 1 / (d : ℝ)).trans ht
  obtain ⟨a, ha, hae, hat⟩ :=
    packed_cap_profile (d := d) ht₀ (by simpa [mul_comm] using (div_lt_iff₀ hd).mp ht)
  let M := energy a
  have hM₁ : M < 1 := cap_energy_lt_one ha hat ht₁
  rw [← hae] at hc ⊢
  let P (e : ℝ) := ((c - e) / (1 - e)) / (d : ℝ)
  have hP : ContinuousAt P M := by
    unfold P
    exact ((continuousAt_const.sub continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hM₁).ne').div_const _
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.mp
    (hP.eventually (gt_mem_nhds (lt_add_of_pos_right (P M) hε)))
  obtain ⟨b, hb⟩ := uniform_simplex i.pos
  obtain ⟨y, hy, hye, hyt⟩ := strict_cap_approximation ha b hat (fun _ => ht)
    (show M - δ < energy a from sub_lt_self _ hδ)
  have hle : energy y ≤ M := by
    simpa only [M, hae] using (capped_energy hy ht₀ ht₁.le (fun k => (hyt k).le)).1
  have happrox : P (energy y) < P M + ε := hδP (by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith only [hye])
  obtain ⟨z, hz⟩ := axis_stats i
  obtain ⟨w, hw, he⟩ := mix_parameters ⟨hle.trans hc.1, hc.2⟩
  have hw' : w = (c - energy y) / (1 - energy y) :=
    (eq_div_iff (sub_pos.mpr (hle.trans_lt hM₁)).ne').mpr (by linarith only [he])
  have h := closed_orbits i (t := t) hy z hw (by rw [hz, he])
  rw [closed_count_zero hyt, axis_closed_count i ht₀ ht₁.le] at h
  exact ⟨P (energy y), by simpa [P, hw'] using h, happrox⟩


theorem lowerEnergy_at_mean {d j : ℕ} (hj : j < d) :
    lowerEnergy d (1 / (d : ℝ)) j = 1 / (d : ℝ) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [lowerEnergy_centered hj, mul_one_div_cancel hd]
  simp

/-- The mean-threshold closed count one is attained at every nonuniform moment. -/
theorem mean_closed_orbits {d : ℕ} (i : Fin d) (hd : 1 < d) {c : ℝ}
    (hc : c ∈ Ioc (1 / (d : ℝ)) 1) :
    OrbitWitness i (fun μ => tail μ i (1 / (d : ℝ))) c (1 / (d : ℝ)) := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have ht : 1 / (d : ℝ) < 1 := (div_lt_iff₀ (by positivity)).mpr (by simpa using hd')
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  refine low_final_closed_orbits i (by positivity) ht.le ?_ (Or.inr hd) ?_
  · rw [mul_one_div_cancel hd₀]
  · rw [lowerEnergy_at_mean (by omega : d - 1 < d)]
    exact hc

/-- At the maximal moment the axis orbit realizes closed count one. -/
theorem axis_closed_orbit {d : ℕ} (i : Fin d) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    OrbitWitness i (fun μ => tail μ i t) 1 (1 / (d : ℝ)) := by
  obtain ⟨ha, he⟩ := axis_stats i
  have h := closed_orbits i (t := t) (c := 1) ha ha (w := 0) ⟨le_rfl, zero_le_one⟩ (by simp [he])
  rw [axis_closed_count i ht ht₁] at h
  simpa using h

/-- The strict probability of a uniform orbit is the indicator that the
threshold lies below the common coordinate square. -/
theorem uniform_strict_orbit {d : ℕ} (i : Fin d) (t : ℝ) :
    OrbitWitness i (fun μ => strictTail μ i t) (1 / (d : ℝ))
      (if t < 1 / (d : ℝ) then 1 else 0) := by
  obtain ⟨ha, hae⟩ := uniform_simplex i.pos
  have h := strict_orbits i (t := t) ha ha (w := 0) ⟨le_rfl, zero_le_one⟩ (by simpa using hae)
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  rw [uniform_strict_count] at h
  by_cases ht : t < 1 / (d : ℝ)
  · rw [ite_eq_left ht] at h ⊢
    simpa [hd] using h
  · rw [ite_eq_right ht] at h ⊢
    simpa using h

end

end D5.S3.Topology.Measures.SphericalFourthLowerTail
