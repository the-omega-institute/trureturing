/- GID: D5/S3/Topology/Measures/SphericalFourthLowerTail
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/SphericalFourthLowerTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lower supports for the coordinate threshold count on the simplex. -/

import D5.S3.Topology.Measures.SphericalFourthStrictTail

/-! Lower threshold-count bounds at prescribed simplex energy. -/

open Filter Set
open scoped Topology
open scoped BigOperators

namespace D5.S3.Topology.Measures.SphericalFourthLowerTail

open SphericalFourthTail SphericalFourthStrictTail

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
  have hn' := Filter.Eventually.filter_mono nhdsWithin_le_nhds hn
  obtain ⟨w, hw, hwe⟩ := ((Ioc_mem_nhdsGT (zero_lt_one' ℝ)).and hn').exists
  refine ⟨y w, simplex_interpolate ha hb ⟨hw.1.le, hw.2⟩, hwe, fun i => ?_⟩
  have hi := add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (hat i) (sub_nonneg.mpr hw.2))
    (mul_lt_mul_of_pos_left (hbt i) hw.1)
  dsimp [y]
  linarith

end

end D5.S3.Topology.Measures.SphericalFourthLowerTail
