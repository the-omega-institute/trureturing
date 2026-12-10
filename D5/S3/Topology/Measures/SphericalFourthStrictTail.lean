/- GID: D5/S3/Topology/Measures/SphericalFourthStrictTail
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/SphericalFourthStrictTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least upper bound of strict coordinate tails at fixed fourth moment. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.Measures.SphericalFourthTail
import Mathlib.MeasureTheory.Measure.Continuity

open MeasureTheory Set
open scoped ENNReal

namespace D5.S3.Topology.Measures.SphericalFourthStrictTail

open SphericalFourthTail

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

/-- The probability that the square of the selected coordinate exceeds the threshold. -/
def strictTail {d : ℕ} (μ : Measure (Fin d → ℝ)) (i : Fin d) (t : ℝ) : ℝ :=
  (μ {x | t < (x i)^2}).toReal

private theorem tail_le_strictTail {d : ℕ} {μ : Measure (Fin d → ℝ)}
    [IsFiniteMeasure μ] (i : Fin d) {t u : ℝ} (htu : t < u) :
    tail μ i u ≤ strictTail μ i t :=
  (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2
    (measure_mono fun _ hx => htu.trans_le hx)

private theorem strictTail_one {d : ℕ} {μ : Measure (Fin d → ℝ)}
    (hμ : SphereLaw μ) (i : Fin d) : strictTail μ i 1 = 0 := by
  have hnull : μ {x | 1 < (x i)^2} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hμ.sphere] with x hx
    have hi := Finset.single_le_sum (f := fun j : Fin d => (x j)^2)
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    exact not_lt_of_ge (hx ▸ hi)
  simp only [strictTail, hnull, ENNReal.toReal_zero]

private theorem strictTail_le {d : ℕ} {μ : Measure (Fin d → ℝ)}
    [IsFiniteMeasure μ] (i : Fin d) {t r : ℝ} (ht : t < 1) (hr : 0 ≤ r)
    (h : ∀ u ∈ Ioc t 1, tail μ i u ≤ r) : strictTail μ i t ≤ r := by
  let u (n : ℕ) : ℝ := t + (1 - t) / ((n : ℝ) + 1)
  have hu (n : ℕ) : u n ∈ Ioc t 1 := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨lt_add_of_pos_right _ (div_pos (sub_pos.mpr ht) (by positivity)), ?_⟩
    dsimp [u]
    linarith [div_le_self (sub_nonneg.mpr ht.le) hn]
  let A (n : ℕ) : Set (Fin d → ℝ) := {x | u n ≤ (x i)^2}
  have hmono : Monotone A := by
    intro m n hmn x hx
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hden : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith
    change u n ≤ (x i)^2
    change u m ≤ (x i)^2 at hx
    exact (add_le_add_right
      (div_le_div_of_nonneg_left (sub_nonneg.mpr ht.le) (by positivity) hden) t).trans hx
  have hunion : (⋃ n, A n) = {x | t < (x i)^2} := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact (hu n).1.trans_le hn
    · intro hx
      have hx' : 0 < (x i)^2 - t := sub_pos.mpr hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hx' (sub_pos.mpr ht))
      have hsmall := (lt_div_iff₀ (sub_pos.mpr ht)).mp hn
      refine ⟨n, ?_⟩
      change u n ≤ (x i)^2
      dsimp [u]
      rw [one_div, mul_comm, ← div_eq_mul_inv] at hsmall
      linarith only [hsmall]
  unfold strictTail
  rw [← hunion, hmono.measure_iUnion]
  apply ENNReal.toReal_le_of_le_ofReal hr
  refine iSup_le fun n => ?_
  have hn := ENNReal.ofReal_le_ofReal (h (u n) (hu n))
  change ENNReal.ofReal (μ (A n)).toReal ≤ ENNReal.ofReal r at hn
  rwa [ENNReal.ofReal_toReal (measure_ne_top μ (A n))] at hn

/-- At a feasible fourth moment, the strict coordinate tail has supremum equal to the
supremum of the closed optima at all thresholds in `(t, 1]`, with zero included for
the endpoint `t = 1`. Each closed optimum has an admissible two-orbit witness. -/
theorem isLUB_strict_tail {d : ℕ} (i : Fin d) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    {c : ℝ} (hc : c ∈ Icc (1 / (d : ℝ)) 1) :
    IsLUB {p | ∃ μ : Measure (Fin d → ℝ), SphereLaw μ ∧
        (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c ∧ strictTail μ i t = p}
      (sSup (insert 0 {p | ∃ u ∈ Ioc t 1, ∃ r, Boundary d u c r ∧ p = r / (d : ℝ)})) := by
  let attained := {p | ∃ μ : Measure (Fin d → ℝ), SphereLaw μ ∧
    (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c ∧ strictTail μ i t = p}
  let closed := insert 0 {p | ∃ u ∈ Ioc t 1, ∃ r, Boundary d u c r ∧ p = r / (d : ℝ)}
  have hwitness {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) {r : ℝ} (hr : Boundary d u c r) :
      ∃ μ : Measure (Fin d → ℝ), SphereLaw μ ∧
        (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c ∧ tail μ i u = r / (d : ℝ) := by
    obtain ⟨a, b, w, _, _, _, hμ, _, hmoment, htail⟩ :=
      ((sharp_closed_tail i hu hu₁ c).2.2 r hr).2
    exact ⟨orbitMix a b w, hμ, hmoment, htail⟩
  have hclosed : BddAbove closed := by
    refine ⟨1, ?_⟩
    rintro p (rfl | ⟨u, hu, r, hr, rfl⟩)
    · exact zero_le_one
    · obtain ⟨μ, hμ, _, htail⟩ := hwitness (ht.trans hu.1) hu.2 hr
      have := hμ.probability
      rw [← htail]
      exact measureReal_le_one
  have hzero : 0 ∈ closed := mem_insert _ _
  have hsup := isLUB_csSup (⟨0, hzero⟩ : closed.Nonempty) hclosed
  refine ⟨?_, ?_⟩
  · rintro p ⟨μ, hμ, hmoment, rfl⟩
    have := hμ.probability
    rcases ht₁.lt_or_eq with hlt | rfl
    · apply strictTail_le i hlt (hsup.1 hzero)
      intro u hu
      have hsharp := sharp_closed_tail i (ht.trans hu.1) hu.2 c
      obtain ⟨r, hr⟩ := hsharp.2.1 hc
      exact ((hsharp.2.2 r hr).1 μ hμ hmoment).trans
        (hsup.1 (mem_insert_of_mem _ ⟨u, hu, r, hr, rfl⟩))
    · exact (strictTail_one hμ i).le.trans (hsup.1 hzero)
  · intro z hz
    apply hsup.2
    rintro p (rfl | ⟨u, hu, r, hr, rfl⟩)
    · obtain ⟨r, hr⟩ := (sharp_closed_tail i ht ht₁ c).2.1 hc
      obtain ⟨μ, hμ, hmoment, _⟩ := hwitness ht ht₁ hr
      exact ENNReal.toReal_nonneg.trans (hz ⟨μ, hμ, hmoment, rfl⟩)
    · obtain ⟨μ, hμ, hmoment, htail⟩ := hwitness (ht.trans hu.1) hu.2 hr
      have := hμ.probability
      exact (htail.ge.trans (tail_le_strictTail i hu.1)).trans (hz ⟨μ, hμ, hmoment, rfl⟩)

open Filter
open scoped _root_.Topology

/-- The largest count compatible with a strict threshold on the simplex. -/
def strictMaxCount (d : ℕ) (t : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (fun j : ℕ => (j : ℝ) * t < 1) d

private theorem strictMaxCount_le (d : ℕ) (t : ℝ) : strictMaxCount d t ≤ d := by
  classical
  exact Nat.findGreatest_le _

private theorem strictMaxCount_mul (d : ℕ) (t : ℝ) : (strictMaxCount d t : ℝ) * t < 1 := by
  classical
  exact Nat.findGreatest_spec (P := fun j : ℕ => (j : ℝ) * t < 1) (Nat.zero_le d) (by simp)

private theorem le_strictMaxCount {d j : ℕ} {t : ℝ} (hj : j ≤ d) (ht : (j : ℝ) * t < 1) :
    j ≤ strictMaxCount d t := by
  classical
  exact Nat.le_findGreatest hj ht

/-- The left edge of the constant-count part of the strict envelope above the uniform moment. -/
def strictPlateauStart (d : ℕ) (t : ℝ) : ℝ :=
  if 1 / (d : ℝ) < t then lowerEnergy d t (strictMaxCount d t) else 1 / (d : ℝ)

/-- The explicit graph of the strict optimal expected count. The uniform moment is a
separate branch because the lower knots coalesce at the uniform threshold. -/
def StrictBoundary (d : ℕ) (t c r : ℝ) : Prop :=
  let K := strictMaxCount d t
  let U := upperEnergy t K
  (t = 1 ∧ r = 0) ∨
  (t < 1 ∧ c = 1 / (d : ℝ) ∧ r = if t < 1 / (d : ℝ) then (d : ℝ) else 0) ∨
  (t < 1 ∧ 1 / (d : ℝ) < c ∧
    ((∃ j : ℕ, j < K ∧ 1 / (d : ℝ) < t ∧
      c ∈ Ioc (lowerEnergy d t j) (lowerEnergy d t (j + 1)) ∧
      r = j + (c - lowerEnergy d t j) / (lowerEnergy d t (j + 1) - lowerEnergy d t j)) ∨
     (c ∈ Ioo (strictPlateauStart d t) U ∧ r = K) ∨
     (c ∈ Icc U 1 ∧ r = 1 + (1 - c) / (2 * t - (K : ℝ) * t ^ 2))))

private theorem maxCount_eventually_eq_strictMaxCount (d : ℕ) (t : ℝ) :
    ∀ᶠ u in 𝓝[>] t, maxCount d u = strictMaxCount d t := by
  classical
  let K := strictMaxCount d t
  have hK : K ≤ d := strictMaxCount_le d t
  have hmul : (K : ℝ) * t < 1 := strictMaxCount_mul d t
  have hcont : ContinuousAt (fun u : ℝ => (K : ℝ) * u) t := by fun_prop
  filter_upwards [self_mem_nhdsWithin (s := Ioi t),
    (hcont.eventually_lt continuousAt_const hmul).filter_mono (nhdsWithin_le_nhds (s := Ioi t))] with u hu hku
  change t < u at hu
  rw [maxCount, Nat.findGreatest_eq_iff]
  refine ⟨hK, fun _ => hku.le, ?_⟩
  intro j hj hjd hjmul
  have hjpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  exact (not_le_of_gt hj) (le_strictMaxCount hjd ((mul_lt_mul_of_pos_left hu hjpos).trans_le hjmul))

private theorem lowerEnergy_centered {d j : ℕ} (hj : j < d) (t : ℝ) :
    lowerEnergy d t j = 1 / (d : ℝ) +
      ((j : ℝ) / ((d : ℝ) * ((d : ℝ) - j))) * ((d : ℝ) * t - 1) ^ 2 := by
  have hj' : (j : ℝ) < d := by exact_mod_cast hj
  have hd : 0 < (d : ℝ) := (Nat.cast_nonneg j).trans_lt hj'
  unfold lowerEnergy
  field_simp [hd.ne', (sub_pos.mpr hj').ne']
  ring

private theorem lowerEnergy_increases {d j : ℕ} (hj : j < d)
    {t u : ℝ} (ht : 1 / (d : ℝ) ≤ t) (hu : t ≤ u) :
    lowerEnergy d t j ≤ lowerEnergy d u j := by
  rw [lowerEnergy_centered hj, lowerEnergy_centered hj]
  have hj' : (j : ℝ) < d := by exact_mod_cast hj
  have hd : 0 < (d : ℝ) := (Nat.cast_nonneg j).trans_lt hj'
  have hnon : 0 ≤ (d : ℝ) * t - 1 := by
    have := (div_le_iff₀ hd).mp ht
    linarith
  gcongr

private theorem lowerEnergy_spacing {d j k : ℕ} (hjk : j < k) (hk : k < d)
    {t : ℝ} (ht : 1 / (d : ℝ) < t) : lowerEnergy d t j < lowerEnergy d t k := by
  have hjk' : (j : ℝ) < k := by exact_mod_cast hjk
  have hk' : (k : ℝ) < d := by exact_mod_cast hk
  have hd : 0 < (d : ℝ) := (Nat.cast_nonneg k).trans_lt hk'
  have hpos : 0 < (d : ℝ) * t - 1 := by
    have := (div_lt_iff₀ hd).mp ht
    linarith
  have hcoeff : (j : ℝ) / ((d : ℝ) * ((d : ℝ) - j)) <
      (k : ℝ) / ((d : ℝ) * ((d : ℝ) - k)) := by
    apply (div_lt_div_iff₀ (mul_pos hd (sub_pos.mpr (hjk'.trans hk')))
      (mul_pos hd (sub_pos.mpr hk'))).2
    have hh := mul_pos (mul_pos hd hd) (sub_pos.mpr hjk')
    linarith only [hh, show (d : ℝ) * d * ((k : ℝ) - j) =
      (k : ℝ) * ((d : ℝ) * ((d : ℝ) - j)) - (j : ℝ) * ((d : ℝ) * ((d : ℝ) - k)) by ring]
  rw [lowerEnergy_centered (hjk.trans hk), lowerEnergy_centered hk]
  exact add_lt_add_right (mul_lt_mul_of_pos_right hcoeff (sq_pos_of_pos hpos)) _

private theorem strictMaxCount_lt_dim {d : ℕ} {t : ℝ} (hd : 0 < (d : ℝ))
    (ht : 1 / (d : ℝ) ≤ t) : strictMaxCount d t < d := by
  have hm := strictMaxCount_mul d t
  have hn := strictMaxCount_le d t
  have hp := (div_le_iff₀ hd).mp ht
  by_contra! he
  rw [le_antisymm hn he] at hm
  linarith

private theorem upperEnergy_decreases {K : ℕ} (hK : 1 ≤ K) {t u : ℝ}
    (htu : t ≤ u) (hku : (K : ℝ) * u ≤ 1) :
    upperEnergy u K ≤ upperEnergy t K := by
  have hK' : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hdiff : 0 ≤ 2 - (K : ℝ) * (u + t) := by
    linarith [mul_le_mul_of_nonneg_left htu (Nat.cast_nonneg (α := ℝ) K)]
  have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr hK') (sub_nonneg.mpr htu)) hdiff
  unfold upperEnergy
  linarith only [hh, show ((K : ℝ) - 1) * (u - t) * (2 - (K : ℝ) * (u + t)) =
    ((1 - ((K : ℝ) - 1) * t) ^ 2 + ((K : ℝ) - 1) * t ^ 2) -
    ((1 - ((K : ℝ) - 1) * u) ^ 2 + ((K : ℝ) - 1) * u ^ 2) by ring]

private theorem continuous_strict_value {d : ℕ} (i : Fin d) {t c r : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hc : c ∈ Icc (1 / (d : ℝ)) 1)
    {f : ℝ → ℝ} (hf : ContinuousAt f t) (hr : f t = r)
    (hB : ∀ᶠ u in 𝓝[>] t, Boundary d u c (f u)) :
    IsLUB {p | ∃ μ : Measure (Fin d → ℝ), SphereLaw μ ∧
        (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c ∧ strictTail μ i t = p} (r / (d : ℝ)) := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  have hlim : Tendsto (fun u => f u / (d : ℝ)) (𝓝[>] t) (𝓝 (r / (d : ℝ))) := by
    rw [← hr]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hf.div_const _).tendsto
  have hsup := isLUB_strict_tail i ht ht₁.le hc
  let S := insert 0 {p | ∃ u ∈ Ioc t 1, ∃ q, Boundary d u c q ∧ p = q / (d : ℝ)}
  have hS : ∀ᶠ u in 𝓝[>] t, f u / (d : ℝ) ∈ S := by
    filter_upwards [hB, Ioc_mem_nhdsGT ht₁] with u hb hu
    exact mem_insert_of_mem _ ⟨u, hu, f u, hb, rfl⟩
  have hwitness {u : ℝ} (hu : u ∈ Ioc t 1) {q : ℝ} (hb : Boundary d u c q) :=
    ((sharp_closed_tail i (ht.trans hu.1) hu.2 c).2.2 q hb).2
  have hnonneg : ∀ᶠ u in 𝓝[>] t, 0 ≤ f u / (d : ℝ) := by
    filter_upwards [hB, Ioc_mem_nhdsGT ht₁] with u hb hu
    obtain ⟨a, b, w, _, _, _, _, _, _, htail⟩ := hwitness hu hb
    rw [← htail]
    exact ENNReal.toReal_nonneg
  have hle : sSup S ≤ r / (d : ℝ) := by
    apply csSup_le ⟨0, mem_insert _ _⟩
    rintro p (rfl | ⟨v, hv, q, hb, rfl⟩)
    · exact ge_of_tendsto hlim hnonneg
    · obtain ⟨a, b, w, _, _, _, hm, _, hc', htail⟩ := hwitness hv hb
      have := hm.probability
      apply ge_of_tendsto hlim
      filter_upwards [hB, Ioo_mem_nhdsGT hv.1] with u hb' hu
      have hu' : u ≤ 1 := hu.2.le.trans hv.2
      have hbound := ((sharp_closed_tail i (ht.trans hu.1) hu' c).2.2 (f u) hb').1
      rw [← htail]
      exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2
        (measure_mono fun _ hx => hu.2.le.trans hx)).trans (hbound _ hm hc')
  have hge : r / (d : ℝ) ≤ sSup S := by
    apply le_of_tendsto hlim
    filter_upwards [hB, Ioc_mem_nhdsGT ht₁] with u hb hu
    obtain ⟨a, b, w, _, _, _, hm, _, hc', htail⟩ := hwitness hu hb
    have := hm.probability
    exact (htail.ge.trans (tail_le_strictTail i hu.1)).trans (hsup.1 ⟨orbitMix a b w, hm, hc', rfl⟩)
  exact (le_antisymm hle hge) ▸ hsup

private theorem strictBoundary_exists {d : ℕ} (i : Fin d) {t c : ℝ}
    (ht₁ : t ≤ 1) (hc : c ∈ Icc (1 / (d : ℝ)) 1) : ∃ r, StrictBoundary d t c r := by
  let K := strictMaxCount d t
  let U := upperEnergy t K
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  rcases ht₁.lt_or_eq with ht | rfl
  · rcases hc.1.lt_or_eq with hc₀ | hce
    · by_cases hU : U ≤ c
      · exact ⟨_, Or.inr (Or.inr ⟨ht, hc₀, Or.inr (Or.inr ⟨⟨hU, hc.2⟩, rfl⟩)⟩)⟩
      by_cases hm : strictPlateauStart d t < c
      · exact ⟨_, Or.inr (Or.inr ⟨ht, hc₀, Or.inr (Or.inl ⟨⟨hm, lt_of_not_ge hU⟩, rfl⟩)⟩)⟩
      have ht' : 1 / (d : ℝ) < t := by
        by_contra h
        apply hm
        rwa [strictPlateauStart, ite_eq_right h]
      have hk : c ≤ lowerEnergy d t K := by
        rw [strictPlateauStart, ite_eq_left ht'] at hm
        exact le_of_not_gt hm
      have interval : ∀ k : ℕ, c ≤ lowerEnergy d t k →
          ∃ j < k, c ∈ Ioc (lowerEnergy d t j) (lowerEnergy d t (j + 1)) := by
        intro k
        induction k with
        | zero =>
          intro h
          exact (not_le_of_gt hc₀ (by simpa [lowerEnergy] using h)).elim
        | succ k ih =>
          intro h
          by_cases hj : lowerEnergy d t k < c
          · exact ⟨k, Nat.lt_succ_self _, hj, h⟩
          · obtain ⟨j, hj', hmem⟩ := ih (le_of_not_gt hj)
            exact ⟨j, hj'.trans (Nat.lt_succ_self _), hmem⟩
      obtain ⟨j, hj, hmem⟩ := interval K hk
      exact ⟨_, Or.inr (Or.inr ⟨ht, hc₀, Or.inl ⟨j, hj, ht', hmem, rfl⟩⟩)⟩
    · exact ⟨_, Or.inr (Or.inl ⟨ht, hce.symm, rfl⟩)⟩
  · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩

private theorem eventually_plateauStart {d : ℕ} {t : ℝ} (hd : 0 < (d : ℝ)) {c : ℝ}
    (hc : strictPlateauStart d t < c) : ∀ᶠ u in 𝓝[>] t, plateauStart d u < c := by
  by_cases h : t < 1 / (d : ℝ)
  · rw [strictPlateauStart, ite_eq_right (not_lt_of_ge h.le)] at hc
    filter_upwards [Ioo_mem_nhdsGT h] with u hu
    rwa [plateauStart, ite_eq_right (not_lt_of_ge hu.2.le)]
  · have h' : 1 / (d : ℝ) ≤ t := le_of_not_gt h
    have hk := strictMaxCount_lt_dim hd h'
    have heq : strictPlateauStart d t = lowerEnergy d t (strictMaxCount d t) := by
      rcases h'.lt_or_eq with hlt | he
      · exact ite_eq_left hlt
      · rw [strictPlateauStart, ite_eq_right (not_lt_of_ge he.ge), lowerEnergy_centered hk, ← he]
        field_simp
        ring
    have hcont : ContinuousAt (fun u : ℝ => lowerEnergy d u (strictMaxCount d t)) t := by
      unfold lowerEnergy
      fun_prop
    have he := (hcont.eventually_lt continuousAt_const (heq ▸ hc)).filter_mono (nhdsWithin_le_nhds (s := Ioi t))
    filter_upwards [he, maxCount_eventually_eq_strictMaxCount d t,
      self_mem_nhdsWithin (s := Ioi t)] with u hu hk' htu
    rwa [plateauStart, ite_eq_left (h'.trans_lt htu), hk']

private theorem uniform_boundary_eventually {d : ℕ} (i : Fin d) {t : ℝ}
    (ht : t < 1) :
    ∀ᶠ u in 𝓝[>] t, Boundary d u (1 / (d : ℝ)) (if t < 1 / (d : ℝ) then (d : ℝ) else 0) := by
  classical
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  by_cases h : t < 1 / (d : ℝ)
  · rw [ite_eq_left h]
    filter_upwards [Ioo_mem_nhdsGT h] with u hu
    have hK : maxCount d u = d := by
      rw [maxCount, Nat.findGreatest_eq_iff]
      exact ⟨le_rfl, fun _ => by linarith [(lt_div_iff₀ hd).mp hu.2], fun _ _ hle => by omega⟩
    have hU : 1 / (d : ℝ) ≤ upperEnergy u d := by
      have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast i.pos
      have hsq := mul_nonneg (sub_nonneg.mpr hd₁) (sq_nonneg (1 - (d : ℝ) * u))
      apply (div_le_iff₀ hd).2
      unfold upperEnergy
      linarith only [hsq, show ((d : ℝ) - 1) * (1 - (d : ℝ) * u) ^ 2 =
        ((1 - ((d : ℝ) - 1) * u) ^ 2 + ((d : ℝ) - 1) * u ^ 2) * (d : ℝ) - 1 by ring]
    exact Or.inr (Or.inl ⟨⟨by rw [plateauStart, ite_eq_right (not_lt_of_ge hu.2.le)], by rw [hK]; exact hU⟩,
      by rw [hK]⟩)
  · rw [ite_eq_right h]
    filter_upwards [Ioc_mem_nhdsGT ht] with u hu
    have hu' := (le_of_not_gt h).trans_lt hu.1
    have hK : 1 ≤ maxCount d u := by
      unfold maxCount
      apply Nat.le_findGreatest i.pos
      simpa using hu.2
    have hKd : maxCount d u < d := by
      unfold maxCount
      have h := Nat.findGreatest_le (n := d) (P := fun n : ℕ => (n : ℝ) * u ≤ 1)
      have h' := Nat.findGreatest_spec (P := fun n : ℕ => (n : ℝ) * u ≤ 1)
        (Nat.zero_le d) (by simp)
      by_contra! hn
      rw [le_antisymm h hn] at h'
      linarith [(div_lt_iff₀ hd).mp hu']
    have hzero : lowerEnergy d u 0 = 1 / (d : ℝ) := by simp [lowerEnergy]
    have hstep := lowerEnergy_spacing (j := 0) ((show 0 < (1 : ℕ) by decide)) (hK.trans_lt hKd) hu'
    exact Or.inl ⟨0, hK, hu', ⟨hzero.le, hzero ▸ hstep.le⟩, by simp [hzero]⟩

private theorem boundary_eventually {d : ℕ} (i : Fin d) {t c r : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hB : StrictBoundary d t c r) :
    ∃ f : ℝ → ℝ, ContinuousAt f t ∧ f t = r ∧ ∀ᶠ u in 𝓝[>] t, Boundary d u c (f u) := by
  let K := strictMaxCount d t
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  have hK : 1 ≤ K := le_strictMaxCount i.pos (by simpa using ht₁)
  have hcap := maxCount_eventually_eq_strictMaxCount d t
  rcases hB with ⟨heq, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, hB⟩
  · exact (ht₁.ne heq).elim
  · exact ⟨_, continuousAt_const, rfl, uniform_boundary_eventually i ht₁⟩
  rcases hB with ⟨j, hj, ht', hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · have hjd : j + 1 < d := (Nat.succ_le_of_lt hj).trans_lt (strictMaxCount_lt_dim hd ht'.le)
    let f (u : ℝ) := (j : ℝ) + (c - lowerEnergy d u j) /
      (lowerEnergy d u (j + 1) - lowerEnergy d u j)
    have cont (k : ℕ) : ContinuousAt (fun u => lowerEnergy d u k) t := by
      unfold lowerEnergy
      fun_prop
    refine ⟨f, ?_, rfl, ?_⟩
    · exact continuousAt_const.add ((continuousAt_const.sub (cont j)).div
        ((cont (j + 1)).sub (cont j))
        (sub_pos.mpr (lowerEnergy_spacing (Nat.lt_succ_self j) hjd ht')).ne')
    have hl := ((cont j).eventually_lt continuousAt_const hc.1).filter_mono (nhdsWithin_le_nhds (s := Ioi t))
    filter_upwards [hcap, hl, self_mem_nhdsWithin (s := Ioi t)] with u hk hl' hu
    refine Or.inl ⟨j, hk.symm ▸ hj, ht'.trans hu, ⟨hl'.le, ?_⟩, rfl⟩
    exact hc.2.trans (lowerEnergy_increases hjd ht'.le hu.le)
  · have hucont : ContinuousAt (fun u => upperEnergy u K) t := by
      unfold upperEnergy
      fun_prop
    refine ⟨fun _ => (K : ℝ), continuousAt_const, rfl, ?_⟩
    have hu := (continuousAt_const.eventually_lt hucont hc.2).filter_mono (nhdsWithin_le_nhds (s := Ioi t))
    filter_upwards [hcap, eventually_plateauStart hd hc.1, hu] with u hk hm hu
    exact Or.inr (Or.inl ⟨⟨hm.le, hk.symm ▸ hu.le⟩, hk.symm ▸ rfl⟩)
  · let f (u : ℝ) := 1 + (1 - c) / (2 * u - (K : ℝ) * u ^ 2)
    have hden : 0 < 2 * t - (K : ℝ) * t ^ 2 := by
      nlinarith [mul_pos ht (sub_pos.mpr (strictMaxCount_mul d t))]
    refine ⟨f, ?_, rfl, ?_⟩
    · have hdencont : ContinuousAt (fun u => 2 * u - (K : ℝ) * u ^ 2) t := by fun_prop
      exact continuousAt_const.add (continuousAt_const.div hdencont hden.ne')
    have hmulcont : ContinuousAt (fun u => (K : ℝ) * u) t := by fun_prop
    have hmul := (hmulcont.eventually_lt continuousAt_const (strictMaxCount_mul d t)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi t))
    filter_upwards [hcap, hmul, self_mem_nhdsWithin (s := Ioi t)] with u hk hmul' hu
    exact Or.inr (Or.inr ⟨⟨hk.symm ▸ ((upperEnergy_decreases hK hu.le hmul'.le).trans hc.1),
      hc.2⟩, by simp [f, hk, K]⟩)

/-- At every feasible fourth moment, the explicit piecewise strict count envelope divided
by the dimension is the least upper bound of the strict coordinate tails. -/
theorem sharp_strict_tail {d : ℕ} (i : Fin d) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    {c : ℝ} (hc : c ∈ Icc (1 / (d : ℝ)) 1) :
    (∃ r, StrictBoundary d t c r) ∧
    ∀ r, StrictBoundary d t c r →
      IsLUB {p | ∃ μ : Measure (Fin d → ℝ), SphereLaw μ ∧
        (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c ∧ strictTail μ i t = p} (r / (d : ℝ)) := by
  refine ⟨strictBoundary_exists i ht₁ hc, fun r hr => ?_⟩
  rcases ht₁.lt_or_eq with hlt | rfl
  · obtain ⟨f, hf, he, hB⟩ := boundary_eventually i ht hlt hr
    exact continuous_strict_value i ht hlt hc hf he hB
  · have he : r = 0 := by
      rcases hr with ⟨_, he⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact he
      · exact (lt_irrefl _ h).elim
      · exact (lt_irrefl _ h).elim
    subst r
    simpa using isLUB_strict_tail i ht le_rfl hc

open private simplex energy counted squared fourthSum fourthSum_eq energy_range lowerEnergy_le
  initial_support maxCount_lt_iff final_support integrable_fourthSum integral_fourthSum
  measurable_perm le_maxCount final_endpoint final_den_pos from D5.S3.Topology.Measures.SphericalFourthTail

private def strictCount {d : ℕ} (t : ℝ) (y : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter (fun i => t < y i)

private theorem counted_eventually_eq {d : ℕ} (t : ℝ) (y : Fin d → ℝ) :
    ∀ᶠ u in 𝓝[>] t, counted u y = strictCount t y := by
  have h : ∀ j : Fin d, ∀ᶠ u in 𝓝[>] t, (u ≤ y j ↔ t < y j) := by
    intro j
    by_cases hj : t < y j
    · filter_upwards [Ioc_mem_nhdsGT hj] with u hu
      exact iff_of_true hu.2 hj
    · filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with u hu
      exact iff_of_false (fun hh => hj (hu.trans_le hh)) hj
  filter_upwards [Filter.eventually_all.mpr h] with u hu
  ext j
  simpa [counted, strictCount] using hu j

private theorem strictCount_le {d : ℕ} {t : ℝ} {y : Fin d → ℝ} (hy : simplex y) :
    (strictCount t y).card ≤ strictMaxCount d t := by
  classical
  let s := strictCount t y
  apply le_strictMaxCount ((Finset.card_le_card (Finset.subset_univ s)).trans_eq (by simp))
  by_cases hs : s.Nonempty
  · have hstrict : (∑ _i ∈ s, t) < ∑ i ∈ s, y i :=
      Finset.sum_lt_sum_of_nonempty hs fun i hi => (Finset.mem_filter.mp hi).2
    have hsum : (∑ i ∈ s, y i) ≤ 1 := by
      rw [← hy.2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => hy.1 i
    simpa using hstrict.trans_le hsum
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

private theorem lowerEnergy_strict {d k : ℕ} (hk : 0 < k) (hkd : k < d) {t u : ℝ}
    (ht : 1 / (d : ℝ) < t) (hu : t < u) : lowerEnergy d t k < lowerEnergy d u k := by
  rw [lowerEnergy_centered hkd, lowerEnergy_centered hkd]
  have hk' : (k : ℝ) < d := by exact_mod_cast hkd
  have hd : 0 < (d : ℝ) := (Nat.cast_nonneg k).trans_lt hk'
  have hn := (div_lt_iff₀ hd).mp ht
  have hsq : ((d : ℝ) * t - 1)^2 < ((d : ℝ) * u - 1)^2 :=
    pow_lt_pow_left₀ (by linarith [mul_lt_mul_of_pos_left hu hd]) (by linarith) (by decide)
  have hcoeff : 0 < (k : ℝ) / ((d : ℝ) * ((d : ℝ) - k)) :=
    div_pos (by exact_mod_cast hk) (mul_pos hd (sub_pos.mpr hk'))
  exact add_lt_add_right (mul_lt_mul_of_pos_left hsq hcoeff) _

private theorem initial_strict_support {d j : ℕ} {t : ℝ} {y : Fin d → ℝ}
    (hd : 0 < (d : ℝ)) (ht : 1 / (d : ℝ) < t) (hj : j + 1 < d) (hy : simplex y) :
    let k := (strictCount t y).card
    let Δ := lowerEnergy d t (j + 1) - lowerEnergy d t j
    ((k : ℝ) - j) * Δ ≤ energy y - lowerEnergy d t j ∧
    (0 < k → ((k : ℝ) - j) * Δ < energy y - lowerEnergy d t j) := by
  let k := (strictCount t y).card
  have hk : k < d := (strictCount_le hy).trans_lt (strictMaxCount_lt_dim hd ht.le)
  have hs := initial_support (t := t) hj hk
  by_cases h0 : k = 0
  · have hl : lowerEnergy d t k ≤ energy y := by
      rw [h0]
      simpa [lowerEnergy] using (energy_range hy).1
    exact ⟨hs.trans (sub_le_sub_right hl _), fun hp => (hp.ne' h0).elim⟩
  · obtain ⟨u, he, hu⟩ := ((counted_eventually_eq t y).and
      (self_mem_nhdsWithin (s := Ioi t) : ∀ᶠ u in 𝓝[>] t, u ∈ Ioi t)).exists
    have htu : t < u := hu
    have hgt := ht.trans htu
    have hl := lowerEnergy_le hgt ((maxCount_lt_iff (by exact_mod_cast hd)).2 hgt) hy
    rw [he] at hl
    have hl' := (lowerEnergy_strict (Nat.pos_of_ne_zero h0) hk ht htu).trans_le hl
    have hstrict := hs.trans_lt (sub_lt_sub_right hl' (lowerEnergy d t j))
    exact ⟨hstrict.le, fun _ => hstrict⟩

private theorem final_strict_support {d : ℕ} {t : ℝ} {y : Fin d → ℝ}
    (ht : 0 < t) (hy : simplex y) :
    let k := (strictCount t y).card
    let Δ := 2 * t - (strictMaxCount d t : ℝ) * t ^ 2
    ((k : ℝ) - 1) * Δ ≤ 1 - energy y ∧
      (energy y < 1 → ((k : ℝ) - 1) * Δ < 1 - energy y) := by
  let k := (strictCount t y).card
  let K := strictMaxCount d t
  let Δ := 2 * t - (K : ℝ) * t ^ 2
  have hK : (K : ℝ) * t < 1 := strictMaxCount_mul d t
  have hd : 0 < Δ := by dsimp [Δ]; nlinarith [mul_pos ht (sub_pos.mpr hK)]
  have he := (energy_range hy).2
  by_cases hk : k ≤ 1
  · have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
    have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk') hd.le
    exact ⟨h.trans (sub_nonneg.mpr he), fun hlt => h.trans_lt (sub_pos.mpr hlt)⟩
  · have hk' : 1 < (k : ℝ) := by exact_mod_cast (lt_of_not_ge hk)
    have hcont : ContinuousAt (fun u : ℝ => (K : ℝ) * u) t := by fun_prop
    have hnear : ∀ᶠ u in 𝓝[>] t, (K : ℝ) * u < 1 :=
      (hcont.eventually_lt continuousAt_const hK).filter_mono nhdsWithin_le_nhds
    have hright : ∀ᶠ u in 𝓝[>] t, u ∈ Ioi t := self_mem_nhdsWithin
    obtain ⟨u, hmax, hcount, hu, hKu⟩ := ((maxCount_eventually_eq_strictMaxCount d t).and
      ((counted_eventually_eq t y).and
        (hright.and hnear))).exists
    have htu : t < u := hu
    have hf := final_support (ht.trans htu) hy
    rw [hcount, hmax] at hf
    have hΔ : Δ < 2 * u - (K : ℝ) * u ^ 2 := by
      have hpos : 0 < 2 - (K : ℝ) * (u + t) := by linarith
      dsimp [Δ]
      linarith only [mul_pos (sub_pos.mpr htu) hpos, show
        (u - t) * (2 - (K : ℝ) * (u + t)) =
          (2 * u - (K : ℝ) * u ^ 2) - (2 * t - (K : ℝ) * t ^ 2) by ring]
    have hs := (mul_lt_mul_of_pos_left hΔ (sub_pos.mpr hk')).trans_le hf
    exact ⟨hs.le, fun _ => hs⟩

private theorem strict_count_integral {d : ℕ} {μ : Measure (Fin d → ℝ)}
    (hμ : SphereLaw μ) (i : Fin d) (t : ℝ) :
    Integrable (fun x => ((strictCount t (squared x)).card : ℝ)) μ ∧
    (∫ x, ((strictCount t (squared x)).card : ℝ) ∂μ) = (d : ℝ) * strictTail μ i t := by
  let := hμ.probability
  have hm (j : Fin d) : MeasurableSet {x : Fin d → ℝ | t < (x j)^2} :=
    measurableSet_lt measurable_const (by fun_prop)
  have heq (j : Fin d) : strictTail μ j t = strictTail μ i t := by
    unfold strictTail
    conv_rhs => rw [← hμ.perm (Equiv.swap i j), Measure.map_apply (measurable_perm _) (hm i)]
    simp [Set.preimage]
  have hf : (fun x => ((strictCount t (squared x)).card : ℝ)) =
      fun x => ∑ j, {z : Fin d → ℝ | t < (z j)^2}.indicator (fun _ => (1 : ℝ)) x := by
    funext x
    rw [strictCount, Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun j _ => rfl
  rw [hf]
  have hi (j : Fin d) := (integrable_const (μ := μ) (1 : ℝ)).indicator (hm j)
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  calc
    _ = ∑ j : Fin d, strictTail μ j t :=
      Finset.sum_congr rfl (fun j _ => integral_indicator_one (hm j))
    _ = _ := by simp [heq, nsmul_eq_mul]

private theorem initial_no_equality {d j : ℕ} (i : Fin d) {t c : ℝ}
    (ht : 1 / (d : ℝ) < t) (hj : j + 1 < d) (hc : lowerEnergy d t j < c)
    {μ : Measure (Fin d → ℝ)} (hμ : SphereLaw μ)
    (hm : (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c) :
    (d : ℝ) * strictTail μ i t ≠
      (j : ℝ) + (c - lowerEnergy d t j) / (lowerEnergy d t (j + 1) - lowerEnergy d t j) := by
  intro he
  let := hμ.probability
  let k (x : Fin d → ℝ) : ℝ := (strictCount t (squared x)).card
  let L := lowerEnergy d t j
  let Δ := lowerEnergy d t (j + 1) - L
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  have hΔ : 0 < Δ := sub_pos.mpr (lowerEnergy_spacing (Nat.lt_succ_self j) hj ht)
  obtain ⟨hki, hk⟩ := strict_count_integral hμ i t
  change Integrable k μ at hki
  change (∫ x, k x ∂μ) = _ at hk
  have hfi := integrable_fourthSum hμ
  have hf := (integral_fourthSum hμ i).trans hm
  have hs : ∀ᵐ x ∂μ, ((k x - j) * Δ ≤ fourthSum x - L) ∧
      (0 < (strictCount t (squared x)).card → (k x - j) * Δ < fourthSum x - L) := by
    filter_upwards [hμ.sphere] with x hx
    rw [fourthSum_eq]
    exact initial_strict_support hd ht hj ⟨fun _ => sq_nonneg _, hx⟩
  have heq : (∫ x, (k x - (j : ℝ)) * Δ ∂μ) = ∫ x, fourthSum x - L ∂μ := by
    rw [integral_mul_const, integral_sub hki (integrable_const _),
      integral_sub hfi (integrable_const _), hk, hf, he]
    simp only [integral_const, probReal_univ, one_smul]
    change ((j : ℝ) + (c - L) / Δ - j) * Δ = c - L
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hΔ.ne']
  have hae := (integral_eq_iff_of_ae_le ((hki.sub (integrable_const _)).mul_const Δ)
    (hfi.sub (integrable_const _)) (hs.mono fun _ hx => hx.1)).1 heq
  have hk0 : k =ᵐ[μ] 0 := by
    filter_upwards [hs, hae] with x hx hxe
    have hnot : ¬0 < (strictCount t (squared x)).card := fun hp => (hx.2 hp).ne hxe
    have hzero : (strictCount t (squared x)).card = 0 := Nat.eq_zero_of_not_pos hnot
    simp [k, hzero]
  have hzero : (∫ x, k x ∂μ) = 0 := by simpa using integral_congr_ae hk0
  have hpos := div_pos (sub_pos.mpr hc) hΔ
  rw [hk, he] at hzero
  linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem final_no_equality {d : ℕ} (i : Fin d) {t c : ℝ}
    (ht : 0 < t) (hc : c < 1)
    {μ : Measure (Fin d → ℝ)} (hμ : SphereLaw μ)
    (hm : (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c) :
    (d : ℝ) * strictTail μ i t ≠ 1 + (1 - c) / (2 * t - (strictMaxCount d t : ℝ) * t ^ 2) := by
  intro he
  let := hμ.probability
  let k (x : Fin d → ℝ) : ℝ := (strictCount t (squared x)).card
  let Δ := 2 * t - (strictMaxCount d t : ℝ) * t ^ 2
  have hΔ : 0 < Δ := by dsimp [Δ]; nlinarith [mul_pos ht (sub_pos.mpr (strictMaxCount_mul d t))]
  obtain ⟨hki, hk⟩ := strict_count_integral hμ i t
  change Integrable k μ at hki
  change (∫ x, k x ∂μ) = _ at hk
  have hfi := integrable_fourthSum hμ
  have hf := (integral_fourthSum hμ i).trans hm
  have hs : ∀ᵐ x ∂μ, ((k x - 1) * Δ ≤ 1 - fourthSum x) ∧
      (fourthSum x < 1 → (k x - 1) * Δ < 1 - fourthSum x) := by
    filter_upwards [hμ.sphere] with x hx
    rw [fourthSum_eq]
    exact final_strict_support ht ⟨fun _ => sq_nonneg _, hx⟩
  have heq : (∫ x, (k x - 1) * Δ ∂μ) = ∫ x, 1 - fourthSum x ∂μ := by
    rw [integral_mul_const, integral_sub hki (integrable_const _),
      integral_sub (integrable_const _) hfi, hk, hf, he]
    simp only [integral_const, probReal_univ, one_smul]
    change (1 + (1 - c) / Δ - 1) * Δ = 1 - c
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hΔ.ne']
  have hae := (integral_eq_iff_of_ae_le ((hki.sub (integrable_const _)).mul_const Δ)
    ((integrable_const _).sub hfi) (hs.mono fun _ hx => hx.1)).1 heq
  have hE : fourthSum =ᵐ[μ] fun _ => 1 := by
    filter_upwards [hs, hae, hμ.sphere] with x hx hxe hsp
    apply le_antisymm
    · rw [fourthSum_eq]
      exact (energy_range ⟨fun _ => sq_nonneg _, hsp⟩).2
    · exact le_of_not_gt (fun h => (hx.2 h).ne hxe)
  rw [integral_congr_ae hE, integral_const, probReal_univ, one_smul] at hf
  exact hc.ne hf.symm

private theorem exists_strict_witness_of_closed {d : ℕ} (i : Fin d) {t c r : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hc : c ∈ Icc (1 / (d : ℝ)) 1)
    (hr : StrictBoundary d t c r) {q : ℝ}
    (h : ∀ᶠ u in 𝓝[>] t, Boundary d u c q) (he : q = r) :
    ∃ μ : Measure (Fin d → ℝ), SphereLaw μ ∧
      (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c ∧ strictTail μ i t = r / (d : ℝ) := by
  subst q
  obtain ⟨u, hb, hu⟩ := (h.and (Ioc_mem_nhdsGT ht₁ : ∀ᶠ u in 𝓝[>] t, u ∈ Ioc t 1)).exists
  obtain ⟨a, b, w, _, _, _, hm, _, hmom, htai⟩ :=
    ((sharp_closed_tail i (ht.trans hu.1) hu.2 c).2.2 r hb).2
  let := hm.probability
  have hle := ((sharp_strict_tail i ht ht₁.le hc).2 r hr).1 ⟨orbitMix a b w, hm, hmom, rfl⟩
  exact ⟨orbitMix a b w, hm, hmom, le_antisymm hle (htai.ge.trans (tail_le_strictTail i hu.1))⟩

/-- The strict optimum is attained exactly at the moment endpoints and on the open
constant-count segment, or at the terminal threshold where the strict event is empty. -/
theorem isGreatest_strict_tail_iff {d : ℕ} (i : Fin d) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    {c r : ℝ} (hc : c ∈ Icc (1 / (d : ℝ)) 1) (hr : StrictBoundary d t c r) :
    IsGreatest {p | ∃ μ : Measure (Fin d → ℝ), SphereLaw μ ∧
        (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c ∧ strictTail μ i t = p} (r / (d : ℝ)) ↔
      t = 1 ∨ c = 1 / (d : ℝ) ∨ c = 1 ∨
        c ∈ Ioo (strictPlateauStart d t) (upperEnergy t (strictMaxCount d t)) := by
  have hbound := (sharp_strict_tail i ht ht₁ hc).2 r hr
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  constructor
  · intro h
    obtain ⟨μ, hμ, hm, he⟩ := h.1
    have he' : (d : ℝ) * strictTail μ i t = r := by rw [he, mul_div_cancel₀ _ hd.ne']
    rcases hr with ⟨ht, _⟩ | ⟨_, hcu, _⟩ | ⟨_, _, hb⟩
    · exact Or.inl ht
    · exact Or.inr (Or.inl hcu)
    rcases hb with ⟨j, hj, ht', hmem, rfl⟩ | ⟨hmem, _⟩ | ⟨_, rfl⟩
    · exact (initial_no_equality i ht'
        ((Nat.succ_le_of_lt hj).trans_lt (strictMaxCount_lt_dim hd ht'.le)) hmem.1 hμ hm he').elim
    · exact Or.inr (Or.inr (Or.inr hmem))
    · rcases hc.2.lt_or_eq with h | h
      · exact (final_no_equality i ht h hμ hm he').elim
      · exact Or.inr (Or.inr (Or.inl h))
  · intro h
    refine ⟨?_, hbound.1⟩
    rcases ht₁.lt_or_eq with hlt | rfl
    swap
    · have hr0 : r = 0 := by
        rcases hr with ⟨_, hr⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hr
        · exact (lt_irrefl _ h).elim
        · exact (lt_irrefl _ h).elim
      obtain ⟨q, hq⟩ := (sharp_closed_tail i ht le_rfl c).2.1 hc
      obtain ⟨a, b, w, _, _, _, hm, _, hmoment, _⟩ :=
        ((sharp_closed_tail i ht le_rfl c).2.2 q hq).2
      exact ⟨orbitMix a b w, hm, hmoment, by rw [strictTail_one hm i, hr0, zero_div]⟩
    rcases h with h | hc₀ | hc₁ | hplate
    · exact (hlt.ne h).elim
    · subst c
      let q : ℝ := if t < 1 / (d : ℝ) then (d : ℝ) else 0
      have hq : StrictBoundary d t (1 / (d : ℝ)) q :=
        Or.inr (Or.inl ⟨hlt, rfl, rfl⟩)
      have heq := (sharp_strict_tail i ht hlt.le hc).2 q hq
      have he : q = r := by
        have h := heq.unique hbound
        exact (div_left_inj' hd.ne').1 h
      exact exists_strict_witness_of_closed i ht hlt hc hr (uniform_boundary_eventually i hlt) he
    · subst c
      have hb : ∀ᶠ u in 𝓝[>] t, Boundary d u 1 1 := by
        filter_upwards [Ioc_mem_nhdsGT hlt] with u hu
        have hK : 1 ≤ maxCount d u := le_maxCount i.pos (by simpa using hu.2)
        have hK' : 1 ≤ (maxCount d u : ℝ) := by exact_mod_cast hK
        have hup : upperEnergy u (maxCount d u) ≤ 1 := by
          have h := mul_nonneg (sub_nonneg.mpr hK') (final_den_pos d (ht.trans hu.1)).le
          rw [← final_endpoint] at h
          exact sub_nonneg.mp h
        exact Or.inr (Or.inr ⟨⟨hup, le_rfl⟩, by simp⟩)
      have hq := continuous_strict_value i ht hlt hc (f := fun _ => 1) continuousAt_const rfl hb
      have he : (1 : ℝ) = r := (div_left_inj' hd.ne').1 (hq.unique hbound)
      exact exists_strict_witness_of_closed i ht hlt hc hr hb he
    · have hstart : 1 / (d : ℝ) ≤ strictPlateauStart d t := by
        unfold strictPlateauStart
        split
        next hs =>
          have hk : (strictMaxCount d t : ℝ) < d := by
            exact_mod_cast strictMaxCount_lt_dim hd hs.le
          rw [lowerEnergy_centered (strictMaxCount_lt_dim hd hs.le)]
          exact le_add_of_nonneg_right (mul_nonneg
            (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hd.le (sub_nonneg.mpr hk.le))) (sq_nonneg _))
        next => exact le_rfl
      let K := strictMaxCount d t
      have hq : StrictBoundary d t c (K : ℝ) :=
        Or.inr (Or.inr ⟨hlt, hstart.trans_lt hplate.1, Or.inr (Or.inl ⟨hplate, rfl⟩)⟩)
      have hqb := (sharp_strict_tail i ht hlt.le hc).2 _ hq
      have he : (K : ℝ) = r := (div_left_inj' hd.ne').1 (hqb.unique hbound)
      have hucont : ContinuousAt (fun u => upperEnergy u K) t := by
        unfold upperEnergy
        fun_prop
      have hupper : ∀ᶠ u in 𝓝[>] t, c < upperEnergy u K :=
        (continuousAt_const.eventually_lt hucont hplate.2).filter_mono nhdsWithin_le_nhds
      have hb : ∀ᶠ u in 𝓝[>] t, Boundary d u c (K : ℝ) := by
        filter_upwards [maxCount_eventually_eq_strictMaxCount d t,
          eventually_plateauStart hd hplate.1, hupper] with u hcap hm hU
        exact Or.inr (Or.inl ⟨⟨hm.le, hcap.symm ▸ hU.le⟩, hcap.symm ▸ rfl⟩)
      exact exists_strict_witness_of_closed i ht hlt hc hr hb he

end

end D5.S3.Topology.Measures.SphericalFourthStrictTail
