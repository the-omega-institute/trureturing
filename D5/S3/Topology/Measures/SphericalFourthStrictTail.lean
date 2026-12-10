/- GID: D5/S3/Topology/Measures/SphericalFourthStrictTail
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/SphericalFourthStrictTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least upper bound of strict coordinate tails at fixed fourth moment. -/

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

end

end D5.S3.Topology.Measures.SphericalFourthStrictTail
