/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedLpAnalytic
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Real power estimates for the pinned Lp witnesses. -/

import OmegaBuild.Commands
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

compile_only_with_mathlib

/-! Omega original.

# Strict transfer inequalities for finite pinned templates

The spoke mass has vanishing first derivative at zero. A positive axial
pairing with slope greater than one therefore gives a strict ratio gain.
The finite contact radius is chosen after the transfer.
-/

open Filter Set
open scoped Topology

namespace SimpleGraph.PinnedLp

noncomputable def disjointSpoke (q t : ℝ) : ℝ :=
  (1 + t ^ q) ^ (1 / q)

noncomputable def overlapSpoke (q t : ℝ) : ℝ :=
  (((1 + t) ^ q + (1 - t) ^ q) / 2) ^ (1 / q)

theorem disjointSpoke_zero (q : ℝ) : disjointSpoke q 0 = 1 := by
  by_cases hq : q = 0
  · simp [disjointSpoke, hq]
  · simp [disjointSpoke, Real.zero_rpow hq]

theorem overlapSpoke_zero (q : ℝ) : overlapSpoke q 0 = 1 := by
  norm_num [overlapSpoke]

theorem disjointSpoke_hasDerivAt {q : ℝ} (hq : 1 < q) :
    HasDerivAt (disjointSpoke q) 0 0 := by
  have ht : HasDerivAt (fun t : ℝ => t ^ q) 0 0 := by
    convert Real.hasDerivAt_rpow_const
      (x := (0 : ℝ)) (p := q) (Or.inr hq.le) using 1
    simp [Real.zero_rpow (show q - 1 ≠ 0 by linarith)]
  have hb := ht.const_add 1
  convert hb.rpow_const (p := 1 / q) (Or.inl (by
    simp [Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hq))])) using 1
  · rfl
  · simp

theorem overlapSpoke_hasDerivAt (q : ℝ) :
    HasDerivAt (overlapSpoke q) 0 0 := by
  have hp := ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const
    (p := q) (Or.inl (by norm_num))
  have hm := ((hasDerivAt_id (0 : ℝ)).const_sub 1).rpow_const
    (p := q) (Or.inl (by norm_num))
  have hb := (hp.add hm).div_const 2
  have hb' : HasDerivAt
      (fun t : ℝ => ((1 + t) ^ q + (1 - t) ^ q) / 2) 0 0 := by
    convert hb using 1 <;> simp [add_comm]
  convert hb'.rpow_const (p := 1 / q) (Or.inl (by norm_num)) using 1 <;> norm_num [overlapSpoke, one_div]
  funext t
  simp [overlapSpoke, one_div]

/-- A flat additional spoke mass is dominated by every fixed axial slope above one. -/
theorem exists_strict_transfer {A : ℝ → ℝ} {Z : ℝ}
    (hA : HasDerivAt A 0 0) (hA0 : A 0 = 1) (hZ : 1 < Z) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ A t + t < 1 + t * Z := by
  have hs := hA.tendsto_slope_zero_right
  have he := hs.eventually_lt_const (show (0 : ℝ) < Z - 1 by linarith)
  have hm : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t, ht, hlt⟩ := (hm.and he).exists
  have hlt' : (A t - 1) / t < Z - 1 := by
    simpa [hA0, smul_eq_mul, div_eq_mul_inv, mul_comm] using hlt
  have h := (div_lt_iff₀ ht.1).mp hlt'
  exact ⟨t, ht.1, ht.2, by nlinarith⟩

theorem exists_disjoint_transfer {q Z : ℝ} (hq : 1 < q) (hZ : 1 < Z) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ disjointSpoke q t + t < 1 + t * Z :=
  exists_strict_transfer (disjointSpoke_hasDerivAt hq) (disjointSpoke_zero q) hZ

theorem exists_overlap_transfer {q Z : ℝ} (hZ : 1 < Z) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ overlapSpoke q t + t < 1 + t * Z :=
  exists_strict_transfer (overlapSpoke_hasDerivAt q) (overlapSpoke_zero q) hZ

/-- The contact radius can be chosen at a finite index after fixing a strict transfer. -/
theorem exists_finite_radius {H : ℕ → ℝ} {ρ A t Z : ℝ}
    (hH : Tendsto H atTop (𝓝 ρ)) (hρ : 0 < ρ) (hA : 0 < A + t)
    (hgap : A + t < 1 + t * Z) :
    ∃ n : ℕ, ρ < H n * (1 + t * Z) / (A + t) := by
  have hlim : Tendsto (fun n => H n * (1 + t * Z) / (A + t))
      atTop (𝓝 (ρ * (1 + t * Z) / (A + t))) :=
    (hH.mul_const _).div_const _
  have hstrict : ρ < ρ * (1 + t * Z) / (A + t) := by
    apply (lt_div_iff₀ hA).mpr
    exact mul_lt_mul_of_pos_left hgap hρ
  exact (hlim.eventually_const_lt hstrict).exists

/-- A positive power deficit tends to zero along any contact size tending to infinity. -/
theorem walsh_radius_tendsto (p : ℝ) :
    Tendsto (fun r : ℕ => (2 - 2 / (r + 1 : ℝ)) ^ (1 / p))
      atTop (𝓝 ((2 : ℝ) ^ (1 / p))) := by
  have h0 : Tendsto (fun r : ℕ => 2 / (r + 1 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_add_atTop_iff_nat 1).2
      (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 2)
  simpa using (tendsto_const_nhds.sub h0).rpow_const
    (Or.inl (by norm_num : (2 : ℝ) - 0 ≠ 0))

/-- The all-real-exponent strict transfer for the overlapping contact radius. -/
theorem exists_walsh_scalar_crossing (p : ℝ) {Z : ℝ} (hZ : 1 < Z) :
    ∃ (t : ℝ) (r : ℕ), 0 < t ∧ t < 1 ∧
      (2 : ℝ) ^ (1 / p) <
        (2 - 2 / (r + 1 : ℝ)) ^ (1 / p) * (1 + t * Z) /
          (overlapSpoke (p / (p - 1)) t + t) := by
  obtain ⟨t, ht, ht1, hgap⟩ := exists_overlap_transfer
    (q := p / (p - 1)) hZ
  have hA : 0 < overlapSpoke (p / (p - 1)) t + t := by
    apply add_pos_of_nonneg_of_pos _ ht
    unfold overlapSpoke
    exact Real.rpow_nonneg (by positivity) _
  obtain ⟨r, hr⟩ := exists_finite_radius (walsh_radius_tendsto p)
    (Real.rpow_pos_of_pos (by norm_num) _) hA hgap
  exact ⟨t, r, ht, ht1, hr⟩

/-- The disjoint-block scalar crossing for every finite conjugate exponent. -/
theorem exists_disjoint_scalar_crossing {q Z ρ : ℝ} {H : ℕ → ℝ}
    (hq : 1 < q) (hZ : 1 < Z) (hρ : 0 < ρ)
    (hH : Tendsto H atTop (𝓝 ρ)) :
    ∃ (t : ℝ) (r : ℕ), 0 < t ∧ t < 1 ∧
      ρ < H r * (1 + t * Z) / (disjointSpoke q t + t) := by
  obtain ⟨t, ht, ht1, hgap⟩ := exists_disjoint_transfer hq hZ
  obtain ⟨r, hr⟩ := exists_finite_radius hH hρ
    (add_pos_of_nonneg_of_pos (by unfold disjointSpoke; positivity) ht) hgap
  exact ⟨t, r, ht, ht1, hr⟩

/-- A uniform cross-group budget throughout the upper exponent range. -/
theorem disjoint_cross_budget {p : ℝ} (hp : 2 ≤ p) :
    (7 / 10 : ℝ) ^ p + (13 / 20 : ℝ) ^ p < 1 := by
  have h1 := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 7 / 10) (by norm_num : (7 / 10 : ℝ) ≤ 1) hp
  have h2 := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 13 / 20) (by norm_num : (13 / 20 : ℝ) ≤ 1) hp
  norm_num [Real.rpow_two] at h1 h2
  linarith

/-- The displacement budget for the upper exponent range. -/
theorem disjoint_displacement_budget {p : ℝ} (hp : 2 ≤ p) :
    (17 / 25 : ℝ) ^ p + (7 / 10 : ℝ) ^ p < 1 := by
  have h1 := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 17 / 25) (by norm_num : (17 / 25 : ℝ) ≤ 1) hp
  have h2 := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 7 / 10) (by norm_num : (7 / 10 : ℝ) ≤ 1) hp
  norm_num [Real.rpow_two] at h1 h2
  linarith


noncomputable def signedPairRadius (p : ℝ) (r : ℕ) : ℝ :=
  2 / (4 * (r : ℝ) - 8 + 2 * (2 : ℝ) ^ p) ^ (1 / p) *
    (2 * (r : ℝ) - 2) ^ (1 / p)

theorem signedPairRadius_tendsto (p : ℝ) :
    Tendsto (fun n : ℕ => signedPairRadius p (n + 2)) atTop
      (𝓝 ((2 : ℝ) ^ (1 - 1 / p))) := by
  have hrat : Tendsto
      (fun n : ℕ => (2 + 2 * (n : ℝ)) / (2 * (2 : ℝ) ^ p + 4 * n))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    convert tendsto_add_mul_div_add_mul_atTop_nhds
      (2 : ℝ) (2 * (2 : ℝ) ^ p) 2 (d := 4) (by norm_num) using 1 <;> norm_num
  have hl := (hrat.rpow_const (p := 1 / p) (Or.inl (by norm_num : (1 / 2 : ℝ) ≠ 0))).const_mul 2
  have he (n : ℕ) : signedPairRadius p (n + 2) =
      2 * ((2 + 2 * (n : ℝ)) / (2 * (2 : ℝ) ^ p + 4 * n)) ^ (1 / p) := by
    have ha : 0 ≤ 2 + 2 * (n : ℝ) := by positivity
    have hb : 0 ≤ 2 * (2 : ℝ) ^ p + 4 * n := by positivity
    unfold signedPairRadius
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [show 4 * ((n : ℝ) + 2) - 8 + 2 * (2 : ℝ) ^ p =
        2 * (2 : ℝ) ^ p + 4 * n by ring,
      show 2 * ((n : ℝ) + 2) - 2 = 2 + 2 * n by ring,
      Real.div_rpow ha hb]
    ring
  have hv : (2 : ℝ) * (1 / 2 : ℝ) ^ (1 / p) = (2 : ℝ) ^ (1 - 1 / p) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
      one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  simpa only [← he, hv] using hl

/-- The strict scalar comparison occurs at a finite signed-pair list length. -/
theorem exists_signedPair_scalar_crossing (p : ℝ) {q Z : ℝ}
    (hq : 1 < q) (hZ : 1 < Z) :
    ∃ (r : ℕ) (t : ℝ), 2 ≤ r ∧ 0 < t ∧ t < 1 ∧
      (2 : ℝ) ^ (1 - 1 / p) * (disjointSpoke q t + t) <
        signedPairRadius p r * (1 + t * Z) := by
  obtain ⟨t, ht, ht1, hgap⟩ := exists_disjoint_transfer hq hZ
  have hA : 0 < disjointSpoke q t + t :=
    add_pos_of_nonneg_of_pos (by unfold disjointSpoke; positivity) ht
  obtain ⟨n, hn⟩ := exists_finite_radius (signedPairRadius_tendsto p)
    (Real.rpow_pos_of_pos (by norm_num) _) hA hgap
  exact ⟨n + 2, t, by omega, ht, ht1, (lt_div_iff₀ hA).mp hn⟩

/-- Convex interpolation of the overlapping-list cross-group budget. -/
theorem overlap_cross_budget {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    ((13 / 20 : ℝ) ^ p + (57 / 100 : ℝ) ^ p +
      ((61 / 50 : ℝ) ^ p + (2 / 25 : ℝ) ^ p) / 2) / 2 < 1 := by
  let F : ℝ → ℝ := fun e =>
    ((13 / 20 : ℝ) ^ e + (57 / 100 : ℝ) ^ e +
      ((61 / 50 : ℝ) ^ e + (2 / 25 : ℝ) ^ e) / 2) / 2
  have h1 := convexOn_rpow_left (by norm_num : (0 : ℝ) < 13 / 20)
  have h2 := convexOn_rpow_left (by norm_num : (0 : ℝ) < 57 / 100)
  have h3 := convexOn_rpow_left (by norm_num : (0 : ℝ) < 61 / 50)
  have h4 := convexOn_rpow_left (by norm_num : (0 : ℝ) < 2 / 25)
  have h34 := ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 1 / 2) (h3.add h4)
  have hc := ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 1 / 2) ((h1.add h2).add h34)
  have hc' : ConvexOn ℝ Set.univ F := by
    simpa [F, smul_eq_mul, div_eq_mul_inv, mul_comm] using hc
  have h := hc'.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (2 : ℝ))
    (show 0 ≤ 2 - p by linarith) (show 0 ≤ p - 1 by linarith)
    (show (2 - p) + (p - 1) = 1 by ring)
  have he : (2 - p) • (1 : ℝ) + (p - 1) • (2 : ℝ) = p := by
    simp only [smul_eq_mul]; ring
  rw [he] at h
  norm_num [F, Real.rpow_two, smul_eq_mul] at h
  unfold F at *
  linarith

theorem overlap_displacement_budget {p : ℝ} (hp : 0 < p) :
    (43 / 50 : ℝ) ^ p < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) hp



theorem upper_jung_exponent {p q : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q) :
    1 / min p q = 1 - 1 / p := by
  have hq : q ≤ p := by
    rw [hpq.conjugate_eq]
    apply (div_le_iff₀ hpq.sub_one_pos).mpr
    nlinarith [hpq.pos]
  rw [min_eq_right hq]
  have hh := hpq.one_div_add_one_div
  simp only [one_div] at hh ⊢
  linarith

end SimpleGraph.PinnedLp
