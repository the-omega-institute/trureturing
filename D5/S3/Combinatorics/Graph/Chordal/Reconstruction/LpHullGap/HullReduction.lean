/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/HullReduction
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Convex separation and Helly reduction for hull centers. -/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Reduction to weighted finite configurations -/

namespace SimpleGraph.LpHullGap

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem convex_cost (v : E) {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun x : E => ‖v - x‖ ^ p) := by
  have h := convexOn_dist v (convex_univ : Convex ℝ (univ : Set E))
  have hmono : MonotoneOn (fun t : ℝ => t ^ p) (Ici 0) :=
    fun a ha b _ hab => Real.rpow_le_rpow ha hab (by linarith)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hdist := h.2 (mem_univ x) (mem_univ y) ha hb hab
  have hsum : 0 ≤ a * dist x v + b * dist y v :=
    add_nonneg (mul_nonneg ha dist_nonneg) (mul_nonneg hb dist_nonneg)
  have hpower := (convexOn_rpow hp).2
    (show dist x v ∈ Ici (0 : ℝ) from dist_nonneg)
    (show dist y v ∈ Ici (0 : ℝ) from dist_nonneg) ha hb hab
  have he := (hmono (show dist (a • x + b • y) v ∈ Ici (0 : ℝ) from dist_nonneg)
    (show a * dist x v + b * dist y v ∈ Ici (0 : ℝ) from hsum) hdist).trans hpower
  simpa only [dist_eq_norm, norm_sub_rev] using he

/-- If every probability law has powered cost at its barycenter at most `R`,
one point of the hull has powered distance at most `R` to every site. -/
theorem exists_hull_center_of_weighted_cost (v : ι → E) {p R : ℝ} (hp : 1 ≤ p)
    (hcost : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∑ i, w i * ‖v i - ∑ j, w j • v j‖ ^ p ≤ R) :
    ∃ c ∈ convexHull ℝ (range v), ∀ i, ‖v i - c‖ ^ p ≤ R := by
  classical
  let K := convexHull ℝ (range v)
  have hK : Convex ℝ K := convex_convexHull ℝ _
  letI : CompactSpace K := isCompact_iff_compactSpace.mp ((finite_range v).isCompact_convexHull ℝ)
  let cost (c : E) (i : ι) := ‖v i - c‖ ^ p
  let C : Set (ι → ℝ) := {z | ∃ c ∈ K, ∀ i, cost c i ≤ z i}
  have continuous_cost (i : ι) : Continuous (fun c : E => cost c i) :=
    (Real.continuous_rpow_const (show 0 ≤ p by linarith)).comp
      ((continuous_const.sub continuous_id).norm)
  have hClosed : IsClosed C := by
    let T : Set (K × (ι → ℝ)) := ⋂ i, {s | cost s.1 i ≤ s.2 i}
    have hT : IsClosed T := isClosed_iInter fun i =>
      isClosed_le ((continuous_cost i).comp (continuous_subtype_val.comp continuous_fst))
        ((continuous_apply i).comp continuous_snd)
    have he : Prod.snd '' T = C := by
      ext z
      constructor
      · rintro ⟨⟨c, q⟩, hq, rfl⟩
        exact ⟨c, c.property, fun i => mem_iInter.mp hq i⟩
      · rintro ⟨c, hc, hz⟩
        exact ⟨(⟨c, hc⟩, z), mem_iInter.mpr hz, rfl⟩
    exact he ▸ isClosedMap_snd_of_compactSpace T hT
  have hConvex : Convex ℝ C := by
    intro x ⟨u, hu, hux⟩ y ⟨v', hv, hvy⟩ a b ha hb hab
    refine ⟨a • u + b • v', hK hu hv ha hb hab, fun i => ?_⟩
    exact ((convex_cost (v i) hp).2 (mem_univ u) (mem_univ v') ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hux i) ha)
        (mul_le_mul_of_nonneg_left (hvy i) hb))
  by_contra h
  let threshold : ι → ℝ := fun _ => R
  have hn : threshold ∉ C := h
  obtain ⟨L, t, hLt, ht⟩ := geometric_hahn_banach_point_closed hConvex hClosed hn
  let a (i : ι) := L (Pi.single i 1)
  have hExpand (z : ι → ℝ) : L z = ∑ i, a i * z i := by
    have he : (∑ i, z i • Pi.single (M := fun _ : ι => ℝ) i 1) = z := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      L z = L (∑ i, z i • Pi.single (M := fun _ : ι => ℝ) i 1) := congrArg L he.symm
      _ = _ := by simp [a, mul_comm]
  let u := v (Classical.choice (inferInstance : Nonempty ι))
  have hu : u ∈ K := subset_convexHull ℝ _ (mem_range_self _)
  have hbase : cost u ∈ C := ⟨u, hu, fun _ => le_rfl⟩
  have ha (i : ι) : 0 ≤ a i := by
    by_contra! hi
    let s := (L (cost u) - t) / -a i
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr (ht _ hbase).le) (neg_nonneg.mpr hi.le)
    have hz : cost u + s • Pi.single i 1 ∈ C := by
      refine ⟨u, hu, fun j => ?_⟩
      change cost u j ≤ cost u j + s * Pi.single (M := fun _ : ι => ℝ) i 1 j
      exact le_add_of_nonneg_right (mul_nonneg hs (by simp [Pi.single_apply]; split <;> norm_num))
    have he : s * a i = t - L (cost u) := by
      dsimp [s]
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hi.ne]
      ring
    have hcontra := ht _ hz
    simp only [map_add, map_smul, smul_eq_mul] at hcontra
    change t < L (cost u) + s * a i at hcontra
    linarith only [he, hcontra]
  let total := ∑ i, a i
  have htotal : 0 < total := by
    by_contra! htot
    have hzero (i : ι) : a i = 0 := le_antisymm
      ((Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)).trans htot) (ha i)
    have he (z : ι → ℝ) : L z = 0 := by simp [hExpand, hzero]
    linarith only [hLt, ht _ hbase, he threshold, he (cost u)]
  let w (i : ι) := a i / total
  have hw (i : ι) : 0 ≤ w i := div_nonneg (ha i) htotal.le
  have hsum : ∑ i, w i = 1 := by
    change (∑ i, a i / total) = 1
    rw [← Finset.sum_div, div_self htotal.ne']
  let center := ∑ j, w j • v j
  have hmem : center ∈ K :=
    hK.sum_mem (fun i _ => hw i) hsum (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
  have hcenter : cost center ∈ C := ⟨center, hmem, fun _ => le_rfl⟩
  have hbound : L (cost center) ≤ L threshold := by
    have hsumCost := hcost w hw hsum
    change (∑ i, w i * cost center i) ≤ R at hsumCost
    have hnorm : (∑ i, w i * cost center i) = L (cost center) / total := by
      rw [hExpand, Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by dsimp [w]; ring)
    rw [hnorm, div_le_iff₀ htotal] at hsumCost
    simpa [hExpand threshold, threshold, ← Finset.sum_mul, total, mul_comm R] using hsumCost
  exact (not_lt_of_ge hbound) (hLt.trans (ht _ hcenter))

variable [FiniteDimensional ℝ E]

/-- A powered-radius estimate for clouds with at most dimension plus one sites
extends to arbitrary nonempty finite clouds of the same diameter. -/
theorem exists_hull_center_of_small_cloud (s : Finset E) (hs : s.Nonempty)
    {p R D : ℝ} (hp : 1 ≤ p)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ D)
    (hsmall : ∀ t : Finset E, t.Nonempty → t.card ≤ Module.finrank ℝ E + 1 →
      (∀ x ∈ t, ∀ y ∈ t, ‖x - y‖ ≤ D) →
      ∃ c ∈ convexHull ℝ (t : Set E), ∀ y ∈ t, ‖y - c‖ ^ p ≤ R) :
    ∃ c ∈ convexHull ℝ (s : Set E), ∀ y ∈ s, ‖y - c‖ ^ p ≤ R := by
  classical
  let K := convexHull ℝ (s : Set E)
  let F (y : E) : Set E := K ∩ {c | ‖y - c‖ ^ p ≤ R}
  have hConv (y : E) : Convex ℝ (F y) := by
    exact (convex_convexHull ℝ _).inter (by simpa using (convex_cost y hp).convex_le R)
  obtain ⟨c, hc⟩ := Convex.helly_theorem' (s := s) (𝕜 := ℝ) (fun y _ => hConv y) (by
    intro t ht hcard
    by_cases ht' : t.Nonempty
    · obtain ⟨c, hc, hfit⟩ := hsmall t ht' hcard (fun x hx y hy => hdiam x (ht hx) y (ht hy))
      refine ⟨c, mem_iInter.mpr fun y => mem_iInter.mpr fun hy => ⟨?_, hfit y hy⟩⟩
      exact convexHull_mono (show (t : Set E) ⊆ s from ht) hc
    · have he := Finset.not_nonempty_iff_eq_empty.mp ht'
      exact ⟨0, by simp [he]⟩)
  have h (y : E) (hy : y ∈ s) : c ∈ F y := mem_iInter.mp (mem_iInter.mp hc y) hy
  obtain ⟨y, hy⟩ := hs
  exact ⟨c, (h y hy).1, fun z hz => (h z hz).2⟩

end SimpleGraph.LpHullGap
