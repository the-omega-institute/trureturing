/- GID: D5/S3/Geometry/Distances/KhandhawitEighthPower/SphereRigidity
   generality: G
   mirror-B: D5/B/S3/Geometry/Distances/KhandhawitEighthPower/SphereRigidity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Original-sphere eighth-power count and equality rigidity through degree-four zonal moments. -/

import D5.S3.Geometry.Distances.KhandhawitEighthPower.HarmonicExtraction

namespace D5.S3.Geometry.Distances.KhandhawitEighthPower.SphereRigidity

open ScalarKernel Pairing HarmonicExtraction

open scoped BigOperators RealInnerProductSpace

/-- Khandhawit, arXiv:2612.17520v1, Conjecture 4.3 at `p = 4`, through the
four unweighted zonal identities. The filter counts indices with multiplicity. -/
theorem eighth_power_sphere_rigidity {d N : ℕ} (hd : 2 ≤ d)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (center : EuclideanSpace ℝ (Fin d))
    {radius : ℝ} (hRadius : 0 < radius)
    (hconst : ∃ k : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x - center‖ = radius →
      (∑ i, ‖x - a i‖ ^ 8) = k)
    (hoff : ∃ i, a i ≠ center) :
    (d : ℝ) * ((d : ℝ) + 3) / 2 ≤
        ((Finset.univ.filter (fun i => a i ≠ center)).card : ℝ) ∧
      ((N : ℝ) = (d : ℝ) * ((d : ℝ) + 3) / 2 →
        ∃ R > 0, ∃ ξ : Fin N → EuclideanSpace ℝ (Fin d),
          (∀ i, ‖a i - center‖ = R) ∧ (∀ i, ‖ξ i‖ = 1) ∧
          (∀ i, a i - center = R • ξ i) ∧ Function.Injective ξ ∧
          ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
            UnweightedZonalMoments (d : ℝ) Finset.univ (fun i => ⟪ξ i, x⟫)) := by
  classical
  obtain ⟨k, hk⟩ := hconst
  have hdPos : 0 < d := by omega
  obtain ⟨ξ, hunit, hpolar, hrows⟩ :=
    HarmonicExtraction.sphere_zonal_rows hdPos a center hRadius k hk
  let S := Finset.univ.filter (fun i => a i ≠ center)
  let r (i : Fin N) := ‖a i - center‖ / radius
  have hne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hoff
    exact ⟨i, by simp [S, hi]⟩
  have hr (i : Fin N) (hi : i ∈ S) : 0 < r i := by
    have hneCenter : a i ≠ center := (Finset.mem_filter.mp hi).2
    exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hneCenter)) hRadius
  have restrict (w : ℝ → ℝ) (g : Fin N → ℝ) (hw : w 0 = 0) :
      (∑ i ∈ S, w (r i) * g i) = ∑ i, w (r i) * g i := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    have hcenter : a i = center := by simpa [S] using hi
    simp [r, hcenter, hw]
  have hmoments (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) :
      WeightedZonalMoments (d : ℝ) S r (fun i => ⟪ξ i, x⟫) := by
    unfold WeightedZonalMoments
    rw [restrict (f1 (d : ℝ)) _ (by simp [f1]), restrict (f2 (d : ℝ)) _ (by simp [f2]),
      restrict f3 _ (by simp [f3]), restrict f4 _ (by simp [f4])]
    have h := hrows x hx
    unfold WeightedZonalMoments at h
    simpa only [real_inner_comm x] using h
  obtain ⟨hbound, hrigidity⟩ :=
    euclidean_cardinality_rigidity hd hne hr (fun i _ => hunit i) hmoments
  refine ⟨hbound, ?_⟩
  intro hN
  have hcardLe : S.card ≤ N := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  have hcard : (S.card : ℝ) = (N : ℝ) :=
    le_antisymm (by exact_mod_cast hcardLe) (hN.le.trans hbound)
  have hAll : S = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
    simpa using (show N ≤ S.card by exact_mod_cast hcard.ge)
  obtain ⟨⟨s, hs, hcommon⟩, hinjective, hunweighted⟩ := hrigidity (hcard.trans hN)
  rw [hAll] at hcommon hinjective hunweighted
  have hphysical (i : Fin N) : ‖a i - center‖ = s * radius :=
    (div_eq_iff hRadius.ne').mp (hcommon i (Finset.mem_univ i))
  refine ⟨s * radius, mul_pos hs hRadius, ξ, hphysical, hunit, ?_, ?_, hunweighted⟩
  · intro i
    rw [← hphysical i]
    exact hpolar i
  · intro i j hij
    exact hinjective (Finset.mem_univ i) (Finset.mem_univ j) hij


end D5.S3.Geometry.Distances.KhandhawitEighthPower.SphereRigidity
