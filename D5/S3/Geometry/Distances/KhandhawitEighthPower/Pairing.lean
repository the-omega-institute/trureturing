/- GID: D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing
   generality: G
   mirror-B: D5/B/S3/Geometry/Distances/KhandhawitEighthPower/Pairing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted zonal rows imply the sharp count and common-radius rigidity. -/

import D5.S3.Geometry.Distances.KhandhawitEighthPower.ScalarKernel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The eighth-power pair identity and rigidity

Khandhawit, arXiv:2612.17520v1, §§1.1–1.3, with the weighted degree equations
of §1.2 as hypotheses. The finset indexes off-center points with multiplicity.
-/

namespace D5.S3.Geometry.Distances.KhandhawitEighthPower.Pairing

open ScalarKernel

open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {ι : Type*}

/-- The four equations of §1.2 at one test direction with cosines `v i`. -/
def WeightedZonalMoments (d : ℝ) (S : Finset ι) (r v : ι → ℝ) : Prop :=
  (∑ i ∈ S, f1 d (r i) * H1 (v i)) = 0 ∧
  (∑ i ∈ S, f2 d (r i) * H2 d (v i)) = 0 ∧
  (∑ i ∈ S, f3 (r i) * H3 d (v i)) = 0 ∧
  (∑ i ∈ S, f4 (r i) * H4 d (v i)) = 0

def UnweightedZonalMoments (d : ℝ) (S : Finset ι) (v : ι → ℝ) : Prop :=
  (∑ i ∈ S, H1 (v i)) = 0 ∧
  (∑ i ∈ S, H2 d (v i)) = 0 ∧
  (∑ i ∈ S, H3 d (v i)) = 0 ∧
  (∑ i ∈ S, H4 d (v i)) = 0

private theorem weights_pos {d r : ℝ} (hd : 2 ≤ d) (hr : 0 < r) :
    0 < f1 d r ∧ 0 < f2 d r ∧ 0 < f3 r ∧ 0 < f4 r := by
  have hd0 : 0 < d := by linarith
  have ht : 0 < tau r := zero_lt_one.trans_le (tau_ge_one hr)
  unfold f1 f2 f3 f4 G1 G2 G3 G4
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem unweight_zonal_moments {d R : ℝ} {S : Finset ι} {r v : ι → ℝ}
    (h : WeightedZonalMoments d S r v) (hd : 2 ≤ d) (hR : 0 < R)
    (hr : ∀ i ∈ S, r i = R) : UnweightedZonalMoments d S v := by
  have cancel {w g : ι → ℝ} {c : ℝ} (hc : 0 < c) (hw : ∀ i ∈ S, w i = c)
      (hs : (∑ i ∈ S, w i * g i) = 0) : (∑ i ∈ S, g i) = 0 := by
    have he : (∑ i ∈ S, w i * g i) = ∑ i ∈ S, c * g i :=
      Finset.sum_congr rfl fun i hi => by rw [hw i hi]
    rw [he, ← Finset.mul_sum] at hs
    exact (mul_eq_zero.mp hs).resolve_left hc.ne'
  obtain ⟨hf1, hf2, hf3, hf4⟩ := weights_pos hd hR
  exact ⟨cancel hf1 (fun i hi => by rw [hr i hi]) h.1,
    cancel hf2 (fun i hi => by rw [hr i hi]) h.2.1,
    cancel hf3 (fun i hi => by rw [hr i hi]) h.2.2.1,
    cancel hf4 (fun i hi => by rw [hr i hi]) h.2.2.2⟩

theorem sum_rowKernel {d s : ℝ} {S : Finset ι} {r v : ι → ℝ}
    (h : WeightedZonalMoments d S r v) :
    (∑ i ∈ S, rowKernel d (r i) s (v i)) = (S.card : ℝ) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  have scale (b w s h : ℝ) : b * (w / s) * h = (b / s) * (w * h) := by
    simp only [div_eq_mul_inv]
    ring
  simp [rowKernel, scale, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3, h4]

theorem rowKernel_diagonal {d r : ℝ} (hd : 2 ≤ d) (hr : 0 < r) :
    rowKernel d r r 1 = angularKernel d 1 := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := weights_pos hd hr
  rw [angular_expansion hd]
  simp [rowKernel, hf1.ne', hf2.ne', hf3.ne', hf4.ne']

variable [LinearOrder ι]

/-- One representative of each off-diagonal unordered pair. -/
def increasingPairs (S : Finset ι) : Finset (ι × ι) :=
  S.offDiag.filter fun p => p.1 < p.2

private theorem mem_increasingPairs {S : Finset ι} {i j : ι} :
    (i, j) ∈ increasingPairs S ↔ i ∈ S ∧ j ∈ S ∧ i < j := by
  simp only [increasingPairs, Finset.mem_filter, Finset.mem_offDiag]
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, h.2.2.ne⟩, h.2.2⟩⟩

private theorem sum_product_eq_diag_add_pairs {A : Type*} [AddCommMonoid A]
    (S : Finset ι) (F : ι × ι → A) :
    (∑ p ∈ S ×ˢ S, F p) =
      (∑ i ∈ S, F (i, i)) + ∑ p ∈ increasingPairs S, (F p + F p.swap) := by
  have reversePairs :
      (∑ p ∈ S.offDiag.filter (fun p => ¬ p.1 < p.2), F p) =
        ∑ p ∈ increasingPairs S, F p.swap := by
    refine Finset.sum_equiv (Equiv.prodComm ι ι) ?_ (fun _ _ => rfl)
    rintro ⟨i, j⟩
    change (i, j) ∈ S.offDiag.filter (fun p => ¬ p.1 < p.2) ↔ (j, i) ∈ increasingPairs S
    rw [mem_increasingPairs, Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨fun ⟨⟨hi, hj, hij⟩, hn⟩ => ⟨hj, hi, lt_of_le_of_ne (le_of_not_gt hn) hij.symm⟩,
      fun ⟨hj, hi, hji⟩ => ⟨⟨hi, hj, hji.ne'⟩, not_lt_of_gt hji⟩⟩
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag S),
    ← Finset.sum_filter_add_sum_filter_not S.offDiag (fun p => p.1 < p.2) F,
    reversePairs, Finset.sum_add_distrib, Finset.diag, Finset.sum_map]
  rfl

/-- Equation (4). Its algebra only needs positive radii, symmetry, diagonal ones
and the four weighted equations at every row. -/
theorem pair_identity {d : ℝ} {S : Finset ι} {r : ι → ℝ} {u : ι → ι → ℝ}
    (hd : 2 ≤ d) (hr : ∀ i ∈ S, 0 < r i)
    (hsym : ∀ i ∈ S, ∀ j ∈ S, u i j = u j i) (hdiag : ∀ i ∈ S, u i i = 1)
    (hrows : ∀ j ∈ S, WeightedZonalMoments d S r (fun i => u i j)) :
    (∑ p ∈ increasingPairs S, W4 d (r p.1) (r p.2) (u p.1 p.2)) =
      ((S.card : ℝ) - angularKernel d 1) * ∑ j ∈ S, r j ^ 8 := by
  let F : ι × ι → ℝ := fun p => r p.2 ^ 8 * rowKernel d (r p.1) (r p.2) (u p.1 p.2)
  have total : (∑ p ∈ S ×ˢ S, F p) = (∑ j ∈ S, r j ^ 8) * (S.card : ℝ) := by
    rw [Finset.sum_product_right]
    calc
      _ = ∑ j ∈ S, r j ^ 8 * (S.card : ℝ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [F, ← Finset.mul_sum, sum_rowKernel (hrows j hj)]
      _ = _ := (Finset.sum_mul ..).symm
  have diagonal : (∑ i ∈ S, F (i, i)) = (∑ i ∈ S, r i ^ 8) * angularKernel d 1 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [F, hdiag i hi, rowKernel_diagonal hd (hr i hi)]
  have pairs :
      (∑ p ∈ increasingPairs S, (F p + F p.swap)) =
        ∑ p ∈ increasingPairs S, W4 d (r p.1) (r p.2) (u p.1 p.2) := by
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ hp
    obtain ⟨hi, hj, _⟩ := mem_increasingPairs.mp hp
    simp only [F, Prod.swap_prod_mk, W4, ← hsym i hi j hj]
  rw [sum_product_eq_diag_add_pairs, diagonal, pairs] at total
  rw [sub_mul, mul_comm (S.card : ℝ), mul_comm (angularKernel d 1)]
  linarith only [total]

private theorem pair_nonneg {d : ℝ} {S : Finset ι} {r : ι → ℝ} {u : ι → ι → ℝ}
    (hd : 2 ≤ d) (hr : ∀ i ∈ S, 0 < r i)
    (hu : ∀ i ∈ S, ∀ j ∈ S, u i j ∈ Set.Icc (-1 : ℝ) 1)
    (p : ι × ι) (hp : p ∈ increasingPairs S) :
    0 ≤ W4 d (r p.1) (r p.2) (u p.1 p.2) := by
  obtain ⟨hi, hj, _⟩ := mem_increasingPairs.mp hp
  exact W4_nonneg hd (hr _ hi) (hr _ hj) (hu _ hi _ hj).1 (hu _ hi _ hj).2

theorem cardinality_bound {d : ℝ} {S : Finset ι} {r : ι → ℝ} {u : ι → ι → ℝ}
    (hd : 2 ≤ d) (hne : S.Nonempty) (hr : ∀ i ∈ S, 0 < r i)
    (hu : ∀ i ∈ S, ∀ j ∈ S, u i j ∈ Set.Icc (-1 : ℝ) 1)
    (hsym : ∀ i ∈ S, ∀ j ∈ S, u i j = u j i) (hdiag : ∀ i ∈ S, u i i = 1)
    (hrows : ∀ j ∈ S, WeightedZonalMoments d S r (fun i => u i j)) :
    d * (d + 3) / 2 ≤ (S.card : ℝ) := by
  have hsum : 0 < (∑ j ∈ S, r j ^ 8) :=
    Finset.sum_pos (fun j hj => pow_pos (hr j hj) _) hne
  have h : 0 ≤ ∑ p ∈ increasingPairs S, W4 d (r p.1) (r p.2) (u p.1 p.2) :=
    Finset.sum_nonneg (pair_nonneg hd hr hu)
  rw [pair_identity hd hr hsym hdiag hrows, angular_diagonal hd] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h hsum)

/-- Zero contributions have equal radii and a zero of the angular polynomial. -/
theorem W4_eq_zero_iff {d r s u : ℝ} (hd : 2 ≤ d) (hr : 0 < r) (hs : 0 < s)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    W4 d r s u = 0 ↔ r = s ∧ angularKernel d u = 0 := by
  constructor
  · intro h
    have he : r = s := by
      by_contra hne
      exact (W4_pos_of_ne hd hr hs hne hu.1 hu.2).ne' h
    subst s
    rw [W4_self hd hr, mul_eq_zero] at h
    exact ⟨rfl, h.resolve_left (show 2 * r ^ 8 ≠ 0 by positivity)⟩
  · rintro ⟨rfl, h⟩
    simp [W4_self hd hr, h]

/-- Equality in the bound gives a common positive radius, the angular zeros,
the obstruction to repeated directions, and all four unweighted row equations. -/
theorem equality_rigidity {d : ℝ} {S : Finset ι} {r : ι → ℝ} {u : ι → ι → ℝ}
    (hd : 2 ≤ d) (hne : S.Nonempty) (hr : ∀ i ∈ S, 0 < r i)
    (hu : ∀ i ∈ S, ∀ j ∈ S, u i j ∈ Set.Icc (-1 : ℝ) 1)
    (hsym : ∀ i ∈ S, ∀ j ∈ S, u i j = u j i) (hdiag : ∀ i ∈ S, u i i = 1)
    (hrows : ∀ j ∈ S, WeightedZonalMoments d S r (fun i => u i j))
    (heq : (S.card : ℝ) = d * (d + 3) / 2) :
    (∃ R > 0, ∀ i ∈ S, r i = R) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → angularKernel d (u i j) = 0 ∧ u i j ≠ 1) ∧
    (∀ j ∈ S, UnweightedZonalMoments d S (fun i => u i j)) := by
  have total := pair_identity hd hr hsym hdiag hrows
  rw [angular_diagonal hd, heq, sub_self, zero_mul] at total
  have each := (Finset.sum_eq_zero_iff_of_nonneg (pair_nonneg hd hr hu)).mp total
  have ordered {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) :
      r i = r j ∧ angularKernel d (u i j) = 0 :=
    (W4_eq_zero_iff hd (hr i hi) (hr j hj) (hu i hi j hj)).mp
      (each (i, j) (mem_increasingPairs.mpr ⟨hi, hj, hij⟩))
  have offDiag {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
      r i = r j ∧ angularKernel d (u i j) = 0 := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ordered hi hj hlt
    · rw [hsym i hi j hj, eq_comm (a := r i)]
      exact ordered hj hi hgt
  obtain ⟨k, hk⟩ := hne
  have common (i : ι) (hi : i ∈ S) : r i = r k := by
    by_cases h : i = k
    · rw [h]
    · exact (offDiag hi hk h).1
  refine ⟨⟨r k, hr k hk, common⟩, ?_, fun j hj => unweight_zonal_moments (hrows j hj) hd (hr k hk) common⟩
  intro i hi j hj hij
  have hzero := (offDiag hi hj hij).2
  refine ⟨hzero, ?_⟩
  intro hone
  rw [hone, angular_diagonal hd] at hzero
  have hd0 : 0 < d := by linarith
  exact (show d * (d + 3) / 2 ≠ 0 by positivity) hzero

/-- Apply the bridge to unit directions with the pointwise weighted equations of §1.2. -/
theorem euclidean_cardinality_rigidity {d : ℕ} {S : Finset ι} {r : ι → ℝ}
    {ξ : ι → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hne : S.Nonempty) (hr : ∀ i ∈ S, 0 < r i)
    (hunit : ∀ i ∈ S, ‖ξ i‖ = 1)
    (hmoments : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
      WeightedZonalMoments (d : ℝ) S r (fun i => ⟪ξ i, x⟫)) :
    (d : ℝ) * ((d : ℝ) + 3) / 2 ≤ (S.card : ℝ) ∧
    ((S.card : ℝ) = (d : ℝ) * ((d : ℝ) + 3) / 2 →
      (∃ R > 0, ∀ i ∈ S, r i = R) ∧ Set.InjOn ξ (S : Set ι) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
        UnweightedZonalMoments (d : ℝ) S (fun i => ⟪ξ i, x⟫))) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let u (i j : ι) := ⟪ξ i, ξ j⟫
  have hu (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) : u i j ∈ Set.Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    simpa only [u, hunit i hi, hunit j hj, mul_one] using abs_real_inner_le_norm (ξ i) (ξ j)
  have hsym (i : ι) (_ : i ∈ S) (j : ι) (_ : j ∈ S) : u i j = u j i :=
    real_inner_comm _ _
  have hdiag (i : ι) (hi : i ∈ S) : u i i = 1 := by
    simp [u, hunit i hi]
  have hrows (j : ι) (hj : j ∈ S) := hmoments (ξ j) (hunit j hj)
  refine ⟨cardinality_bound hd' hne hr hu hsym hdiag hrows, ?_⟩
  intro heq
  obtain ⟨⟨R, hR, hcommon⟩, hoff, _⟩ := equality_rigidity hd' hne hr hu hsym hdiag hrows heq
  refine ⟨⟨R, hR, hcommon⟩, ?_, fun x hx => unweight_zonal_moments (hmoments x hx) hd' hR hcommon⟩
  intro i hi j hj he
  by_contra hij
  apply (hoff i hi j hj hij).2
  change ⟪ξ i, ξ j⟫ = 1
  rw [← he]
  exact hdiag i hi


end

end D5.S3.Geometry.Distances.KhandhawitEighthPower.Pairing
