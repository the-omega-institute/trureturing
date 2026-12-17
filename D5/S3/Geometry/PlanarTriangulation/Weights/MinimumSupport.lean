/- GID: D5/S3/Geometry/PlanarTriangulation/Weights/MinimumSupport
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal minimum support lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Weights.LiftedSupports

namespace D5.S3.Geometry.PlanarTriangulation

open Finset

/-- Four lifted vertices have no nonzero relation preserving total weight,
    planar position and height. -/
def GeneralHeights {ι : Type*} [Fintype ι] (p : ι → Point) (h : ι → ℝ) : Prop :=
  ∀ S : Finset ι, S.card = 4 →
    AffineIndependent ℝ (fun i : S => liftedPoint p h i)

theorem support_card_at_most_three {ι : Type*} [Fintype ι] (p : ι → Point)
    (h : ι → ℝ) (hg : GeneralHeights p h) {x : Point} {w : ι → ℝ}
    (hw : represents p x w)
    (hmin : ∀ u, represents p x u → (∑ i, w i * h i) ≤ (∑ i, u i * h i)) :
    ((univ : Finset ι).filter (fun i => 0 < w i)).card ≤ 3 := by
  classical
  let P := (univ : Finset ι).filter (fun i => 0 < w i)
  by_contra! hn
  change 3 < P.card at hn
  obtain ⟨S, hs, hc⟩ := exists_subset_card_eq (by omega : 4 ≤ P.card)
  have hpos (i : ι) (hi : i ∈ S) : 0 < w i := (mem_filter.mp (hs hi)).2
  have ind : AffineIndependent ℝ (fun i : S => p i) := by
    apply affineIndependent_iff.mpr
    intro T a aSum aPos j hj
    let d (i : ι) := if hi : i ∈ S then
      if (⟨i, hi⟩ : S) ∈ T then a ⟨i, hi⟩ else 0 else 0
    let e : S ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
    let U := T.map e
    have hd (i : S) (hi : i ∈ T) : d i = a i := by simp [d,i.property,hi]
    have hzero (i : ι) (hi : i ∉ U) : d i = 0 := by
      unfold d
      split
      · rename_i hs'
        rw [ite_eq_right (fun ht => hi (mem_map.mpr ⟨⟨i, hs'⟩, ht, rfl⟩))]
      · rfl
    have eqsum {M : Type} [AddCommMonoid M] (f : ι → M)
        (hf : ∀ i, d i = 0 → f i = 0) : (∑ i, f i) = ∑ i ∈ T, f (e i) := by
      rw [← sum_map]
      exact (sum_subset (subset_univ U) (fun i _ hi => hf i (hzero i hi))).symm
    have dSum : (∑ i, d i) = 0 := by
      rw [eqsum d (fun _ h => h)]
      exact (sum_congr rfl hd).trans aSum
    have dPos : (∑ i, d i • p i) = 0 := by
      rw [eqsum (fun i => d i • p i) (fun i hi => by rw [hi, zero_smul])]
      refine (sum_congr rfl (fun i hi => ?_)).trans aPos
      change d i • p i = a i • p i
      rw [hd i hi]
    have dSupport (i : ι) (hi : w i = 0) : d i = 0 := by
      apply hzero i
      rintro hu
      obtain ⟨i,_,rfl⟩ := mem_map.mp hu
      exact (hpos i i.property).ne' hi
    have dHeight := height_null_of_internal_direction p h hw hmin d dSupport dSum dPos
    have hHei : (∑ i ∈ T, a i * h i) = 0 := by
      rw [eqsum (fun i => d i * h i) (fun i hi => by rw [hi,zero_mul])] at dHeight
      refine (sum_congr rfl (fun i hi => ?_)).trans dHeight
      change a i * h i = d i * h i
      rw [hd i hi]
    apply (hg S hc).eq_zero_of_sum_eq_zero aSum _ j hj
    apply Prod.ext
    · simpa only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, liftedPoint] using aPos
    · simpa only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, liftedPoint, smul_eq_mul] using hHei
  have hdim := ind.card_le_finrank_succ.trans (Nat.add_le_add_right
    (Submodule.finrank_le (vectorSpan ℝ (Set.range (fun i : S => p i)))) 1)
  have hh : S.card ≤ 3 := by
    simpa [Point, Module.finrank_fintype_fun_eq_card] using hdim
  omega

end D5.S3.Geometry.PlanarTriangulation
