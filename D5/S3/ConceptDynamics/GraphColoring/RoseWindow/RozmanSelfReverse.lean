/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanSelfReverse
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanSelfReverse
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Rozman’s congruence family admits no self-reverse distance magic labeling. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RoseAutBound
import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RozmanGraphExclusion

/-! # Self-reverse distance magic in Rose window family (iii) -/

namespace Rozman

open scoped BigOperators

instance paperGraphDecidableAdj (m : ℕ) (ε : ℤ) : DecidableRel (paperGraph m ε).Adj :=
  roseDecidableAdj _ _

/-- Negation of the symmetric set of odd integer labels for a graph on `2*n` vertices. -/
def labelNeg (n : ℕ) : Equiv.Perm (LabelValue n) where
  toFun z := ⟨-z.val, by
    obtain ⟨ho, hlo, hhi⟩ := z.prop
    exact ⟨ho.neg, by omega, by omega⟩⟩
  invFun z := ⟨-z.val, by
    obtain ⟨ho, hlo, hhi⟩ := z.prop
    exact ⟨ho.neg, by omega, by omega⟩⟩
  left_inv z := Subtype.ext (neg_neg z.val)
  right_inv z := Subtype.ext (neg_neg z.val)

private theorem positivePaperIndex {m : ℕ} {ε : ℤ}
    (he : ε = 1 ∨ ε = -1) (hc : (m : ℤ) ≡ 2 * ε [ZMOD 8]) : 0 < m := by
  by_contra h
  have hz : m = 0 := by omega
  subst m
  rcases he with h | h <;> subst ε
  · exact (by decide : ¬ ((0 : ℤ) ≡ 2 * 1 [ZMOD 8])) hc
  · exact (by decide : ¬ ((0 : ℤ) ≡ 2 * (-1) [ZMOD 8])) hc

/-- Rozman §5.3. No member of the family satisfying the congruence admits a
distance magic labeling whose label-induced sign permutation is a graph automorphism. -/
theorem no_paper_self_reverse_labeling (m : ℕ) (ε : ℤ)
    (he : ε = 1 ∨ ε = -1) (hc : (m : ℤ) ≡ 2 * ε [ZMOD 8]) :
    letI : NeZero (12 * m) :=
      ⟨Nat.mul_ne_zero (by decide) (Nat.ne_of_gt (positivePaperIndex he hc))⟩
    ¬ ∃ l : Vertex (12 * m) ≃ LabelValue (12 * m),
      (∀ x, ∑ y ∈ (paperGraph m ε).neighborFinset x, (l y).val = 0) ∧
      ∀ x y, (paperGraph m ε).Adj (l.symm (labelNeg _ (l x))) (l.symm (labelNeg _ (l y))) ↔
        (paperGraph m ε).Adj x y := by
  let : NeZero (12 * m) := ⟨Nat.mul_ne_zero (by decide) (Nat.ne_of_gt (positivePaperIndex he hc))⟩
  rintro ⟨l, hz, hadj⟩
  obtain ⟨t, hmt, ho, htc, ⟨e⟩⟩ := paperGraph_normalizes he hc
  let : NeZero t := ⟨by obtain ⟨k, hk⟩ := ho; omega⟩
  change paperGraph m ε ≃g rose (a t ε) (s t ε) at e
  let τ : Equiv.Perm (Vertex (12 * m)) := (l.trans (labelNeg _)).trans l.symm
  have hτ (x y : Vertex (12 * m)) :
      (paperGraph m ε).Adj (τ x) (τ y) ↔ (paperGraph m ε).Adj x y := hadj x y
  let g : NormalizedAut t ε :=
    ⟨(e.symm.toEquiv.trans τ).trans e.toEquiv, by
      intro x y
      change (rose (a t ε) (s t ε)).Adj (e (τ (e.symm x))) (e (τ (e.symm y))) ↔ _
      rw [e.map_adj_iff, hτ, e.symm.map_adj_iff]⟩
  have hN : 12 * m = N t := hmt ▸ paperGraph_even t
  let c : LabelValue (12 * m) ≃ LabelValue (N t) :=
    { toFun := fun z => ⟨z.val, by simpa only [← hN] using z.prop⟩
      invFun := fun z => ⟨z.val, by simpa only [hN] using z.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let L : Vertex (N t) ≃ LabelValue (N t) := (e.symm.toEquiv.trans l).trans c
  have hzL : NeighborSumsZero (rose (a t ε) (s t ε)) (fun x => (L x).val) :=
    labeling_transport e.symm (fun x => (l x).val) hz
  have hrL (x : Vertex (N t)) : (L (g.val x)).val = -(L x).val := by
    change (l (e.symm (e (τ (e.symm x))))).val = -(l (e.symm x)).val
    rw [e.symm_apply_apply]
    change (l (l.symm (labelNeg _ (l (e.symm x))))).val = _
    rw [l.apply_symm_apply]
    rfl
  have hinj : Function.Injective (fun x => (L x).val) :=
    fun _ _ h => L.injective (Subtype.ext h)
  have hnonzero (x : Vertex (N t)) : (L x).val ≠ 0 := by
    obtain ⟨i, hi⟩ := (L x).prop.1
    omega
  obtain ⟨hsq, hfp⟩ := reversal_square_and_fixedPointFree g hinj hnonzero hrL
  obtain ⟨j, k, hk⟩ := normalized_all_involutions_of_odd_parameter ho he htc g hsq hfp
  let L' : Vertex (N t) ≃ LabelValue (N t) := k.val.symm.trans L
  have hzL' : NeighborSumsZero (rose (a t ε) (s t ε)) (fun x => (L' x).val) :=
    labeling_transport (autToIso k).symm (fun x => (L x).val) hzL
  have hrL' (x : Vertex (N t)) :
      (L' ((normalizedRepresentative htc j).val x)).val = -(L' x).val :=
    reversal_after_conjugation (l := fun v => (L v).val) hrL hk x
  exact no_normalized_representative_labeling he htc j ⟨L', hzL', hrL'⟩

end Rozman
