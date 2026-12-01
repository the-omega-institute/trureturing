/- GID: D5/S3/Combinatorics/Graph/Chromatic/EaglesStar
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/EaglesStar
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Maps, lit/eagles2022hchromatic]
   utility: none
   digest: Eagles et al. Conjecture 79 holds for every finite simple graph and every nontrivial star target. -/

import D5.S3.Combinatorics.Graph.Chromatic.EaglesStar.ComponentOrientations
import D5.S3.Combinatorics.Graph.Chromatic.EaglesStar.NonhookSigns

/-! Eagles et al. Conjecture 79 holds for every finite simple graph and every nontrivial star target. -/

set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

private theorem centerSize_min {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f g : Bicoloring G)
    (h : ∀ c, componentCenterCount G f c true ≤ componentCenterCount G f c false) :
    centerSize G f ≤ centerSize G g := by
  let := Fintype.ofFinite G.ConnectedComponent
  let flips := componentOrientationEquiv G f g
  have he : flipColoring G f flips = g := (componentOrientationEquiv G f).symm_apply_apply g
  rw [← he, oriented_centerSize_shift G f h flips]
  exact Nat.le_add_right _ _

private theorem signs_combine (N r L t : ℕ) (hr : 0 < r) (hrN : r ≤ N)
    (ht : t ≤ N - r) (hL : t + 1 ≤ L) :
    (-1 : ℚ) ^ max (r - 1) (N - L) * (-1 : ℚ) ^ (N - (t + 1)) =
      (-1 : ℚ) ^ min (L - (t + 1)) (N - r - t) := by
  have hs (k : ℕ) : (-1 : ℚ) ^ (2 * k) = 1 := by
    rw [pow_mul]
    norm_num
  rw [← pow_add]
  by_cases h : L ≤ N - r + 1
  · have hm : r - 1 ≤ N - L := by omega
    have hk : L - (t + 1) ≤ N - r - t := by omega
    rw [max_eq_right hm, min_eq_left hk,
      show N - L + (N - (t + 1)) = 2 * (N - L) + (L - (t + 1)) by omega,
      pow_add, hs, one_mul]
  · have hm : N - L ≤ r - 1 := by omega
    have hk : N - r - t ≤ L - (t + 1) := by omega
    rw [max_eq_left hm, min_eq_right hk,
      show r - 1 + (N - (t + 1)) = 2 * (r - 1) + (N - r - t) by omega,
      pow_add, hs, one_mul]

/-- For the smaller-side orientation, the common sign has exponent
`max (r - 1) (N - L)`. -/
theorem edge_star_corrected {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : ∃ v w, G.Adj v w) (f : Bicoloring G)
    (hsmall : ∀ c, componentCenterCount G f c true ≤ componentCenterCount G f c false)
    (l : ℕ) (p : (Fintype.card V).Partition) :
    0 ≤ (-1 : ℚ) ^ max (centerSize G f - 1) (Fintype.card V - (l + 1)) *
      omegaCoeff G l p := by
  let := Fintype.ofFinite (Bicoloring G)
  let N := Fintype.card V
  let r := centerSize G f
  let L := l + 1
  let t := p.parts.card - 1
  have ⟨hr,hrN⟩ := centerSize_bounds G hG f
  have hlen : t + 1 = p.parts.card := by
    dsimp [t]
    by_contra h
    have hz : p.parts.card = 0 := by omega
    have hp := p.parts_sum
    rw [Multiset.card_eq_zero.mp hz] at hp
    simp at hp
    omega
  have hhook :
      0 ≤ (-1 : ℚ) ^ max (r - 1) (N - L) *
        ((-1 : ℚ) ^ (N - p.parts.card) * graphHookCoefficient G l p) := by
    rw [graphHookCoefficient_eq_choose G hG]
    change 0 ≤ (-1 : ℚ) ^ max (r - 1) (N - L) *
      ((-1 : ℚ) ^ (N - p.parts.card) * ((l.factorial : ℚ) *
        if t + 1 ≤ L ∧ (N - t) ::ₘ Multiset.replicate t 1 = p.parts then
          ∑ g : Bicoloring G, ((N - centerSize G g).choose t : ℚ) *
            hookSum (N - centerSize G g - t) (L - (t + 1)) else 0))
    split_ifs with ht
    · rw [mul_left_comm ((-1 : ℚ) ^ (N - p.parts.card)),
        mul_left_comm ((-1 : ℚ) ^ max (r - 1) (N - L))]
      apply mul_nonneg (by positivity)
      by_cases hM : t ≤ N - r
      · rw [← hlen, ← mul_assoc, signs_combine N r L t hr hrN hM ht.1]
        exact graphHookBinomial_sign G f hsmall t (L - (t + 1))
      · have hz : (∑ g : Bicoloring G, ((N - centerSize G g).choose t : ℚ) *
            hookSum (N - centerSize G g - t) (L - (t + 1))) = 0 := by
          apply Finset.sum_eq_zero
          intro g _
          have hle := centerSize_min G f g hsmall
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
        rw [hz, mul_zero, mul_zero]
    · simp
  have hnon :
      0 ≤ (-1 : ℚ) ^ max (r - 1) (N - L) *
        ((-1 : ℚ) ^ (N - p.parts.card) * graphNonhookCoefficient G l p) := by
    by_cases hL : L ≤ N - r + 1
    · have he : max (r - 1) (N - L) = N - L := by omega
      rw [he]
      exact graphNonhookCoefficient_corrected G l (by omega) p
    · have hz : graphNonhookCoefficient G l p = 0 := by
        unfold graphNonhookCoefficient
        have hs :
            (∑ g : Bicoloring G, weightedNonhookCoefficient (centerSize G g)
              (N - centerSize G g) L p) = 0 := by
          apply Finset.sum_eq_zero
          intro g _
          have hle := centerSize_min G f g hsmall
          exact weightedNonhookCoefficient_wide_zero _ _ _ p (by omega)
        change (l.factorial : ℚ) *
          (∑ g : Bicoloring G, weightedNonhookCoefficient (centerSize G g)
            (N - centerSize G g) L p) = 0
        rw [hs, mul_zero]
      rw [hz, mul_zero, mul_zero]
  unfold omegaCoeff
  rw [starPowerCoeff_hook_add_nonhook G hG, mul_add, mul_add]
  exact add_nonneg hnon hhook

/-- Conjecture 79. The star has `l + 1` vertices with `l ≥ 1`. The sign is
shared by every power-sum coefficient for a fixed source and target. -/
def Conjecture79 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (l : ℕ), 1 ≤ l →
    (∀ p, 0 ≤ omegaCoeff G l p) ∨ (∀ p, omegaCoeff G l p ≤ 0)

/-- Eagles et al., EJC 29(1), #P1.28, Conjecture 79. -/
theorem eagles_conjecture79 : Conjecture79 := by
  intro V _ G l _
  by_cases hG : ∃ v w, G.Adj v w
  · by_cases hB : Nonempty (Bicoloring G)
    · let f := smallerCenterColoring G hB.some
      exact pMonotone_of_common_sign G l _ (edge_star_corrected G hG f
        (smallerCenterColoring_order G hB.some) l)
    · exact Or.inl fun p => le_of_eq (omegaCoeff_zero_of_no_bipartition G l hB p).symm
  · exact pMonotone_of_common_sign G l _ (starPowerCoeff_no_edge_corrected G hG l)


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar
