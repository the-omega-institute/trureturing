/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Two feasible base orders force fixed-cycle-row signed count and offset-sum balance. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.TranslationRigidity
open D5.S3.Combinatorics.EdgeLabeling
open AceskaLortRippergerSparsest14
open WeightedSum

variable {p L : ℕ} [NeZero L]

/-- Translation of the actual signed label sum changes only the constant offset
per vertex; the cycle weights and sign classes do not change. -/
theorem sideSum_affine (n : ℕ) (o : Positions p L → ℤ) (a : ℤ) :
    sideSum n o a = (n : ℤ) * ((signedOffsets o a).card : ℤ) + sideSum 0 o a := by
  simp [sideSum, shiftedLabels, Finset.sum_add_distrib, nsmul_eq_mul, mul_comm]

/-- The fixed rows are translation stable exactly when every participating sign
class has equal counts and equal sums of the unshifted one-based offsets. -/
def StableRows (s : ℕ) (o : Positions p L → ℤ) : Prop :=
  IsConsecutiveLabeling o ∧ (magnitudes o).card = s ∧
    ∀ a ∈ magnitudes o,
      (signedOffsets o a).card = (signedOffsets o (-a)).card ∧
      sideSum 0 o a = sideSum 0 o (-a)

/-- Two distinct base orders with the same rows force the exact coefficient and
constant term of every signed balance equation to vanish. -/
theorem stable_of_two_orders {s n₁ n₂ : ℕ} {o : Positions p L → ℤ}
    (hne : n₁ ≠ n₂) (h₁ : CycleLabelAt s n₁ o) (h₂ : CycleLabelAt s n₂ o) :
    StableRows s o := by
  refine ⟨h₁.1, h₁.2.1, ?_⟩
  intro a ha
  have b₁ := (h₁.2.2 a ha).2
  have b₂ := (h₂.2.2 a ha).2
  rw [sideSum_affine n₁ o a, sideSum_affine n₁ o (-a)] at b₁
  rw [sideSum_affine n₂ o a, sideSum_affine n₂ o (-a)] at b₂
  have hz : ((n₁ : ℤ) - n₂) *
      (((signedOffsets o a).card : ℤ) - (signedOffsets o (-a)).card) = 0 := by
    linear_combination b₁ - b₂
  have hn : (n₁ : ℤ) - n₂ ≠ 0 := by omega
  have hc : ((signedOffsets o a).card : ℤ) = (signedOffsets o (-a)).card :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)
  have hb : sideSum 0 o a = sideSum 0 o (-a) := by
    rw [hc] at b₁
    exact add_left_cancel b₁
  exact ⟨by exact_mod_cast hc, hb⟩

/-- Once the two coefficients agree, every order containing the magnitude set
supports the same actual cyclic rows. -/
theorem cycleLabelAt_of_stable {s n : ℕ} {o : Positions p L → ℤ}
    (h : StableRows s o) (fit : ∀ a ∈ magnitudes o, a ≤ (n : ℤ)) :
    CycleLabelAt s n o := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro a ha
  obtain ⟨hcounts, hsums⟩ := h.2.2 a ha
  refine ⟨fit a ha, ?_⟩
  rw [sideSum_affine n o a, sideSum_affine n o (-a), hcounts, hsums]

/-- For consecutive offsets, the product of the cycle count and length bounds
all magnitudes, so the stable rows have at least two distinct fitting orders. -/
theorem stable_iff_two_orders {s : ℕ} (o : Positions p L → ℤ) :
    StableRows s o ↔ ∃ n₁ n₂ : ℕ, n₁ ≠ n₂ ∧ CycleLabelAt s n₁ o ∧ CycleLabelAt s n₂ o := by
  constructor
  · intro h
    have fit (n : ℕ) (hn : p * L ≤ n) : ∀ a ∈ magnitudes o, a ≤ (n : ℤ) := by
      intro a ha
      obtain ⟨_, x, rfl⟩ := mem_magnitudes.mp ha
      have hp := h.1.mapsTo (Set.mem_univ (prev x))
      have hq := h.1.mapsTo (Set.mem_univ (next x))
      simp only [Set.mem_Icc, Fintype.card_prod, Fintype.card_fin] at hp hq
      rw [cycleWeight, abs_le]
      constructor <;> omega
    exact ⟨p * L, p * L + 1, by omega, cycleLabelAt_of_stable h (fit _ le_rfl),
      cycleLabelAt_of_stable h (fit _ (by omega))⟩
  · rintro ⟨n₁, n₂, hne, h₁, h₂⟩
    exact stable_of_two_orders hne h₁ h₂

/-- Translation stability transfers to the literal weighted graph attachment on
every labeled DDM base whose order includes the magnitude set. -/
theorem attachment_of_stable {V : Type} [Fintype V] {s : ℕ}
    {G : Digraph V} {g : V → ℤ} (hL : 3 ≤ L) (hG : Std.Asymm G.Adj)
    (hg : IsDDMLabeling G g) {o : Positions p L → ℤ} (h : StableRows s o)
    (fit : ∀ a ∈ magnitudes o, a ≤ (Fintype.card V : ℤ)) :
    UnshiftedAttachment s G g (cycles p L) (shiftedLabels (Fintype.card V) o) :=
  (cycleLabelAt_iff_attachment hL hG hg o).mp (cycleLabelAt_of_stable h fit)

/-- The two-order hypothesis may itself be stated as actual unshifted graph
attachments, without treating the row condition as an independent surrogate. -/
theorem stable_of_two_attachments {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    {s : ℕ} {G₁ : Digraph V₁} {G₂ : Digraph V₂} {g₁ : V₁ → ℤ} {g₂ : V₂ → ℤ}
    (hL : 3 ≤ L) (hG₁ : Std.Asymm G₁.Adj) (hG₂ : Std.Asymm G₂.Adj)
    (hg₁ : IsDDMLabeling G₁ g₁) (hg₂ : IsDDMLabeling G₂ g₂)
    (hne : Fintype.card V₁ ≠ Fintype.card V₂) {o : Positions p L → ℤ}
    (h₁ : UnshiftedAttachment s G₁ g₁ (cycles p L) (shiftedLabels (Fintype.card V₁) o))
    (h₂ : UnshiftedAttachment s G₂ g₂ (cycles p L) (shiftedLabels (Fintype.card V₂) o)) :
    StableRows s o :=
  stable_of_two_orders hne ((cycleLabelAt_iff_attachment hL hG₁ hg₁ o).mpr h₁)
    ((cycleLabelAt_iff_attachment hL hG₂ hg₂ o).mpr h₂)

#print axioms stable_of_two_orders
#print axioms cycleLabelAt_of_stable
#print axioms stable_iff_two_orders
#print axioms attachment_of_stable
#print axioms stable_of_two_attachments

end D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.TranslationRigidity
