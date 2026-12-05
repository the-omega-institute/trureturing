/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFamilies
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFamilies
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Minimum common cycle lengths for at least six cycles attached at five base vertices. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.Classification
import Batteries.Tactic.OpenPrivate

/-! The five-attachment case of Question 1.10 of arXiv:2611.10196v1 for at least six cycles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies

open AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments
open DDMOGThreeNodeOrnaments.OrnamentBlocks

open private triangleFour_valid quadrilateralOne_valid from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks

/-- Feasible common lengths over finite oriented DDM bases with their specified
consecutive labelings, for exactly five attachment vertices. -/
def fiveNodeLengths (p : ℕ) : Set ℕ :=
  { L | ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (g : V → ℤ)
      (h : WeightedSum.Positions p L → ℤ),
      Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
        WeightedSum.UnshiftedAttachment 5 G g (WeightedSum.cycles p L) h }

private theorem squareSeed (n : ℕ) : HasMagnitudes n 6 4 {1, 2, 3, 4, 5} := by
  let e := table (p := 6) (L := 4)
    #v[0, 1, 5, 6,  3, 8, 7, 12,  10, 14, 13, 17,  2, 9, 4, 11,  15, 18, 16, 19,
      20, 22, 21, 23]
    (by decide)
  refine ⟨e, balanced_of_sign_counts ?_ ?_ n, by decide⟩
  · decide
  · unfold Balanced
    decide

private theorem sevenTriangleSeed : HasMagnitudes 7 7 3 {1, 2, 3, 4, 5} := by
  let e := table (p := 7) (L := 3)
    #v[0, 1, 2,  3, 4, 7,  5, 9, 10,  6, 11, 8,  12, 16, 13,  14, 19, 18,  15, 17, 20]
    (by decide)
  refine ⟨e, ?_, by decide⟩
  unfold Balanced
  decide

private theorem eightTriangleSeed (n : ℕ) : HasMagnitudes n 8 3 {1, 2, 3, 4, 5} := by
  let e := table (p := 8) (L := 3)
    #v[0, 1, 3,  2, 5, 4,  6, 9, 7,  8, 10, 11,  12, 13, 17,  14, 19, 15,
      16, 21, 20,  18, 22, 23] (by decide)
  refine ⟨e, balanced_of_sign_counts ?_ ?_ n, by decide⟩
  · decide
  · unfold Balanced
    decide

private theorem nineTriangleSeed : HasMagnitudes 6 9 3 {1, 2, 3, 4, 5} := by
  let e := table (p := 9) (L := 3)
    #v[0, 1, 3,  2, 5, 7,  4, 9, 6,  8, 12, 13,  10, 15, 11,  14, 18, 17,
      16, 19, 20,  21, 24, 25,  22, 26, 23] (by decide)
  refine ⟨e, ?_, by decide⟩
  unfold Balanced
  decide

private theorem fiveNode_magnitudes {p n : ℕ} (hp : 6 ≤ p)
    (hn : if p % 4 = 0 ∨ p % 4 = 2 then 5 ≤ n else n = (if p % 4 = 3 then 7 else 6)) :
    HasMagnitudes n p (if p % 4 = 2 then 4 else 3) {1, 2, 3, 4, 5} := by
  by_cases htwo : p % 4 = 2
  · have count : p = 6 + 1 * (p - 6) := by omega
    rw [ite_eq_left htwo, count]
    exact (squareSeed n).append_repeat quadrilateralOne_valid (by decide) _
  rw [ite_eq_right htwo]
  by_cases hzero : p % 4 = 0
  · have count : p = 8 + 4 * ((p - 8) / 4) := by omega
    rw [count]
    exact (eightTriangleSeed n).append_repeat triangleFour_valid (by decide) _
  have hn' : n = (if p % 4 = 3 then 7 else 6) := by
    simpa [hzero, htwo] using hn
  by_cases hthree : p % 4 = 3
  · have count : p = 7 + 4 * ((p - 7) / 4) := by omega
    rw [ite_eq_left hthree] at hn'
    rw [hn', count]
    exact sevenTriangleSeed.append_repeat triangleFour_valid (by decide) _
  · have count : p = 9 + 4 * ((p - 9) / 4) := by omega
    rw [ite_eq_right hthree] at hn'
    rw [hn', count]
    exact nineTriangleSeed.append_repeat triangleFour_valid (by decide) _

private theorem attachment_of_magnitudes {p L : ℕ} [NeZero L]
    {V : Type} [Fintype V] {G : Digraph V} {g : V → ℤ}
    (hL : 3 ≤ L) (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g)
    (hn : 5 ≤ Fintype.card V) (placement : HasMagnitudes (Fintype.card V) p L {1, 2, 3, 4, 5}) :
    ∃ h, WeightedSum.UnshiftedAttachment 5 G g (WeightedSum.cycles p L) h := by
  obtain ⟨offset, bal, support⟩ := placement
  apply (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mp
  refine ⟨oneBased offset, (cycleLabelAt_iff hL _ offset).mpr ⟨?_, bal, ?_⟩⟩
  · intro v
    have hv : (rowWeight offset v).natAbs ∈ magnitudes (rowWeight offset) :=
      mem_image.mpr ⟨v, mem_univ _, rfl⟩
    rw [support] at hv
    simp only [mem_insert, mem_singleton] at hv
    omega
  · rw [support]
    decide

private theorem triangles_unavailable {p : ℕ} (hmod : p % 4 = 2) :
    3 ∉ fiveNodeLengths p := by
  rintro ⟨hL, V, _, G, g, h, hG, hg, hh⟩
  have : NeZero 3 := ⟨by decide⟩
  obtain ⟨o, ho⟩ := (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr ⟨h, hh⟩
  obtain ⟨offset, rfl⟩ := exists_oneBased ho.1
  obtain ⟨fits, bal, _⟩ := (cycleLabelAt_iff hL _ offset).mp ho
  exact no_triangles_of_mod_four_two offset (fun v => (fits v).1) bal hmod

/-- The minimum common length at five attachment vertices is four for
`p ≡ 2 mod 4` and three otherwise. Every labeled oriented DDM base attains
it at orders at least five for residues zero and two, order seven for
residue three, and order six for residue one. -/
theorem fiveNode_minimum_lengths_ge_six {p : ℕ} (hp : 6 ≤ p) :
    IsLeast (fiveNodeLengths p) (if p % 4 = 2 then 4 else 3) ∧
    (∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
      Std.Asymm G.Adj → IsDDMLabeling G g →
      (if p % 4 = 0 ∨ p % 4 = 2 then 5 ≤ Fintype.card V
        else Fintype.card V = (if p % 4 = 3 then 7 else 6)) →
      let L := if p % 4 = 2 then 4 else 3
      letI : NeZero L := ⟨by dsimp [L]; split <;> decide⟩
      ∃ h, WeightedSum.UnshiftedAttachment 5 G g (WeightedSum.cycles p L) h) := by
  have hL : 3 ≤ (if p % 4 = 2 then 4 else 3) := by split <;> decide
  have attain (V : Type) [Fintype V] (G : Digraph V) (g : V → ℤ)
      (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g)
      (hn : if p % 4 = 0 ∨ p % 4 = 2 then 5 ≤ Fintype.card V
        else Fintype.card V = (if p % 4 = 3 then 7 else 6)) :
      let L := if p % 4 = 2 then 4 else 3
      letI : NeZero L := ⟨by omega⟩
      ∃ h, WeightedSum.UnshiftedAttachment 5 G g (WeightedSum.cycles p L) h := by
    have baseSize : 5 ≤ Fintype.card V := by
      split at hn
      · exact hn
      · split at hn <;> omega
    exact attachment_of_magnitudes hL hG hg baseSize (fiveNode_magnitudes hp hn)
  refine ⟨⟨?_, ?_⟩, fun {V} _ G g hG hg hn => attain V G g hG hg hn⟩
  · let n := if p % 4 = 0 ∨ p % 4 = 2 then 5 else if p % 4 = 3 then 7 else 6
    let G : Digraph (Fin n) := ⊥
    let g (i : Fin n) : ℤ := i.val + 1
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hg : IsDDMLabeling G g := edgeless_ddm n
    have hn : if p % 4 = 0 ∨ p % 4 = 2 then 5 ≤ Fintype.card (Fin n)
        else Fintype.card (Fin n) = (if p % 4 = 3 then 7 else 6) := by
      by_cases h : p % 4 = 0 ∨ p % 4 = 2 <;> simp [n, h]
    obtain ⟨h, hh⟩ := attain (Fin n) G g hG hg hn
    exact ⟨hL, Fin n, inferInstance, G, g, h, hG, hg, hh⟩
  · intro L h
    have hmin : 3 ≤ L := h.choose
    by_cases hmod : p % 4 = 2
    · have hne : L ≠ 3 := fun he => triangles_unavailable hmod (he ▸ h)
      simp [hmod]
      omega
    · simpa [hmod] using hmin

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies
