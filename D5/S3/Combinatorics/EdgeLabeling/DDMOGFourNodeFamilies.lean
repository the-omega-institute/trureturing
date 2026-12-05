/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeFamilies
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeFamilies
   mirror-E: Reg/D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeFamilies
   anchors: []
   utility: none
   digest: Minimum common cycle lengths for at least five cycles attached at four base vertices. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.Classification

/-! The four-attachment case of Question 1.10 of arXiv:2611.10196v1 for at
least five cycles, with base order existentially quantified. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeFamilies

open AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments
open DDMOGThreeNodeOrnaments.OrnamentBlocks

/-- Common lengths of disjoint directed cycles whose unshifted weighted sum
with a finite oriented DDM base uses exactly four of its vertices. -/
def fourNodeLengths (p : ℕ) : Set ℕ :=
  { L | ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (g : V → ℤ)
      (h : WeightedSum.Positions p L → ℤ),
      Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
        WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles p L) h }

private theorem attachment_of_magnitudes {p L : ℕ} [NeZero L]
    {V : Type} [Fintype V] {G : Digraph V} {g : V → ℤ}
    (hL : 3 ≤ L) (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g)
    (hn : 4 ≤ Fintype.card V) (placement : HasMagnitudes (Fintype.card V) p L {1, 2, 3, 4}) :
    ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles p L) h := by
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

private theorem length_mem_of_magnitudes {n p L : ℕ} (hL : 3 ≤ L) (hn : 4 ≤ n)
    (placement : HasMagnitudes n p L {1, 2, 3, 4}) : L ∈ fourNodeLengths p := by
  haveI : NeZero L := ⟨by omega⟩
  let G : Digraph (Fin n) := ⊥
  let g (i : Fin n) : ℤ := i.val + 1
  have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
  have hg : IsDDMLabeling G g := edgeless_ddm n
  have hn' : 4 ≤ Fintype.card (Fin n) := by simpa using hn
  have placement' : HasMagnitudes (Fintype.card (Fin n)) p L {1, 2, 3, 4} := by
    simpa using placement
  obtain ⟨h, hh⟩ := attachment_of_magnitudes hL hG hg hn' placement'
  exact ⟨hL, Fin n, inferInstance, G, g, h, hG, hg, hh⟩

private theorem triangles_unavailable {p : ℕ} (hp : p = 5 ∨ p % 4 = 2) :
    3 ∉ fourNodeLengths p := by
  rintro ⟨hL, V, _, G, g, h, hG, hg, hh⟩
  haveI : NeZero 3 := ⟨by decide⟩
  obtain ⟨o, ho⟩ := (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr ⟨h, hh⟩
  obtain ⟨offset, rfl⟩ := exists_oneBased ho.1
  obtain ⟨fits, bal, four⟩ := (cycleLabelAt_iff hL _ offset).mp ho
  rcases hp with rfl | hmod
  · apply FiveTriangles.no_five_triangle_ornament_four _ offset ?_ four bal
    intro k hk
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    exact (fits v).2
  · exact no_triangles_of_mod_four_two offset (fun v => (fits v).1) bal hmod

/-- Over all finite oriented DDM bases with their consecutive DDM labelings,
the least common length for `p ≥ 5` cycles and exactly four attachments is
four at `p = 5` or `p ≡ 2 mod 4`, and three otherwise. -/
theorem fourNode_minimum_lengths_ge_five {p : ℕ} (hp : 5 ≤ p) :
    IsLeast (fourNodeLengths p) (if p = 5 ∨ p % 4 = 2 then 4 else 3) := by
  have lower {L : ℕ} (h : L ∈ fourNodeLengths p) : 3 ≤ L := by
    obtain ⟨hL, _⟩ := h
    exact hL
  by_cases hcase : p = 5 ∨ p % 4 = 2
  · rw [ite_eq_left hcase]
    refine ⟨length_mem_of_magnitudes (by decide) (by decide : 4 ≤ 4)
      (fourNode_quadrilaterals (by omega)), ?_⟩
    intro L h
    have hL := lower h
    have hne : L ≠ 3 := fun he => triangles_unavailable hcase (he ▸ h)
    omega
  · rw [ite_eq_right hcase]
    refine ⟨?_, fun _ h => lower h⟩
    by_cases hmod : p % 4 = 0
    · exact length_mem_of_magnitudes (by decide) (by decide : 4 ≤ 4)
        (fourNode_triangles_multiple (by omega) hmod)
    · push_neg at hcase
      have hn : 4 ≤ (if p % 4 = 3 then 7 else 4) := by split <;> decide
      exact length_mem_of_magnitudes (by decide) hn (fourNode_triangles_odd (by omega) (by omega))

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeFamilies
