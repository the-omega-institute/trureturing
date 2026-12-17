/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/ThreeJunction/Regions
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Identification of the central and exterior pinwheel regions. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.ThreeJunction.Extensions

/-! Identification of the central and exterior pinwheel regions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.Classification (closed_real center_interior interior_of_side)
open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry image_eq_of_mem)
open Set

namespace JunctionTriangle

variable {n : ℤ} {p : Pieces4} {hp : Partitions n p} {T : JunctionTriangle hp}

/-- The exterior on side `i`, bounded by the continuation along side `j`. -/
def exterior (T : JunctionTriangle hp) (i j : Fin 3) : Set Plane :=
  (hex n).region ∩ {z | T.gap i z ≤ 0 ∧ 0 ≤ T.gap j z}

private theorem continuous_gap (i : Fin 3) : Continuous (T.gap i) := by
  fin_cases i <;> unfold gap <;> dsimp <;> split_ifs
  all_goals
    first
    | exact continuous_fst.sub continuous_const
    | exact (continuous_fst.sub continuous_const).neg
    | exact continuous_snd.sub continuous_const
    | exact (continuous_snd.sub continuous_const).neg
    | exact (continuous_const.sub continuous_fst).sub continuous_snd
    | exact ((continuous_const.sub continuous_fst).sub continuous_snd).neg

private theorem exterior_closed (i j : Fin 3) : IsClosed (T.exterior i j) :=
  (hex n).closed.inter ((isClosed_le (continuous_gap i) continuous_const).inter
    (isClosed_le continuous_const (continuous_gap j)))

private theorem exterior_convex (i j : Fin 3) : Convex ℝ (T.exterior i j) := by
  rintro u ⟨hu,hu₁,hu₂⟩ v ⟨hv,hv₁,hv₂⟩ a b ha hb hab
  have hg (k : Fin 3) : T.gap k (a • u + b • v) = a * T.gap k u + b * T.gap k v := by
    simpa using T.gap_combo k (a := a) (b := b) (c := 0) (by simpa using hab) u v v
  refine ⟨(hex n).convex hu hv ha hb hab, ?_, ?_⟩
  · rw [hg]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu₁) (mul_nonpos_of_nonneg_of_nonpos hb hv₁)
  · rw [hg]
    exact add_nonneg (mul_nonneg ha hu₂) (mul_nonneg hb hv₂)

private theorem interior_not_on_line {a : Axis} {k : ℤ} {S : Set Plane} {z : Plane}
    (h : S ⊆ a.lower k ∨ S ⊆ a.upper k) (hz : z ∈ interior S) : z ∉ a.line k := by
  rcases h with h | h
  · exact (show a.coord z < (k : ℝ) from interior_of_side (b := false) h hz).ne
  · exact (show (k : ℝ) < a.coord z from interior_of_side (b := true) h hz).ne'

private theorem exterior_interior_sign {i j : Fin 3} {z : Plane} (hz : z ∈ interior (T.exterior i j)) :
    T.gap i z < 0 ∧ 0 < T.gap j z := by
  have hz' := interior_subset hz
  have hi : T.gap i z ≠ 0 := by
    apply mt (T.gap_zero_iff i z).mp
    apply interior_not_on_line _ hz
    rcases T.gap_side_iff i with ⟨_,h⟩ | ⟨_,h⟩
    · right; rw [← h]; exact fun _ hz => hz.2.1
    · left; rw [← h]; exact fun _ hz => hz.2.1
  have hj : T.gap j z ≠ 0 := by
    apply mt (T.gap_zero_iff j z).mp
    apply interior_not_on_line _ hz
    rcases T.gap_side_iff j with ⟨h,_⟩ | ⟨h,_⟩
    · left; rw [← h]; exact fun _ hz => hz.2.2
    · right; rw [← h]; exact fun _ hz => hz.2.2
  exact ⟨lt_of_le_of_ne hz'.2.1 hi, lt_of_le_of_ne hz'.2.2 hj.symm⟩

private theorem all_piece_labels (L : Labels T) {i j k : Fin 3}
    (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) (r : Fin 4) :
    r = L.center ∨ r = L.outside i ∨ r = L.outside j ∨ r = L.outside k := by
  have h : ({L.center,L.outside i,L.outside j,L.outside k} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [L.distinct, L.outside_injective.ne hji.symm, L.outside_injective.ne hki.symm,
      L.outside_injective.ne hjk]
  have hr : r ∈ ({L.center,L.outside i,L.outside j,L.outside k} : Finset (Fin 4)) := h ▸ Finset.mem_univ r
  simpa using hr

/-- The actual exterior piece is the whole intersection of its two
supporting half-planes with the hexagon. -/
theorem exterior_piece (hn : 0 < n) (L : Labels T) {i j k : Fin 3}
    (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    (hij : ∀ z ∈ piece p (L.outside i), 0 ≤ T.gap j z)
    (hki' : ∀ z ∈ piece p (L.outside k), 0 ≤ T.gap i z) :
    piece p (L.outside i) = T.exterior i j := by
  have hsub : piece p (L.outside i) ⊆ T.exterior i j :=
    fun z hz => ⟨hp.piece_subset_hex hn _ hz, (L.gap_separates i).2 z hz, hij z hz⟩
  refine Subset.antisymm hsub ?_
  have hne : (interior (T.exterior i j)).Nonempty := by
    obtain ⟨c,hc⟩ := hp.nonempty (L.outside i)
    exact ⟨c.center, interior_mono hsub (center_interior hc)⟩
  have hclosed : IsClosed (piece p (L.outside i)) := closed_real _
  have hdense : closure (interior (T.exterior i j)) = T.exterior i j :=
    ((exterior_convex i j).closure_interior_eq_closure_of_nonempty_interior hne).trans
      (exterior_closed i j).closure_eq
  rw [← hdense]
  apply closure_minimal _ hclosed
  intro z hz
  have signs := exterior_interior_sign hz
  have hzH : z ∈ (hex n).region := (interior_subset hz).1
  rw [← hp.realization_cover hn] at hzH
  obtain ⟨r,hr⟩ := Set.mem_iUnion.mp hzH
  rcases all_piece_labels L hji hki hjk r with rfl | rfl | rfl | rfl
  · exact (signs.1.not_ge ((L.gap_separates i).1 z hr)).elim
  · exact hr
  · exact (signs.2.not_ge ((L.gap_separates j).2 z hr)).elim
  · exact (signs.1.not_ge (hki' z hr)).elim

/-- In either cyclic order all four actual pieces have the regions bounded
by the signed supporting coordinates of the triangle. -/
theorem cyclic_regions (hn : 0 < n) (h4 : (junctionVertices n p 4).card = 0)
    (hC : ¬ HasFullChord n p) (L : Labels T) :
    (piece p (L.outside 0) = T.exterior 0 1 ∧
      piece p (L.outside 1) = T.exterior 1 2 ∧ piece p (L.outside 2) = T.exterior 2 0) ∨
    (piece p (L.outside 1) = T.exterior 1 0 ∧
      piece p (L.outside 0) = T.exterior 0 2 ∧ piece p (L.outside 2) = T.exterior 2 1) := by
  rcases cyclic_extensions hn h4 hC L with ⟨⟨A⟩,⟨B⟩,⟨C⟩⟩ | ⟨⟨A⟩,⟨B⟩,⟨C⟩⟩
  · right
    exact ⟨exterior_piece hn L (k := 2) (by decide) (by decide) (by decide) C.outside_other A.outside_other,
      exterior_piece hn L (k := 1) (by decide) (by decide) (by decide) B.outside_other C.outside_other,
      exterior_piece hn L (k := 0) (by decide) (by decide) (by decide) A.outside_other B.outside_other⟩
  · left
    exact ⟨exterior_piece hn L (k := 2) (by decide) (by decide) (by decide) C.outside_other B.outside_other,
      exterior_piece hn L (k := 0) (by decide) (by decide) (by decide) A.outside_other C.outside_other,
      exterior_piece hn L (k := 1) (by decide) (by decide) (by decide) B.outside_other A.outside_other⟩

end JunctionTriangle
end D5.S3.Geometry.Polygons.Roldan.FourPiece
