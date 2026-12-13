/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/ThreeJunction/Normalization
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Normalization of pinwheel regions by hexagon symmetries. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.ThreeJunction.Regions

/-! Normalization of pinwheel regions by hexagon symmetries. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry image_eq_of_mem)
open Set

private def planeOrientation : List Symmetry → Plane ≃ Plane
  | [] => Equiv.refl _
  | s :: g => s.plane.trans (planeOrientation g)

private theorem oriented_piece_image (g : List Symmetry) (p : Pieces4) (i : Fin 4) :
    piece (oriented p g) i = planeOrientation g '' piece p i := by
  induction g generalizing p with
  | nil => simp [oriented,planeOrientation]
  | cons s g ih =>
    change piece (oriented (mapped s p) g) i = (s.plane.trans (planeOrientation g)) '' _
    rw [ih, mapped_piece, Set.image_image]
    rfl

private theorem planeOrientation_mem_hex (g : List Symmetry) (n : ℤ) (z : Plane) :
    planeOrientation g z ∈ (hex n).region ↔ z ∈ (hex n).region := by
  induction g generalizing z with
  | nil => rfl
  | cons s g ih =>
    change planeOrientation g (s.plane z) ∈ (hex n).region ↔ _
    exact (ih _).trans (s.mem_hex n z)

private theorem symmetry_mem_strict (s : Symmetry) (n : ℤ) (z : Plane) :
    s.plane z ∈ (hex n).strict ↔ z ∈ (hex n).strict := by
  cases s <;>
    simp only [Symmetry.plane, Equiv.prodComm, Equiv.coe_fn_mk, Function.Involutive.toPerm, Prod.fst_swap, Prod.snd_swap,
      hex, Bounds.strict, Set.mem_ofPred_eq, Int.cast_neg] <;>
    constructor <;> rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ <;>
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

private theorem planeOrientation_mem_strict (g : List Symmetry) (n : ℤ) (z : Plane) :
    planeOrientation g z ∈ (hex n).strict ↔ z ∈ (hex n).strict := by
  induction g generalizing z with
  | nil => rfl
  | cons s g ih =>
    change planeOrientation g (s.plane z) ∈ (hex n).strict ↔ _
    exact (ih _).trans (symmetry_mem_strict s n z)

namespace JunctionTriangle

variable {n : ℤ} {p : Pieces4} {hp : Partitions n p} {T : JunctionTriangle hp}

private theorem normalized_regions (L : Labels T) {i j : Fin 3} (hji : j ≠ i)
    (h₂i : 2 ≠ i) (h₂j : 2 ≠ j)
    (hi : piece p (L.outside i) = T.exterior i j)
    (hj : piece p (L.outside j) = T.exterior j 2)
    (h₂ : piece p (L.outside 2) = T.exterior 2 i)
    (g : List Symmetry) (a b c : ℤ)
    (hx : ∀ z, T.gap i z = (planeOrientation g z).1 + a)
    (hy : ∀ z, T.gap j z = (planeOrientation g z).2 + b)
    (hs : ∀ z, T.gap 2 z = z3 (planeOrientation g z) + c) :
    PinwheelTriangleRegions n (oriented p g) := by
  let f := planeOrientation g
  have hlen : (a : ℝ) + b + c = T.length := by
    have h := sum_gaps_permuted (T := T) hji h₂i h₂j.symm (0 : Plane)
    rw [hx,hy,hs] at h
    unfold z3 at h
    linarith
  have hpos : 0 < a + b + c := by
    have hh : (0 : ℝ) < (a : ℝ) + b + c := hlen.symm ▸ T.length_pos
    exact_mod_cast hh
  have hci : f (T.corner i).point = latticePoint (b+c) (-b) := by
    have h₁ := T.gap_corner j i
    have h₂ := T.gap_corner 2 i
    rw [hy,ite_eq_right hji] at h₁
    rw [hs,ite_eq_right h₂i] at h₂
    apply Prod.ext <;> simp only [latticePoint,Int.cast_add,Int.cast_neg]
    · unfold z3 at h₂; exact (show (f (T.corner i).point).1 = _ by dsimp [f]; linarith)
    · exact (show (f (T.corner i).point).2 = _ by dsimp [f]; linarith)
  have hcj : f (T.corner j).point = latticePoint (-a) (a+c) := by
    have h₁ := T.gap_corner i j
    have h₂ := T.gap_corner 2 j
    rw [hx,ite_eq_right hji.symm] at h₁
    rw [hs,ite_eq_right h₂j] at h₂
    apply Prod.ext <;> simp only [latticePoint,Int.cast_add,Int.cast_neg]
    · exact (show (f (T.corner j).point).1 = _ by dsimp [f]; linarith)
    · unfold z3 at h₂; exact (show (f (T.corner j).point).2 = _ by dsimp [f]; linarith)
  have hc₂ : f (T.corner 2).point = latticePoint (-a) (-b) := by
    have h₁ := T.gap_corner i 2
    have h₂ := T.gap_corner j 2
    rw [hx,ite_eq_right h₂i.symm] at h₁
    rw [hy,ite_eq_right h₂j.symm] at h₂
    apply Prod.ext <;> simp only [latticePoint,Int.cast_neg]
    · exact (show (f (T.corner 2).point).1 = _ by dsimp [f]; linarith)
    · exact (show (f (T.corner 2).point).2 = _ by dsimp [f]; linarith)
  have hcorners : centralCorners n a b c := by
    unfold centralCorners
    rw [← hci, ← hcj, ← hc₂]
    exact ⟨(planeOrientation_mem_strict g n _).mpr (T.strict i),
      (planeOrientation_mem_strict g n _).mpr (T.strict j),
      (planeOrientation_mem_strict g n _).mpr (T.strict 2)⟩
  refine ⟨L.center,L.outside i,L.outside j,L.outside 2,a,b,c,
    L.outside_injective.ne hji.symm,hpos,hcorners,?_,?_,?_,?_⟩
  · rw [oriented_piece_image, L.central_piece, ← T.gap_triangle_eq_hull, central_triangle_region]
    apply image_eq_of_mem
    intro z
    change (-(a : ℝ) ≤ (f z).1 ∧ -(b : ℝ) ≤ (f z).2 ∧ -(c : ℝ) ≤ z3 (f z)) ↔
      ∀ t, 0 ≤ T.gap t z
    have ha := hx z
    have hb := hy z
    have hc := hs z
    change T.gap i z = (f z).1 + a at ha
    change T.gap j z = (f z).2 + b at hb
    change T.gap 2 z = z3 (f z) + c at hc
    constructor
    · rintro ⟨h₁,h₂,h₃⟩ t
      rcases fin3_cases hji h₂i h₂j.symm t with h | h | h <;> subst t <;> linarith
    · intro h
      exact ⟨by linarith [h i],by linarith [h j],by linarith [h 2]⟩
  · rw [oriented_piece_image, hi]
    apply image_eq_of_mem
    intro z
    simp only [wheelSector,exterior,Set.mem_inter_iff, Set.mem_ofPred_eq,planeOrientation_mem_hex,hx,hy]
    constructor <;> rintro ⟨hH,h₁,h₂⟩ <;> exact ⟨hH,by linarith,by linarith⟩
  · rw [oriented_piece_image, hj]
    apply image_eq_of_mem
    intro z
    simp only [wheelSecond,exterior,Set.mem_inter_iff, Set.mem_ofPred_eq,planeOrientation_mem_hex,hy,hs]
    constructor <;> rintro ⟨hH,h₁,h₂⟩ <;> exact ⟨hH,by linarith,by linarith⟩
  · rw [oriented_piece_image, h₂]
    apply image_eq_of_mem
    intro z
    simp only [wheelThird,exterior,Set.mem_inter_iff, Set.mem_ofPred_eq,planeOrientation_mem_hex,hs,hx]
    constructor <;> rintro ⟨hH,h₁,h₂⟩ <;> exact ⟨hH,by linarith,by linarith⟩

theorem normalized_pinwheel (hn : 0 < n) (h4 : (junctionVertices n p 4).card = 0)
    (hC : ¬ HasFullChord n p) (L : Labels T) :
    ∃ g : List Symmetry, PinwheelTriangleRegions n (oriented p g) := by
  let x := (T.edge 0).level
  let y := (T.edge 1).level
  let s := (T.edge 2).level
  have h : (0 : ℝ) < (s : ℝ) - x - y ∨ ¬ (0 : ℝ) < (s : ℝ) - x - y := em _
  rcases cyclic_regions hn h4 hC L with ⟨hi,hj,h₂⟩ | ⟨hi,hj,h₂⟩ <;> rcases h with h | h
  · refine ⟨[], normalized_regions L (by decide) (by decide) (by decide) hi hj h₂
      [] (-x) (-y) s ?_ ?_ ?_⟩
    all_goals
      intro z
      simp only [gap,planeOrientation, Equiv.refl_apply, z3, Int.cast_neg, x,y,s] at h ⊢
      dsimp
      rw [ite_eq_left h]
      ring
  · refine ⟨[.negate], normalized_regions L (by decide) (by decide) (by decide) hi hj h₂
      [.negate] x y (-s) ?_ ?_ ?_⟩
    all_goals
      intro z
      simp only [gap,planeOrientation,Equiv.trans_refl, Symmetry.plane,
        z3, Int.cast_neg, x,y,s] at h ⊢
      dsimp
      rw [ite_eq_right h]
      ring
  · refine ⟨[.swap], normalized_regions L (by decide) (by decide) (by decide) hi hj h₂
      [.swap] (-y) (-x) s ?_ ?_ ?_⟩
    all_goals
      intro z
      simp only [gap,planeOrientation,Equiv.trans_refl, Symmetry.plane,
        z3, Int.cast_neg, x,y,s] at h ⊢
      dsimp
      rw [ite_eq_left h]
      ring
  · refine ⟨[.negate,.swap], normalized_regions L (by decide) (by decide) (by decide) hi hj h₂
      [.negate,.swap] y x (-s) ?_ ?_ ?_⟩
    all_goals
      intro z
      simp only [gap,planeOrientation,Equiv.trans_refl, Symmetry.plane,
        z3, Int.cast_neg, x,y,s] at h ⊢
      dsimp
      rw [ite_eq_right h]
      ring

end JunctionTriangle

/-- The three-junction, three-inner-edge case of the actual no-chord geometry. -/
theorem Partitions.pinwheel_of_three_junctions {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (hp : Partitions n p) (hC : ¬ HasFullChord n p)
    (h3 : (junctionVertices n p 3).card = 3) (h4 : (junctionVertices n p 4).card = 0)
    (he : (innerEdges hp).card = 3) :
    ∃ g : List Symmetry, PinwheelTriangleRegions n (oriented p g) := by
  obtain ⟨T⟩ := hp.junction_triangle hn h3 h4 he
  obtain ⟨L⟩ := T.exists_labels
  exact JunctionTriangle.normalized_pinwheel hn h4 hC L

end D5.S3.Geometry.Polygons.Roldan.FourPiece
