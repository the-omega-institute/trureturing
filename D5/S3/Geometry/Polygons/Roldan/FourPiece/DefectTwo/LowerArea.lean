/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/LowerArea
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Clipped area computations for bounded sides. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.BoundsArea
import D5.S3.Geometry.Polygons.Roldan.FourPiece.ChordRegions

/-! Clipped area computations for bounded sides. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower
open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces (Axis)
open D5.S3.Geometry.Polygons.Roldan.Classification (side)

def clip (B : Bounds) (a : Axis) (t : ℤ) (u : Bool) : Bounds :=
  match a, u with
  | .x, false => { B with xhi := min B.xhi t }
  | .x, true => { B with xlo := max B.xlo t }
  | .y, false => { B with yhi := min B.yhi t }
  | .y, true => { B with ylo := max B.ylo t }
  | .sum, false => { B with shi := min B.shi t }
  | .sum, true => { B with slo := max B.slo t }

theorem clip_region (B : Bounds) (a : Axis) (t : ℤ) (u : Bool) :
    (clip B a t u).region = B.region ∩ side a t u := by
  ext z
  cases a <;> cases u <;>
    simp only [clip, Bounds.region, between, side, Axis.lower, Axis.upper, Axis.coord,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte,
      Int.cast_min, Int.cast_max, le_min_iff, max_le_iff] <;> tauto

def fastArea (B : Bounds) : ℤ :=
  if B.xlo ≤ B.xhi ∧ B.ylo ≤ B.yhi ∧ B.slo ≤ B.shi then
    rectanglePrefix B.xlo B.xhi B.ylo B.yhi B.shi -
      rectanglePrefix B.xlo B.xhi B.ylo B.yhi B.slo
  else 0

theorem fastArea_eq (B : Bounds) : fastArea B = B.area := by
  unfold fastArea
  split
  · rename_i h
    exact (bounds_area_prefix B h.1 h.2.1 h.2.2).symm
  · rename_i h
    have hE : B.cells = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      have hh := (B.mem_cells c).mp hc
      unfold Bounds.whole at hh
      exact h ⟨by omega, by omega, by omega⟩
    simp [Bounds.area, hE]

theorem piece_clip_area {p : Pieces4} {j : Fin 4} {B : Bounds}
    (h : piece p j = B.region) : area p j = fastArea B :=
  (area_of_region h).trans (fastArea_eq B).symm

def near (n A : ℤ) : Prop := -3 ≤ 2*A - 3*n^2 ∧ 2*A - 3*n^2 ≤ 3

instance (n A : ℤ) : Decidable (near n A) := by
  unfold near
  infer_instance

theorem near_piece {n : ℤ} {p : Pieces4} (_hn : 0 ≤ n) (hp : Partitions n p)
    (hd : defect p = 2) (j : Fin 4) : near n (area p j) := by
  have h := abs_le.mp (hp.area_mean_bound j)
  rw [hd] at h
  unfold near
  omega

def levelRange (n : ℤ) : List ℤ :=
  (List.range (2*n+1).toNat).map fun (i : ℕ) => (i : ℤ)-n

theorem mem_levelRange {n t : ℤ} (h₁ : -n ≤ t) (h₂ : t ≤ n) :
    t ∈ levelRange n := by
  unfold levelRange
  apply (List.mem_map (f := fun i : ℕ => (i : ℤ)-n)).mpr
  refine ⟨(t+n).toNat, List.mem_range.mpr ?_, ?_⟩
  · omega
  · omega

def axes : List Axis := [.x, .y, .sum]

theorem mem_axes (a : Axis) : a ∈ axes := by cases a <;> decide

def nearAt (n : ℤ) (B : Bounds) (a : Axis) (t : ℤ) (u : Bool) : Prop :=
  near n (fastArea (clip B a t u))

instance (n : ℤ) (B : Bounds) (a : Axis) (t : ℤ) (u : Bool) :
    Decidable (nearAt n B a t u) := by unfold nearAt; infer_instance

theorem clip_area_mono (B : Bounds) (a : Axis) (u : Bool) {t₁ t₂ : ℤ}
    (h : if u then t₂ ≤ t₁ else t₁ ≤ t₂) :
    fastArea (clip B a t₁ u) ≤ fastArea (clip B a t₂ u) := by
  rw [fastArea_eq, fastArea_eq]
  unfold Bounds.area
  apply Int.ofNat_le.mpr
  apply Finset.card_le_card
  intro c hc
  rw [Bounds.mem_cells] at hc ⊢
  cases a <;> cases u <;>
    simp only [clip, Bounds.whole, max_le_iff, le_min_iff] at hc ⊢ <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hc <;>
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem noNear_of_jump (n : ℤ) (B : Bounds) (a : Axis) (u : Bool) (s : ℤ)
    (lo : 2*fastArea (clip B a (if u then s+1 else s-1) u) - 3*n^2 < -3)
    (hi : 3 < 2*fastArea (clip B a s u) - 3*n^2)
    (t : ℤ) : ¬nearAt n B a t u := by
  rintro ⟨h₁,h₂⟩
  cases u
  · by_cases h : t ≤ s-1
    · have hM := clip_area_mono B a false h
      simp only [Bool.false_eq_true, ↓reduceIte] at lo
      omega
    · have hM := clip_area_mono B a false (show s ≤ t by omega)
      omega
  · by_cases h : s+1 ≤ t
    · have hM := clip_area_mono B a true h
      simp only [↓reduceIte] at lo
      omega
    · have hM := clip_area_mono B a true (show t ≤ s by omega)
      omega

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower
