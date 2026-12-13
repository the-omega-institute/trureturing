/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CutCertificates
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/LowerPell.pell_of_lower_sides; instance=D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CutCertificates.smallCuts5
   digest: Sound finite tests for the cuts on bounded sides. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.LowerArea
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.OffCenter

/-! Sound finite tests for the cuts on bounded sides. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower
open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces (Axis)
open D5.S3.Geometry.Polygons.Roldan.Classification (side)

def capArea (n k : ℤ) : ℤ := (2*n-k)^2 - n^2

def fits (n k A : ℤ) : Prop :=
  near n A ∧ A ≤ capArea n k + 2 ∧ capArea n k ≤ A + 2

instance (n k A : ℤ) : Decidable (fits n k A) := by unfold fits; infer_instance

def smallCutCheck (n k : ℤ) (a : Axis) (u : Bool) : Bool :=
  let B := capComplement n k
  (levelRange n).all fun t =>
    if nearAt n B a t u then
      let R := clip B a t (!u)
      axes.all fun b => (levelRange n).all fun l =>
        !(decide (fits n k (fastArea (clip R b l false))) &&
          decide (fits n k (fastArea (clip R b l true))))
    else true

theorem smallCutCheck_sound (n k : ℤ) (a : Axis) (u : Bool)
    (h : smallCutCheck n k a u = true) (t l : ℤ) (b : Axis)
    (ht : t ∈ levelRange n) (hl : l ∈ levelRange n)
    (hA : nearAt n (capComplement n k) a t u)
    (hB : fits n k (fastArea (clip (clip (capComplement n k) a t (!u)) b l false)))
    (hC : fits n k (fastArea (clip (clip (capComplement n k) a t (!u)) b l true))) : False := by
  unfold smallCutCheck at h
  have h₁ := List.all_eq_true.mp h t ht
  rw [ite_eq_left hA] at h₁
  have h₂ := List.all_eq_true.mp (List.all_eq_true.mp h₁ b (mem_axes b)) l hl
  simp [hB,hC] at h₂

def yA (B : Bounds) (x y : ℤ) (o : Bool) :=
  clip (clip B .y y (!o)) .sum (x+y) (!o)

def yB (B : Bounds) (x y : ℤ) (o : Bool) :=
  clip (clip B .x x o) .sum (x+y) o

def yC (B : Bounds) (x y : ℤ) (o : Bool) :=
  clip (clip B .x x (!o)) .y y o

def smallYCheck (n k : ℤ) (o : Bool) : Bool :=
  let B := capComplement n k
  (levelRange n).all fun y => (levelRange n).all fun x =>
    !(decide (near n (fastArea (yC B x y o))) &&
      decide (near n (fastArea (yB B x y o))) &&
      decide (near n (fastArea (yA B x y o))))

theorem smallYCheck_sound (n k : ℤ) (o : Bool)
    (h : smallYCheck n k o = true) (x y : ℤ)
    (hx : x ∈ levelRange n) (hy : y ∈ levelRange n)
    (hA : near n (fastArea (yA (capComplement n k) x y o)))
    (hB : near n (fastArea (yB (capComplement n k) x y o)))
    (hC : near n (fastArea (yC (capComplement n k) x y o))) : False := by
  unfold smallYCheck at h
  have h₁ := List.all_eq_true.mp (List.all_eq_true.mp h y hy) x hx
  simp [hA,hB,hC] at h₁


/-- Checked first-cut and Y-junction inputs for one cap complement. -/
structure SmallCuts (n k : ℤ) where
  vertical : ∀ u : Bool, smallCutCheck n k .x u = true
  diagonal : ∀ u : Bool, smallCutCheck n k .sum u = true
  junction : ∀ o : Bool, smallYCheck n k o = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def smallCuts5 : SmallCuts 5 2 where
  vertical := by intro u; cases u <;> decide +kernel
  diagonal := by intro u; cases u <;> decide +kernel
  junction := by intro u; cases u <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def smallCuts7 : SmallCuts 7 3 where
  vertical := by intro u; cases u <;> decide +kernel
  diagonal := by intro u; cases u <;> decide +kernel
  junction := by intro u; cases u <;> decide +kernel

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower
