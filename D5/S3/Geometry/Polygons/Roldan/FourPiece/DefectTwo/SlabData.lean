/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/SlabData
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/SideTwo.no_balanced_four_cover; instance=D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/SideTwo.sideTwoEnumeration
   digest: The candidate cell sets for a balanced side-two cover. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SlabFinite
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CoverSearch

/-! The candidate cell sets for a balanced side-two cover. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Slab
open D5.S3.Geometry.Polygons.Roldan.Lattice

def shape_0 : List Cell := [⟨-2,-1,true⟩,⟨-2,0,false⟩,⟨-2,0,true⟩,⟨-2,1,false⟩,⟨-2,1,true⟩]
def shape_1 : List Cell := [⟨-2,-1,true⟩,⟨-2,0,false⟩,⟨-2,0,true⟩,⟨-2,1,false⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩]
def shape_2 : List Cell := [⟨-2,-1,true⟩,⟨-2,0,false⟩,⟨-2,0,true⟩,⟨-1,-2,true⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩]
def shape_3 : List Cell := [⟨-2,-1,true⟩,⟨-2,0,false⟩,⟨-2,0,true⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩]
def shape_4 : List Cell := [⟨-2,-1,true⟩,⟨-2,0,false⟩,⟨-2,0,true⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩]
def shape_5 : List Cell := [⟨-2,-1,true⟩,⟨-2,0,false⟩,⟨-2,0,true⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨0,-1,false⟩]
def shape_6 : List Cell := [⟨-2,-1,true⟩,⟨-2,0,false⟩,⟨-1,-2,true⟩,⟨-1,-1,false⟩,⟨0,-2,false⟩]
def shape_7 : List Cell := [⟨-2,-1,true⟩,⟨-1,-2,true⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨0,-2,false⟩,⟨0,-2,true⟩,⟨0,-1,false⟩]
def shape_8 : List Cell := [⟨-2,-1,true⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩]
def shape_9 : List Cell := [⟨-2,-1,true⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨1,-1,false⟩]
def shape_10 : List Cell := [⟨-2,-1,true⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨1,-1,false⟩,⟨1,-1,true⟩]
def shape_11 : List Cell := [⟨-2,0,false⟩,⟨-2,0,true⟩,⟨-2,1,false⟩,⟨-2,1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨-1,1,false⟩]
def shape_12 : List Cell := [⟨-2,0,false⟩,⟨-2,0,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨0,0,false⟩]
def shape_13 : List Cell := [⟨-2,0,false⟩,⟨-2,0,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨0,0,false⟩,⟨0,0,true⟩]
def shape_14 : List Cell := [⟨-2,0,false⟩,⟨-2,0,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨1,0,false⟩]
def shape_15 : List Cell := [⟨-2,0,true⟩,⟨-2,1,false⟩,⟨-2,1,true⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨-1,1,false⟩]
def shape_16 : List Cell := [⟨-2,0,true⟩,⟨-2,1,false⟩,⟨-2,1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨-1,1,false⟩]
def shape_17 : List Cell := [⟨-2,0,true⟩,⟨-2,1,false⟩,⟨-2,1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨-1,1,false⟩,⟨-1,1,true⟩]
def shape_18 : List Cell := [⟨-2,0,true⟩,⟨-2,1,false⟩,⟨-2,1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨-1,1,false⟩,⟨0,0,false⟩]
def shape_19 : List Cell := [⟨-2,0,true⟩,⟨-2,1,false⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨0,-2,true⟩,⟨0,-1,false⟩]
def shape_20 : List Cell := [⟨-2,0,true⟩,⟨-2,1,false⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨0,-2,true⟩,⟨0,-1,false⟩,⟨1,-2,false⟩]
def shape_21 : List Cell := [⟨-2,0,true⟩,⟨-2,1,false⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨0,-1,false⟩]
def shape_22 : List Cell := [⟨-2,0,true⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩]
def shape_23 : List Cell := [⟨-2,0,true⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨0,-2,true⟩,⟨0,-1,false⟩]
def shape_24 : List Cell := [⟨-2,0,true⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨0,-2,true⟩,⟨0,-1,false⟩,⟨1,-2,false⟩]
def shape_25 : List Cell := [⟨-2,0,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨0,0,false⟩,⟨0,0,true⟩]
def shape_26 : List Cell := [⟨-2,0,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨1,0,false⟩]
def shape_27 : List Cell := [⟨-2,1,false⟩,⟨-2,1,true⟩,⟨-1,1,false⟩,⟨-1,1,true⟩,⟨0,1,false⟩]
def shape_28 : List Cell := [⟨-2,1,true⟩,⟨-1,0,true⟩,⟨-1,1,false⟩,⟨-1,1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨0,1,false⟩]
def shape_29 : List Cell := [⟨-2,1,true⟩,⟨-1,0,true⟩,⟨-1,1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩]
def shape_30 : List Cell := [⟨-2,1,true⟩,⟨-1,0,true⟩,⟨-1,1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨1,-2,true⟩,⟨1,-1,false⟩]
def shape_31 : List Cell := [⟨-2,1,true⟩,⟨-1,0,true⟩,⟨-1,1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨1,-1,false⟩]
def shape_32 : List Cell := [⟨-1,-2,true⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩]
def shape_33 : List Cell := [⟨-1,-2,true⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨-1,1,false⟩]
def shape_34 : List Cell := [⟨-1,-2,true⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨-1,1,false⟩,⟨-1,1,true⟩]
def shape_35 : List Cell := [⟨-1,-2,true⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨0,-2,false⟩,⟨0,-2,true⟩,⟨0,-1,false⟩]
def shape_36 : List Cell := [⟨-1,-2,true⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨0,-2,false⟩,⟨0,-2,true⟩,⟨0,-1,false⟩]
def shape_37 : List Cell := [⟨-1,-2,true⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨0,-2,false⟩,⟨0,-2,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩]
def shape_38 : List Cell := [⟨-1,-2,true⟩,⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨0,-2,false⟩,⟨0,-2,true⟩,⟨0,-1,false⟩,⟨1,-2,false⟩]
def shape_39 : List Cell := [⟨-1,-2,true⟩,⟨0,-2,false⟩,⟨0,-2,true⟩,⟨1,-2,false⟩,⟨1,-2,true⟩]
def shape_40 : List Cell := [⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨-1,1,false⟩]
def shape_41 : List Cell := [⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨-1,1,false⟩,⟨-1,1,true⟩]
def shape_42 : List Cell := [⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩]
def shape_43 : List Cell := [⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨1,-1,false⟩]
def shape_44 : List Cell := [⟨-1,-1,false⟩,⟨-1,-1,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨1,-1,false⟩,⟨1,-1,true⟩]
def shape_45 : List Cell := [⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨-1,1,false⟩,⟨-1,1,true⟩]
def shape_46 : List Cell := [⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨-1,1,false⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩]
def shape_47 : List Cell := [⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨0,-2,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩]
def shape_48 : List Cell := [⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩]
def shape_49 : List Cell := [⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩]
def shape_50 : List Cell := [⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨-1,0,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨1,-1,false⟩]
def shape_51 : List Cell := [⟨-1,-1,true⟩,⟨-1,0,false⟩,⟨0,-2,true⟩,⟨0,-1,false⟩,⟨1,-2,false⟩]
def shape_52 : List Cell := [⟨-1,-1,true⟩,⟨0,-2,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨1,-2,false⟩,⟨1,-2,true⟩,⟨1,-1,false⟩]
def shape_53 : List Cell := [⟨-1,-1,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨1,-1,false⟩,⟨1,-1,true⟩]
def shape_54 : List Cell := [⟨-1,0,false⟩,⟨-1,0,true⟩,⟨-1,1,false⟩,⟨-1,1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨0,1,false⟩]
def shape_55 : List Cell := [⟨-1,0,false⟩,⟨-1,0,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨1,0,false⟩]
def shape_56 : List Cell := [⟨-1,0,true⟩,⟨-1,1,false⟩,⟨-1,1,true⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨0,1,false⟩]
def shape_57 : List Cell := [⟨-1,0,true⟩,⟨-1,1,false⟩,⟨-1,1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨0,1,false⟩]
def shape_58 : List Cell := [⟨-1,0,true⟩,⟨-1,1,false⟩,⟨-1,1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨0,1,false⟩,⟨1,0,false⟩]
def shape_59 : List Cell := [⟨-1,0,true⟩,⟨-1,1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨1,-2,true⟩,⟨1,-1,false⟩]
def shape_60 : List Cell := [⟨-1,0,true⟩,⟨-1,1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨1,-1,false⟩]
def shape_61 : List Cell := [⟨-1,0,true⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨1,-1,false⟩,⟨1,-1,true⟩,⟨1,0,false⟩]
def shape_62 : List Cell := [⟨-1,0,true⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨1,-2,true⟩,⟨1,-1,false⟩]
def shape_63 : List Cell := [⟨-1,1,true⟩,⟨0,0,true⟩,⟨0,1,false⟩,⟨1,-1,true⟩,⟨1,0,false⟩]
def shape_64 : List Cell := [⟨0,-2,false⟩,⟨0,-2,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩]
def shape_65 : List Cell := [⟨0,-2,false⟩,⟨0,-2,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩]
def shape_66 : List Cell := [⟨0,-2,false⟩,⟨0,-2,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨0,1,false⟩]
def shape_67 : List Cell := [⟨0,-2,false⟩,⟨0,-2,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨1,-2,false⟩,⟨1,-2,true⟩,⟨1,-1,false⟩]
def shape_68 : List Cell := [⟨0,-2,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩]
def shape_69 : List Cell := [⟨0,-2,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨0,1,false⟩]
def shape_70 : List Cell := [⟨0,-2,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨1,-2,false⟩,⟨1,-2,true⟩,⟨1,-1,false⟩]
def shape_71 : List Cell := [⟨0,-2,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨1,-2,false⟩,⟨1,-2,true⟩,⟨1,-1,false⟩]
def shape_72 : List Cell := [⟨0,-2,true⟩,⟨0,-1,false⟩,⟨0,-1,true⟩,⟨1,-2,false⟩,⟨1,-2,true⟩,⟨1,-1,false⟩,⟨1,-1,true⟩]
def shape_73 : List Cell := [⟨0,-1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨0,1,false⟩]
def shape_74 : List Cell := [⟨0,-1,false⟩,⟨0,-1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨1,-1,false⟩,⟨1,-1,true⟩,⟨1,0,false⟩]
def shape_75 : List Cell := [⟨0,-1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨0,1,false⟩,⟨1,-1,false⟩,⟨1,-1,true⟩,⟨1,0,false⟩]
def shape_76 : List Cell := [⟨0,-1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨1,-2,true⟩,⟨1,-1,false⟩,⟨1,-1,true⟩,⟨1,0,false⟩]
def shape_77 : List Cell := [⟨0,-1,true⟩,⟨0,0,false⟩,⟨0,0,true⟩,⟨1,-1,false⟩,⟨1,-1,true⟩,⟨1,0,false⟩]
def shape_78 : List Cell := [⟨1,-2,false⟩,⟨1,-2,true⟩,⟨1,-1,false⟩,⟨1,-1,true⟩,⟨1,0,false⟩]

def candidates : List (List Cell) := [
  shape_0, shape_1, shape_2, shape_3, shape_4, shape_5, shape_6, shape_7, shape_8, shape_9,
  shape_10, shape_11, shape_12, shape_13, shape_14, shape_15, shape_16, shape_17, shape_18, shape_19,
  shape_20, shape_21, shape_22, shape_23, shape_24, shape_25, shape_26, shape_27, shape_28, shape_29,
  shape_30, shape_31, shape_32, shape_33, shape_34, shape_35, shape_36, shape_37, shape_38, shape_39,
  shape_40, shape_41, shape_42, shape_43, shape_44, shape_45, shape_46, shape_47, shape_48, shape_49,
  shape_50, shape_51, shape_52, shape_53, shape_54, shape_55, shape_56, shape_57, shape_58, shape_59,
  shape_60, shape_61, shape_62, shape_63, shape_64, shape_65, shape_66, shape_67, shape_68, shape_69,
  shape_70, shape_71, shape_72, shape_73, shape_74, shape_75, shape_76, shape_77, shape_78]

def firstChoices : List (List Cell) := [shape_0, shape_1, shape_2, shape_3, shape_4, shape_5, shape_6, shape_7, shape_8, shape_9, shape_10]

def rowCheck (table : List (List Cell)) (X Y : ℤ × ℤ) : Bool :=
  intervalList.all fun S =>
    let cs := slabCells (box X Y S)
    connectedCheck cs && decide (5 ≤ cs.length ∧ cs.length ≤ 7 → cs ∈ table)

theorem rowCheck_sound {table : List (List Cell)} {X Y S : ℤ × ℤ}
    (h : rowCheck table X Y = true) (hS : S ∈ intervalList) :
    connectedCheck (slabCells (box X Y S)) = true ∧
      (5 ≤ (slabCells (box X Y S)).length ∧ (slabCells (box X Y S)).length ≤ 7 →
        slabCells (box X Y S) ∈ table) := by
  unfold rowCheck at h
  have hS := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h S hS)
  exact ⟨hS.1, of_decide_eq_true hS.2⟩


/-- A slab table checked for each pair of axial intervals. -/
structure SlabEnumeration where
  table : List (List Cell)
  checked : ∀ X ∈ intervalList, ∀ Y ∈ intervalList, rowCheck table X Y = true

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Slab
