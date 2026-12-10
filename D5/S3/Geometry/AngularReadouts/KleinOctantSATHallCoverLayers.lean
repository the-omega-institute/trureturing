/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallCoverLayers
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallCoverLayers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On Boolean matrices the deletion layers at minus one count vertex covers of each size. Triangular padded readings recover every such layer from doubled matrices with strictly Boolean entries. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallOracleEncoding

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallCoverLayers
set_option autoImplicit false

open Finset Polynomial KleinOctantSATBalancedCellPacking KleinOctantSATMultipleCutBudget
open KleinOctantSATHallEdgeSieve KleinOctantSATHallSieveInterpolation KleinOctantSATHallPaddedRectangles
open KleinOctantSATHallPaddedQueries KleinOctantSATHallThreshold
variable {n : ℕ}

def board (x : Bits n) : Board n := fun i j => bit x (i,j)
def Cover (x : Bits n) (D : Mask n) : Prop := ∀ p : Cell n, x p=true → Sum.inl p.1∈D ∨ Sum.inr p.2∈D

open scoped Classical in
noncomputable def covers (x : Bits n) := univ.filter (Cover x)

private theorem indicator (x : Bits n) (D : Mask n) :
    (maskProduct (board x) D).eval (-1) = if D∈covers x then 1 else 0 := by
  classical
  rw [maskProduct,eval_prod]
  by_cases h : Cover x D
  · rw [ite_eq_left (show D∈covers x by simpa [covers] using h)]
    apply prod_eq_one
    intro p hp
    have out := (mem_filter.mp hp).2
    cases v : x p with
    | false => simp [board,bit,v]
    | true => exact False.elim ((h p v).elim out.1 out.2)
  · rw [ite_eq_right (show D∉covers x by simpa [covers] using h)]
    unfold Cover at h
    push Not at h
    obtain ⟨p,v,hr,hc⟩ := h
    apply prod_eq_zero (show p∈survives D by simp [survives,hr,hc])
    simp [board,bit,v]

theorem layer (x : Bits n) (t : ℕ) :
    slice (board x) t (-1) = (((covers x).filter (fun D => D.card=t)).card:ℚ) := by
  classical
  rw [KleinOctantSATHallSieveInterpolation.slice]
  simp_rw [indicator]
  rw [sum_boole]
  congr 2
  ext D
  simp [mem_powersetCard,and_comm]

theorem total (x : Bits n) :
    ((covers x).card:ℚ)=1+∑ t ∈ range (2*n),slice (board x) t (-1) := by
  classical
  have lands (D : Mask n) (_ : D∈covers x) : D.card∈range (2*n+1) := by
    simpa [Vert,two_mul,Nat.lt_succ_iff] using D.card_le_univ
  have all := sum_fiberwise_of_maps_to lands (fun _ : Mask n => (1:ℚ))
  have full : ((covers x).filter (fun D => D.card=2*n))={univ} := by
    ext D
    have sz : (univ : Mask n).card=2*n := by simp [Vert,two_mul]
    rw [mem_filter,mem_singleton]
    constructor
    · intro h
      exact eq_of_subset_of_card_le (subset_univ _) (by omega)
    · rintro rfl; simp [Cover,covers,sz]
  simp only [sum_const,nsmul_one] at all
  rw [←all,sum_range_succ,full,card_singleton,Nat.cast_one,add_comm]
  simp_rw [layer]

def padded (x : Bits n) (d : ℕ) (c : Cell (n+n)) : Bool :=
  match number.symm c.1, number.symm c.2 with
  | .inl i, .inl j => x (i,j)
  | .inl _, .inr j => decide (d ≤ (number (Sum.inr j : Vert n)).val)
  | .inr i, .inl _ => decide (d ≤ (number (Sum.inl i : Vert n)).val)
  | .inr i, .inr j => decide (d ≤ (number (Sum.inl i : Vert n)).val ∨ d ≤ (number (Sum.inr j : Vert n)).val)

theorem binary (x : Bits n) (d : ℕ) :
    bit (padded x d) = entry (board x) (-1) (free n d) := by
  funext ⟨a,b⟩
  obtain ⟨i,rfl⟩ := number.surjective a
  obtain ⟨j,rfl⟩ := number.surjective b
  cases i with
  | inl i =>
    cases j with
    | inl j => cases eq : x (i,j) <;> simp [padded,bit,entry,core,allowedRow,allowedCol,board,eq]
    | inr j =>
      by_cases h : (number (Sum.inr j : Vert n)).val<d <;>
        simp [padded,bit,entry,core,allowedRow,allowedCol,free,h,not_le.mpr,le_of_not_gt]
  | inr i =>
    cases j with
    | inl j =>
      by_cases h : (number (Sum.inl i : Vert n)).val<d <;>
        simp [padded,bit,entry,core,allowedRow,allowedCol,free,h,not_le.mpr,le_of_not_gt]
    | inr j =>
      by_cases h : (number (Sum.inl i : Vert n)).val<d <;>
        by_cases k : (number (Sum.inr j : Vert n)).val<d <;>
        simp [padded,bit,entry,core,allowedRow,allowedCol,free,h,k,not_le.mpr,le_of_not_gt]

open scoped Classical in
/-- One count of boundary zero rectangles in the padded Boolean matrix. -/
noncomputable def reading (x : Bits n) (d : ℕ) : ℕ :=
  ((bank (n+n) n).filter (KleinOctantSATHallRectangles.Blank (padded x d))).card

theorem triangular_count (x : Bits n) {d : ℕ} (hd : d≤2*n) :
    (reading x d:ℚ) = ∑ t ∈ range d, (d.choose (t+1):ℚ)*slice (board x) t (-1) := by
  rw [←triangular (board x) (-1) hd,answer,←binary,counts,sub_sub_cancel]
  rfl


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallCoverLayers
