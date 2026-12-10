/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathBanLayout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathBanLayout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Identify the two prohibition sweeps and the palette with the ordered suffix of every numbered graph. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathBanSweep

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathBanLayout
open KleinOctantSATPathBanSweep (batchRows edges stride offsets)
open KleinOctantSATPathStreamWriter (bans cycle)
open KleinOctantSATPathPassLayout (suffixRows)
open KleinOctantSATPathNumberedRows (banAxis)
set_option autoImplicit false

private theorem source (x p n : ℕ) : batchRows .source x p n=
    (List.range n).flatMap (fun t => bans (x+2*t) p (p+1)) := by
  induction n generalizing x with
  | zero => simp [batchRows]
  | succ n ih =>
    rw [batchRows,ih,show n+1=1+n by omega,List.range_add,List.flatMap_append,List.flatMap_map]
    simp only [show List.range 1=[0] by decide,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Nat.mul_zero,Nat.add_zero]
    apply congrArg₂ List.append
    · simp [edges,offsets,bans]
    · apply List.flatMap_congr
      intro t _
      rw [show x+stride .source+2*t=x+2*(1+t) by change x+2+2*t=_; omega]

private theorem sync (x p n : ℕ) : batchRows .sync x p n=
    (List.range (2*n)).flatMap (fun t => bans (x+2*t)
      (p+if t%2=0 then 2 else 0) (p+if t%2=1 then 2 else 1)) := by
  induction n generalizing x with
  | zero => simp [batchRows]
  | succ n ih =>
    rw [show 2*(n+1)=2+2*n by omega,List.range_add,List.flatMap_append,List.flatMap_map]
    simp only [show List.range 2=[0,1] by decide,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      batchRows,ih]
    apply congrArg₂ List.append
    · simp [edges,offsets,bans,Nat.add_assoc]
    · apply List.flatMap_congr
      intro t _
      rw [show x+stride .sync+2*t=x+2*(2+t) by change x+4+2*t=_; omega,
        show (2+t)%2=t%2 by omega]

abbrev palette (v m : ℕ) := 2*v+2*m+4*v

theorem ordered (v m : ℕ) : suffixRows v m=
    batchRows .source (2*v) (palette v m) m++
    (batchRows .sync (2*v+2*m) (palette v m) v++cycle (palette v m)) := by
  rw [source,sync,suffixRows]
  simp only [KleinOctantSATPathGraphFiles.pathCount,show 2*v+2*(m+2*v)=palette v m by unfold palette; omega,
    Nat.mul_comm v 2,List.range_add,List.flatMap_append,List.flatMap_map,List.append_assoc]
  apply congrArg₂ List.append
  · apply List.flatMap_congr
    intro t ht
    simp [banAxis,List.mem_range.mp ht]
  · apply congrArg (·++_)
    apply List.flatMap_congr
    intro t _
    simp only [banAxis,Nat.not_lt_of_ge (Nat.le_add_right ..),ite_false,Nat.add_sub_cancel_left]
    rw [show 2*v+2*(m+t)=2*v+2*m+2*t by omega]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathBanLayout
