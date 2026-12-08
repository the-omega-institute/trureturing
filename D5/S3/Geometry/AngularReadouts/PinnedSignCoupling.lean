/- GID: D5/S3/Geometry/AngularReadouts/PinnedSignCoupling
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PinnedSignCoupling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two nonadjacent unpinned leaves impose incompatible signs on shared pinned leaves in a four-edge alternating-star instance. -/
import D5.S3.Geometry.AngularReadouts.GroupedStarRadii
import D5.S3.Geometry.AngularReadouts.StarCutWords

namespace D5.S3.Geometry.AngularReadouts.PinnedSignCoupling
open MixedStarGaps EdgeBlockPaths FreeSlotPolynomial PartialSlotFeasibility FixedSlotColoring
open StarCutWords
set_option autoImplicit false

/-- Hole a is joined successively to pinned leaves 2 and 3. -/
def group (a : Fin 4) : List (Spoke (Fin 4)) := [(false,a),(true,2),(false,a),(true,3)]

def firstMask (j : ℕ) : Option Name :=
  match j%6 with
  | 2 => none
  | 5 => some unit
  | _ => some zero

def secondMask (j : ℕ) : Option Name := if j=9 then some (cross true) else firstMask j

def fullMask (j : ℕ) : Option Name := if j<12 then firstMask j else secondMask (j-12)

def accepts (m : Mask) (ss : List (Spoke (Fin 4))) : Prop :=
  feasible (n:=3*(ss.map ends).length) (fun i => m i.val) (compile threeSlot (ss.map ends))

theorem holes_and_edges :
    let ss := group 0 ++ group 1
    UnpinnedStarRadii.holes fullMask ss = [0,1] ∧
    (checks fullMask ss 0 none).all (fun q =>
      !((q.src == some 0 && q.dst == some 1) || (q.src == some 1 && q.dst == some 0))) = true := by
  decide

theorem incompatible : accepts firstMask (group 0) ∧ accepts secondMask (group 1) ∧
    ¬ accepts fullMask (group 0 ++ group 1) := by
  simp only [accepts,MixedStarGaps.native]
  constructor
  · refine ⟨fun _ => 1,?_⟩
    simp only [group,checks,ends,List.forall_mem_cons,List.not_mem_nil,false_implies]
    repeat' apply And.intro
    all_goals first | exact fun _ => True.intro | unfold passes; decide
  constructor
  · refine ⟨fun v => if v = 3 then -1 else 1,?_⟩
    simp only [group,checks,ends,List.forall_mem_cons,List.not_mem_nil,false_implies]
    repeat' apply And.intro
    all_goals first | exact fun _ => True.intro | unfold passes; decide
  · rintro ⟨c,h⟩
    let qs := checks fullMask (group 0 ++ group 1) 0 none
    have atIndex (j : Fin qs.length) := h _ (List.get_mem qs j)
    have flat : ∀ x : Fin 9, allows (.two (some zero) (some zero)) x ↔ x=0 := by decide
    have apart : ¬ allows (.two (some (cross true)) (some zero)) 0 := by decide
    have hAU : allows (.two (some zero) (some zero)) (c 2-c 0) := atIndex ⟨1,by change 1 < 15; decide⟩
    have hAV : allows (.two (some zero) (some zero)) (c 3-c 0) := atIndex ⟨5,by change 5 < 15; decide⟩
    have hBU : allows (.two (some zero) (some zero)) (c 2-c 1) := atIndex ⟨9,by change 9 < 15; decide⟩
    have hBV : allows (.two (some (cross true)) (some zero)) (c 3-c 1) := atIndex ⟨13,by change 13 < 15; decide⟩
    have eq := (sub_eq_zero.mp ((flat _).mp hAV)).trans
      ((sub_eq_zero.mp ((flat _).mp hAU)).symm.trans (sub_eq_zero.mp ((flat _).mp hBU)))
    exact apart (by simpa only [eq,sub_self] using hBV)

end D5.S3.Geometry.AngularReadouts.PinnedSignCoupling
