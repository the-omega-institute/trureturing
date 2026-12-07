/- GID: D5/S3/Geometry/AngularReadouts/IntervalRayColoring
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalRayColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Contiguous retained windows constrain differences of ternary prefixes; a balanced bridge and an adjacent native frame impose a forbidden color difference. -/
import D5.S3.Geometry.AngularReadouts.RetainedRayFrames

namespace D5.S3.Geometry.AngularReadouts.IntervalRayColoring
open RetainedRayFrames
set_option autoImplicit false

def bit (x : Bool) : Fin 3 := if x then 1 else 0
def count (xs : List Bool) : Fin 3 := (xs.map bit).sum
def obs (s : Fin 3) : Fin 9 := if s=0 then 1 else if s=1 then 4 else 7

private theorem next : ∀ (s : Fin 3) (x : Bool),
    64 * obs s + (if x then 21 else 0) = obs (s+bit x) := by decide

theorem fold_count (xs : List Bool) (s : Fin 3) :
    xs.foldl (fun (q : Fin 9) b => 64*q + (if b then 21 else 0)) (obs s) = obs (s+count xs) := by
  induction xs generalizing s with
  | nil => simp [count]
  | cons x xs ih =>
    rw [List.foldl_cons, next s x, ih]
    simp [count,add_assoc]

theorem interval (left window : List Bool) :
    residue window = obs (count (left++window) - count left) := by
  have h := fold_count window 0
  simpa [residue,count,add_comm,obs] using h

theorem adjacent_count : ∀ u v banned : Fin 3,
    (Finset.univ.filter (fun x : Bool => u + bit x = v + (2-banned))).card =
      (if v-u=banned then 0 else 1) := by decide

/-- Each change to a specified color landmark has the same multiplicity even
    when preceded by a different landmark. -/
theorem jump_count (fromColor toColor : Fin 3) :
    (Finset.univ.filter (fun x : Fin 6 → Bool =>
      decide (bridgeOK x (toColor-fromColor)))).card = 2 :=
  bridge_count _

/-- With both endpoints restricted to Boolean colors, inequality gives the
    complementary color. Color of the second variable after complementation
    minus the first variable's color equals two exactly on a conflict. -/
theorem complement : ∀ x y, bit x ≠ bit y ↔ y = !x := by decide

theorem conflict : ∀ x y, bit (!y) - bit x = 2 ↔ (x && y) = true := by decide

end D5.S3.Geometry.AngularReadouts.IntervalRayColoring
