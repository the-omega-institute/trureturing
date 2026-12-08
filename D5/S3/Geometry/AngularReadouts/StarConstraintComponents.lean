/- GID: D5/S3/Geometry/AngularReadouts/StarConstraintComponents
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarConstraintComponents
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Merge the leaf labels of each binary constraint to compute the finest closed grouping for componentwise radius search. -/
import D5.S3.Geometry.AngularReadouts.GroupedStarRadii

namespace D5.S3.Geometry.AngularReadouts.StarConstraintComponents
open MixedStarGaps GroupedStarRadii EdgeBlockPaths PartialSlotFeasibility FixedSlotColoring
set_option autoImplicit false
variable {V K : Type} [DecidableEq V] [DecidableEq K]

/-- Capture the two old labels now. A later lookup of a leaf evaluates its old label once. -/
private def merge (g : V → V) (q : Check V) : V → V :=
  match q.src,q.dst with
  | some u,some v =>
    let a := g u
    let b := g v
    fun w => let z := g w; if z=a then b else z
  | _,_ => g

def labels : List (Check V) → V → V
  | [] => id
  | q::qs => merge (labels qs) q

private theorem preserves (g : V → V) (q : Check V) {u v : V} (h : g u = g v) :
    merge g q u = merge g q v := by
  obtain ⟨l,r,gap⟩ := q
  cases l <;> cases r <;> simp [merge,h]

omit [DecidableEq V] in
private theorem check_iff (g : V → K) (q : Check V) :
    samePart g q = true ↔ ∀ u v, q.src = some u → q.dst = some v → g u = g v := by
  obtain ⟨l,r,gap⟩ := q
  cases l <;> cases r <;> simp [samePart]

theorem closed (qs : List (Check V)) : ∀ q ∈ qs, samePart (labels qs) q = true := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    intro row mem
    rw [check_iff]
    intro u v hu hv
    rcases List.mem_cons.mp mem with rfl|tail
    · simp [labels,merge,hu,hv]
    · exact preserves _ _ ((check_iff _ _).mp (ih row tail) u v hu hv)

/-- Every closed grouping identifies any two leaves identified by this algorithm. -/
theorem finest (qs : List (Check V)) (g : V → K) (h : ∀ q ∈ qs, samePart g q = true) (u v : V)
    (joined : labels qs u = labels qs v) : g u = g v := by
  induction qs generalizing u v with
  | nil => exact congrArg g joined
  | cons q qs ih =>
    have old := ih (fun row mem => h row (List.mem_cons_of_mem _ mem))
    change merge (labels qs) q u = merge (labels qs) q v at joined
    cases ha : q.src with
    | none => exact old u v (by simpa [merge,ha] using joined)
    | some a =>
      cases hb : q.dst with
      | none => exact old u v (by simpa [merge,ha,hb] using joined)
      | some b =>
        have edge := (check_iff g q).mp (h q (List.mem_cons_self ..)) a b ha hb
        simp only [merge,ha,hb] at joined
        split at joined <;> split at joined
        · rename_i hu hv
          exact (old u a hu).trans (old v a hv).symm
        · rename_i hu _
          exact ((old u a hu).trans edge).trans (old b v joined)
        · rename_i _ hv
          exact ((old u b joined).trans edge.symm).trans (old v a hv).symm
        · exact old u v joined

def test (m : Mask) (ss : List (Spoke V)) :=
  grouped (labels (checks m ss 0 none)) m ss

theorem correct (m : Mask) (ss : List (Spoke V)) :
    test m ss = true ↔ feasible (n:=3*(ss.map ends).length) (fun i => m i.val) (compile threeSlot (ss.map ends)) :=
  split_correct _ m ss (closed _)

end D5.S3.Geometry.AngularReadouts.StarConstraintComponents
