/- GID: D5/S3/Geometry/AngularReadouts/BoxedSlotGraphReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BoxedSlotGraphReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Graph three-colorability reduces to the packed coordinate-box decision with a cap of linear binary length and three bounded coordinate fields as witnesses. -/
import D5.S3.Geometry.AngularReadouts.BoundedSlotDepth
import D5.S3.Geometry.AngularReadouts.SparseSlotGraphReduction

namespace D5.S3.Geometry.AngularReadouts.BoxedSlotGraphReduction
open BlueprintRayAddress ProjectiveRayTerminal FreeSlotPolynomial IntervalTape
open SparseSlotOrientations SparsePinnedRay SparseWindowWitness SparseSlotGraphReduction
open FixedSlotThreeColor
set_option autoImplicit false
variable {n : ℕ}

/-- The sparse construction and the length of a full address bound the same witness. -/
def width (n entries : ℕ) := min (bitBound n entries) (3*n+2)
def cap (n entries : ℕ) := 2^(width n entries)-1

private theorem depth_bits (ps : Pins n) (ws : List Window) (c : Fin 3) (r : Ray)
    (ok : verify ps ws c r=true) : (mass r).size≤3*n+2 := by
  obtain ⟨ks,read,_,_⟩ := (verify_iff ..).mp ok
  obtain ⟨len,eq⟩ := (primitive_iff ..).mp read
  let v := encode (IntervalBlueprintSlots.word ks)
  have down : mass (primitive v)≤mass v := by
    unfold mass primitive
    exact Nat.add_le_add (Nat.add_le_add (Nat.div_le_self ..) (Nat.div_le_self ..)) (Nat.div_le_self ..)
  have h := down.trans (BlueprintRayAddress.short_witness _)
  rw [len] at h
  rw [eq]
  apply Nat.size_le.mpr
  rw [pow_add]
  change mass (primitive v)<2^(3*n)*4
  have pos := Nat.two_pow_pos (3*n)
  omega

theorem cap_bits (n entries : ℕ) : (cap n entries).size≤width n entries := by
  apply Nat.size_le.mpr
  unfold cap
  have pos := Nat.two_pow_pos (width n entries)
  omega

/-- Passing from unbounded feasibility to this explicit binary box preserves
    every yes and no instance at every starting offset. -/
theorem sufficient (ps : Pins n) (ws : List Window) (c : Fin 3) (B : ℕ)
    (large : cap n (ws.length+ps.entries.length)≤B) :
    BoundedSlotDepth.feasible B ps ws c=true ↔ PartialSlotFeasibility.feasible ps.lookup ws := by
  rw [BoundedSlotDepth.feasible_iff]
  constructor
  · rintro ⟨r,_,ok⟩
    exact feasible_of_verify ps ws c r ok
  · intro yes
    obtain ⟨r,bits,ok⟩ := (short_ray_iff ps ws c).mp yes
    have both := (Nat.size_le.mp (le_min bits (depth_bits ps ws c r ok)))
    change mass r<2^(width n (ws.length+ps.entries.length)) at both
    unfold cap at large
    unfold mass at both
    refine ⟨r,?_,ok⟩
    change r.1≤B ∧ r.2.1≤B ∧ r.2.2≤B
    omega

/-- A witness for an arbitrary input box consists of three B.size-bit
    coordinate fields, checked by the packed reader at the binary depth. -/
theorem certificate (B : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) :
    BoundedSlotDepth.feasible B ps ws c=true ↔
      ∃ x y z : Fin (B+1), verify ps ws c (x.val,y.val,z.val)=true := by
  rw [BoundedSlotDepth.feasible_iff]
  constructor
  · rintro ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,yes⟩
    exact ⟨⟨x,Nat.lt_succ_of_le hx⟩,⟨y,Nat.lt_succ_of_le hy⟩,⟨z,Nat.lt_succ_of_le hz⟩,yes⟩
  · rintro ⟨x,y,z,yes⟩
    exact ⟨_,⟨Nat.le_of_lt_succ x.isLt,Nat.le_of_lt_succ y.isLt,Nat.le_of_lt_succ z.isLt⟩,yes⟩

variable {V : Type*} [DecidableEq V]

/-- Even with one fixed non-diagonal slot and zero-color windows the boxed
    language represents graph three-colorability with a linear number of cap bits. -/
theorem graph (s : Name) (off : PartialSlotFeasibility.delta s≠0) (es : List (V×V)) (c : Fin 3) :
    let out := tape s es
    let ps := full out.1 s
    let B := cap out.1 (out.2.length+ps.entries.length)
    (BoundedSlotDepth.feasible B ps out.2 c=true ↔ Colorable 3 es) ∧ B.size≤585*es.length+677 := by
  dsimp only
  refine ⟨(sufficient _ _ _ _ le_rfl).trans (hard s off es),?_⟩
  have frames := (resources s es).1
  exact (cap_bits ..).trans ((min_le_right ..).trans (by omega))

/-- Slots of order three, for example (2,5), use three frames and two
    windows per edge. Their binary coordinate cap needs at most 9|E|+2 bits. -/
theorem order_three (s : Name) (three : FixedSlotWalk.colors (PartialSlotFeasibility.delta s)=3)
    (es : List (V×V)) :
    let out := tape s es
    out.1=3*es.length ∧ out.2.length=2*es.length ∧
      (cap out.1 (out.2.length+(full out.1 s).entries.length)).size≤9*es.length+2 := by
  dsimp only
  simp only [tape,ite_eq_left three]
  change FixedSlotColoring.frameCount s es=_ ∧ (FixedSlotColoring.compile s es).length=_ ∧ _
  obtain ⟨frames,windows⟩ := FixedSlotColoring.size s es
  rw [three] at frames
  change FixedSlotColoring.frameCount s es=3*es.length at frames
  refine ⟨frames,windows,(cap_bits ..).trans ?_⟩
  apply le_trans (min_le_right ..)
  change 3*FixedSlotColoring.frameCount s es+2≤_
  omega

end D5.S3.Geometry.AngularReadouts.BoxedSlotGraphReduction
