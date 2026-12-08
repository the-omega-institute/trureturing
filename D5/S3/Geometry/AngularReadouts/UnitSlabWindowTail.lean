/- GID: D5/S3/Geometry/AngularReadouts/UnitSlabWindowTail
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitSlabWindowTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three terminal one-frame windows force every earlier gate of a unit-slab witness to use only its two in-plane axes, without prescribed slots or weights. -/
import D5.S3.Geometry.AngularReadouts.SparseEdgeSlotColoring
import D5.S3.Geometry.AngularReadouts.PrimitiveLiftParity

namespace D5.S3.Geometry.AngularReadouts.UnitSlabWindowTail
open BlueprintRayAddress IntervalSlotReader IntervalBlueprintSlots PrimitiveGateReduction
open SortedRayRecords ProjectiveRayTerminal GateOffsetRotation PlaneGateBlocks
set_option autoImplicit false

private def turn (c : Fin 3) (p : Ray) := ![p,cycle p,cycle (cycle p)] c
private def move (a : ℕ) (p : Ray) : Ray := match a with
  | 0 => (mass p,p.2)
  | 1 => (p.1,mass p,p.2.2)
  | 2 => (p.1,p.2.1,mass p)
  | _ => PrimitiveLiftParity.step 0 p

private theorem center (p : Ray) :
    PrimitiveLiftParity.step 0 (cycle p)=cycle (PrimitiveLiftParity.step 0 p) := by
  obtain ⟨x,y,z⟩ := p
  have bit : PrimitiveLiftParity.halve 0 (cycle (x,y,z))=PrimitiveLiftParity.halve 0 (x,y,z) := by
    simp only [PrimitiveLiftParity.halve,cycle,true_and,decide_eq_decide]
    omega
  simp only [PrimitiveLiftParity.step,bit]
  cases PrimitiveLiftParity.halve 0 (x,y,z) <;> simp [cycle,lift,Nat.add_comm]

private theorem digit_move (c : Fin 3) (d : Fin 4) (p : Ray) :
    let s := BlueprintWallProgram.step (0,c) d
    PrimitiveLiftParity.step d (turn s.2 p)=turn c (move (RetainedRayFrames.digit (0,c) d) p) := by
  fin_cases d
  · fin_cases c
    · rfl
    · exact center p
    · exact (center (cycle p)).trans (congrArg cycle (center p))
  all_goals fin_cases c <;>
    simp [turn,RetainedRayFrames.digit,BlueprintWallProgram.step,move,PrimitiveLiftParity.step,
      PrimitiveLiftParity.halve,lift,mass,cycle] <;> ac_rfl

private def applyGate (g : Gate) (p : Ray) :=
  move (g.val/16) (move (g.val/4%4) (move (g.val%4) p))

private theorem frame_move (g : Gate) (p : Ray) :
    let k := fromGate 0 g
    PrimitiveLiftParity.step k.1 (PrimitiveLiftParity.step k.2.1
      (PrimitiveLiftParity.step k.2.2 (turn (frameRead 0 k).2 p)))=applyGate g p := by
  let k := fromGate 0 g
  let a := (BlueprintWallProgram.step (0,0) k.1).2
  let b := (BlueprintWallProgram.step (0,a) k.2.1).2
  let c := (BlueprintWallProgram.step (0,b) k.2.2).2
  have digits : ∀ g : Gate, let k := fromGate 0 g
      let a := (BlueprintWallProgram.step (0,0) k.1).2
      let b := (BlueprintWallProgram.step (0,a) k.2.1).2
      RetainedRayFrames.digit (0,0) k.1=g.val/16 ∧ RetainedRayFrames.digit (0,a) k.2.1=g.val/4%4 ∧
      RetainedRayFrames.digit (0,b) k.2.2=g.val%4 ∧ (frameRead 0 k).2=(BlueprintWallProgram.step (0,b) k.2.2).2 := by decide
  obtain ⟨x,y,z,rot⟩ := digits g
  change (frameRead 0 k).2=c at rot
  change PrimitiveLiftParity.step k.1 (PrimitiveLiftParity.step k.2.1
      (PrimitiveLiftParity.step k.2.2 (turn (frameRead 0 k).2 p)))=_
  rw [rot,digit_move b k.2.2,digit_move a k.2.1,digit_move 0 k.1]
  change move (RetainedRayFrames.digit (0,0) k.1) (move (RetainedRayFrames.digit (0,a) k.2.1)
    (move (RetainedRayFrames.digit (0,b) k.2.2) p))=_
  rw [x,y,z]; rfl

private theorem prepend (g : Gate) (gs : List Gate) :
    address 0 (g::gs)=applyGate g (address 0 gs) := by
  have rotate (c : Fin 3) : address c gs=turn c (address 0 gs) := by
    fin_cases c
    · rfl
    · exact address_succ gs 0
    · exact (address_succ gs 1).trans (congrArg cycle (address_succ gs 0))
  let k := fromGate 0 g
  let c := (frameRead 0 k).2
  change primitive (encode (word (blocksFor 0 (g::gs))))=_
  rw [←PrimitiveLiftParity.word]
  change PrimitiveLiftParity.step k.1 (PrimitiveLiftParity.step k.2.1 (PrimitiveLiftParity.step k.2.2
    ((word (blocksFor c gs)).foldr PrimitiveLiftParity.step (1,1,1))))=_
  rw [PrimitiveLiftParity.word]
  change PrimitiveLiftParity.step k.1 (PrimitiveLiftParity.step k.2.1 (PrimitiveLiftParity.step k.2.2
    (address c gs)))=_
  rw [rotate]; exact frame_move g _

/-- A positive primitive ray has at most one unit coordinate under these pair-sum bounds. -/
private def isolated (p : Ray) := positive p ∧ 3≤p.1+p.2.1 ∧ 3≤p.2.1+p.2.2 ∧ 3≤p.2.2+p.1

private theorem move_law (a : ℕ) (p : Ray) (start : isolated p) :
    isolated (move a p) ∧ ((move a p).2.2≤1 → p.2.2≤1 ∧ a≤1) := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨⟨px,py,pz⟩,s,t,u⟩ := start
  change 3≤x+y at s
  change 3≤y+z at t
  change 3≤z+x at u
  change 0<x at px; change 0<y at py; change 0<z at pz
  match a with
  | 0 | 1 | 2 =>
    all_goals (simp [move,isolated,positive,mass]; omega)
  | a+3 =>
    by_cases par : x%2=y%2 ∧ y%2=z%2
    · simp [move,PrimitiveLiftParity.step,PrimitiveLiftParity.halve,par,isolated,positive,lift]; omega
    · simp [move,PrimitiveLiftParity.step,PrimitiveLiftParity.halve,par,isolated,positive,lift]; omega

private theorem gate_law (g : Gate) (p : Ray) (h : isolated p) :
    isolated (applyGate g p) ∧ ((applyGate g p).2.2≤1 → p.2.2≤1 ∧ planeGate g) := by
  have l := move_law (g.val%4) p h
  have m := move_law (g.val/4%4) _ l.1
  have f := move_law (g.val/16) _ m.1
  refine ⟨f.1,?_⟩
  intro z
  obtain ⟨mid,a⟩ := f.2 z
  obtain ⟨low,b⟩ := m.2 mid
  obtain ⟨tail,c⟩ := l.2 low
  have tab : ∀ g : Gate, g.val/16≤1 → g.val/4%4≤1 → g.val%4≤1 → planeGate g := by decide
  exact ⟨tail,tab g a b c⟩

private theorem backward (xs ys : List Gate) (h : isolated (address 0 ys)) :
    isolated (address 0 (xs++ys)) ∧ ((address 0 (xs++ys)).2.2≤1 →
      (address 0 ys).2.2≤1 ∧ ∀ g∈xs, planeGate g) := by
  induction xs with
  | nil => simpa using h
  | cons g xs ih =>
    have step := gate_law g _ ih.1
    rw [List.cons_append,prepend]
    refine ⟨step.1,fun z => ?_⟩
    obtain ⟨le,head⟩ := step.2 z
    obtain ⟨slab,tail⟩ := ih.2 le
    exact ⟨slab,List.forall_mem_cons.mpr ⟨head,tail⟩⟩

private def outer (i : Fin 7) : Gate := ⟨9*i.val+3,by have := i.isLt; omega⟩
private def middle (i : Fin 8) : Gate := ⟨9*i.val,by have := i.isLt; omega⟩

private theorem suffix_table : ∀ (i : Fin 7) (j : Fin 8) (k : Fin 7),
    isolated (applyGate (outer i) (applyGate (middle j) (applyGate (outer k) (1,1,1)))) := by
  unfold isolated positive
  decide +kernel

theorem forces_plane (xs : List Gate) (a b c : Gate)
    (ra : modNine a=3) (rb : modNine b=0) (rc : modNine c=3)
    (slab : (address 0 (xs++[a,b,c])).2.2≤1) : ∀ g ∈ xs, planeGate g := by
  have out (g : Gate) (r : modNine g=3) : ∃ i, g=outer i := by
    have h : g.val%9=3 := congrArg Fin.val r
    exact ⟨⟨g.val/9,by have := g.isLt; omega⟩,Fin.ext (by dsimp [outer]; omega)⟩
  have mid (g : Gate) (r : modNine g=0) : ∃ i, g=middle i := by
    have h : g.val%9=0 := congrArg Fin.val r
    exact ⟨⟨g.val/9,by have := g.isLt; omega⟩,Fin.ext (by dsimp [middle]; omega)⟩
  obtain ⟨i,ha⟩ := out a ra
  obtain ⟨j,hb⟩ := mid b rb
  obtain ⟨k,hc⟩ := out c rc
  apply ((backward xs _ ?_).2 slab).2
  rw [ha,hb,hc]
  simp only [prepend]
  exact suffix_table i j k

end D5.S3.Geometry.AngularReadouts.UnitSlabWindowTail
