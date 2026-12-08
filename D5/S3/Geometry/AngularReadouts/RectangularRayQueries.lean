/- GID: D5/S3/Geometry/AngularReadouts/RectangularRayQueries
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RectangularRayQueries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rectangular feasibility rotates with the starting offset. Two single-frame instances have identical cube answers at every cap and different answers for the same rectangle. -/
import D5.S3.Geometry.AngularReadouts.BoxWitnessSearch
import D5.S3.Geometry.AngularReadouts.GateOffsetRotation

namespace D5.S3.Geometry.AngularReadouts.RectangularRayQueries
open BlueprintRayAddress ProjectiveRayTerminal SortedRayRecords IntervalBlueprintSlots
open PrimitiveGateReduction SparsePinnedRay SparseSlotOrientations BoxWitnessSearch IntervalSlotReader
open IntervalTape GateOffsetRotation FreeSlotPolynomial
set_option autoImplicit false
variable {n : ℕ}

private theorem inverse (ks : List Block) (c : Fin 3) : blocksFor c (gates c ks)=ks := by
  have undo : ∀ (c : Fin 3) (b : Block), fromGate c (frameRead c b).1=b := by decide
  induction ks generalizing c with
  | nil => rfl
  | cons k ks ih => simp [blocksFor,gates,undo,ih]

theorem gate_witness (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray) :
    verify ps ws c p=true ↔ ∃ gs : List Gate, gs.length=n ∧ p=address c gs ∧
      SlotCompletion.tests gs ws ∧ ∀ x ∈ ps.entries, (gs[x.1.val]?).map slot=some (readName x.2) := by
  rw [verify_iff]
  constructor
  · rintro ⟨ks,read,pass,pins⟩
    obtain ⟨len,eq⟩ := (primitive_iff ..).mp read
    rw [word_size] at len
    exact ⟨gates c ks,by rw [gates_length]; omega,by simpa only [address,inverse] using eq,pass,pins⟩
  · rintro ⟨gs,len,rfl,pass,pins⟩
    refine ⟨blocksFor c gs,(primitive_iff ..).mpr ⟨by rw [size,len],rfl⟩,?_,?_⟩ <;>
      simpa only [gates_blocksFor] using (by first | exact pass | exact pins)

theorem rotate (ps : Pins n) (ws : List Window) (c : Fin 3) (b : Ray) :
    rectangular ps ws (c+1) (cycle b)=rectangular ps ws c b := by
  apply Bool.eq_iff_iff.mpr
  rw [accepts,accepts]
  have order (p q : Ray) : cycle p≤cycle q ↔ p≤q :=
    ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩
  constructor
  · rintro ⟨p,le,ok⟩
    obtain ⟨gs,len,rfl,pass,pins⟩ := (gate_witness ..).mp ok
    rw [address_succ,order] at le
    exact ⟨_,le,(gate_witness ..).mpr ⟨gs,len,rfl,pass,pins⟩⟩
  · rintro ⟨p,le,ok⟩
    obtain ⟨gs,len,rfl,pass,pins⟩ := (gate_witness ..).mp ok
    refine ⟨address (c+1) gs,?_,(gate_witness ..).mpr ⟨gs,len,rfl,pass,pins⟩⟩
    rw [address_succ,order]; exact le

/-- Two cube queries settle the rectangle whenever their answers agree. -/
theorem squeeze (ps : Pins n) (ws : List Window) (c : Fin 3) (x y z : ℕ) :
    (BoundedSlotDepth.feasible (min x (min y z)) ps ws c=true →
      rectangular ps ws c (x,y,z)=true) ∧
    (rectangular ps ws c (x,y,z)=true →
      BoundedSlotDepth.feasible (max x (max y z)) ps ws c=true) := by
  simp only [BoundedSlotDepth.feasible_iff,accepts]
  constructor
  · rintro ⟨p,h,ok⟩
    exact ⟨p,h.trans ⟨min_le_left ..,(min_le_right ..).trans (min_le_left ..),
      (min_le_right ..).trans (min_le_right ..)⟩,ok⟩
  · rintro ⟨p,h,ok⟩
    exact ⟨p,h.trans ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
      (le_max_right ..).trans (le_max_right ..)⟩,ok⟩

def diagonalPin (k : Fin 8) := SparseSlotGraphReduction.full 1 (⟨(k,k),le_rfl⟩ : Name)

theorem diagonal (k : Fin 8) (b : Ray) :
    rectangular (diagonalPin k) [] 0 b=true ↔ address 0 [⟨9*k.val,by have := k.isLt; omega⟩]≤b := by
  let g : Gate := ⟨9*k.val,by have := k.isLt; omega⟩
  have onlyGate : ∀ (k : Fin 8) (x : Gate), slot x=(k.val,k.val) ↔ x.val=9*k.val := by decide
  have pins (x : Gate) : (∀ t ∈ (diagonalPin k).entries,
      ([x][t.1.val]?).map slot=some (readName t.2)) ↔ x=g := by
    simp [diagonalPin,SparseSlotGraphReduction.full,readName,onlyGate,Fin.ext_iff,g]
  rw [accepts]
  constructor
  · rintro ⟨p,le,ok⟩
    obtain ⟨gs,len,rfl,_,hit⟩ := (gate_witness ..).mp ok
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    obtain rfl := pins x |>.mp hit
    exact le
  · intro le
    exact ⟨_,le,(gate_witness ..).mpr ⟨[g],rfl,rfl,by simp [SlotCompletion.tests],(pins g).mpr rfl⟩⟩

/-- Even at fixed depth, offset, and empty window list, the entire function
    of cube answers cannot determine the answer for a given rectangle. -/
theorem cube_indistinguishable :
    (∀ B, BoundedSlotDepth.feasible B (diagonalPin 1) [] 0 =
      BoundedSlotDepth.feasible B (diagonalPin 2) [] 0) ∧
    rectangular (diagonalPin 1) [] 0 (9,3,5)=true ∧
    rectangular (diagonalPin 2) [] 0 (9,3,5)=false := by
  have a : address 0 [9]=(9,3,5) := by decide
  have b : address 0 [18]=(5,9,3) := by decide
  have cube (k : Fin 8) (B : ℕ) : BoundedSlotDepth.feasible B (diagonalPin k) [] 0=true ↔
      rectangular (diagonalPin k) [] 0 (B,B,B)=true := by rw [BoundedSlotDepth.feasible_iff,accepts]
  refine ⟨fun B => Bool.eq_iff_iff.mpr ?_,(diagonal 1 _).mpr (a ▸ le_rfl),?_⟩
  · rw [cube,cube,diagonal,diagonal]
    change address 0 [9]≤_ ↔ address 0 [18]≤_
    rw [a,b]
    change (9≤B ∧ 3≤B ∧ 5≤B) ↔ (5≤B ∧ 9≤B ∧ 3≤B)
    omega
  · apply Bool.eq_false_iff.mpr
    intro yes
    have le := (diagonal 2 _).mp yes
    change address 0 [18]≤_ at le
    rw [b] at le
    exact (by decide : ¬9≤3) le.2.1

/-- A decoder may inspect arbitrarily many caps of the same instance.
    The full cube-answer function still omits information about the axes. -/
theorem no_cube_decoder : ¬∃ decode : (ℕ → Bool) → Ray → Bool,
    ∀ (ps : Pins 1) (b : Ray), decode (fun B => BoundedSlotDepth.feasible B ps [] 0) b=
      rectangular ps [] 0 b := by
  rintro ⟨decode,spec⟩
  obtain ⟨same,yes,no⟩ := cube_indistinguishable
  have a := spec (diagonalPin 1) (9,3,5)
  have b := spec (diagonalPin 2) (9,3,5)
  rw [funext same,yes] at a
  rw [no] at b
  exact Bool.noConfusion (a.symm.trans b)

end D5.S3.Geometry.AngularReadouts.RectangularRayQueries
