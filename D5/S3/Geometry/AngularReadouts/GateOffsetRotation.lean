/- GID: D5/S3/Geometry/AngularReadouts/GateOffsetRotation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/GateOffsetRotation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Increasing the initial offset of a fixed gate tape cyclically permutes its three primitive coordinates. -/
import D5.S3.Geometry.AngularReadouts.PrimitiveGateReduction

namespace D5.S3.Geometry.AngularReadouts.GateOffsetRotation
open BlueprintRayAddress ProjectiveRayTerminal PrimitiveGateReduction
open SortedRayRecords IntervalBlueprintSlots IntervalSlotReader
set_option autoImplicit false

def cycle (p : Ray) : Ray := (p.2.1,p.2.2,p.1)

private def previous (d : Fin 4) : Fin 4 :=
  match d with
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | 3 => 2

private def turn (k : Block) : Block :=
  if k.1≠0 then (previous k.1,k.2) else
  if k.2.1≠0 then (0,previous k.2.1,k.2.2) else (0,0,previous k.2.2)

private def applyBlock (k : Block) (p : Ray) :=
  lift k.1 (lift k.2.1 (lift k.2.2 p))

private theorem zero_cycle (p : Ray) : lift 0 (cycle p)=cycle (lift 0 p) := by
  simp [cycle,lift,Nat.add_comm]

private theorem corner (d : Fin 4) (hd : d≠0) (p : Ray) :
    lift (previous d) p=cycle (lift d p) := by
  fin_cases d <;> first | contradiction | rfl

private theorem turn_block (k : Block) (hk : k≠(0,0,0)) (p : Ray) :
    applyBlock (turn k) p=cycle (applyBlock k p) := by
  obtain ⟨x,y,z⟩ := k
  by_cases a : x=0
  · subst x
    by_cases b : y=0
    · subst y
      have nz : z≠0 := fun eq => hk (by rw [eq])
      simp only [turn,ne_eq,not_true_eq_false,ite_false,applyBlock,corner z nz,zero_cycle]
    · simp only [turn,ne_eq,not_true_eq_false,ite_false,b,not_false_eq_true,ite_true,applyBlock,corner y b,zero_cycle]
  · simp only [turn,ne_eq,a,not_false_eq_true,ite_true,applyBlock,corner x a]

private theorem rotate_raw (gs : List Gate) (c : Fin 3) :
    encode (word (blocksFor (c+1) gs))=cycle (encode (word (blocksFor c gs))) := by
  induction gs generalizing c with
  | nil => rfl
  | cons g gs ih =>
    let raw := fun d => encode (word (blocksFor d gs))
    let next := fun (d : Fin 3) (v : Gate) => (frameRead d (fromGate d v)).2
    change applyBlock (fromGate (c+1) g) (raw (next (c+1) g)) =
      cycle (applyBlock (fromGate c g) (raw (next c g)))
    by_cases central : g=63
    · subst g
      have block : ∀ d : Fin 3, fromGate d 63=(0,0,0) := by decide
      have stay : ∀ d : Fin 3, next d 63=d := by decide
      rw [block,block,stay,stay]
      change applyBlock (0,0,0) (encode (word (blocksFor (c+1) gs)))=_
      rw [ih]
      simp only [applyBlock,zero_cycle]
      rfl
    · have law : ∀ (d : Fin 3) (v : Gate), v≠63 →
          fromGate (d+1) v=turn (fromGate d v) ∧ next (d+1) v=next d v ∧ fromGate d v≠(0,0,0) := by decide
      obtain ⟨block,offset,nz⟩ := law c g central
      rw [block,offset,turn_block _ nz]

theorem address_succ (gs : List Gate) (c : Fin 3) :
    address (c+1) gs=cycle (address c gs) := by
  unfold address
  rw [rotate_raw]
  obtain ⟨x,y,z⟩ := encode (word (blocksFor c gs))
  simp [primitive,cycle,content,Nat.gcd_comm,Nat.gcd_left_comm]

theorem max_eq (gs : List Gate) (c : Fin 3) :
    let m := fun (p : Ray) => max p.1 (max p.2.1 p.2.2)
    m (address c gs)=m (address 0 gs) := by
  dsimp only
  let m := fun (p : Ray) => max p.1 (max p.2.1 p.2.2)
  have fixed (p : Ray) : m (cycle p)=m p := by simp [m,cycle,max_comm,max_left_comm]
  have one (d : Fin 3) : m (address (d+1) gs)=m (address d gs) := by rw [address_succ,fixed]
  fin_cases c
  · rfl
  · exact one 0
  · exact (one 1).trans (one 0)

end D5.S3.Geometry.AngularReadouts.GateOffsetRotation
