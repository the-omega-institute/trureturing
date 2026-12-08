/- GID: D5/S3/Geometry/AngularReadouts/PlaneGateBlocks
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PlaneGateBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Eight ordered gates act on shifted unit-slab coordinates by elementary shears. Six-frame bridges and seven-frame edge blocks fit the original exponential box. -/
import D5.S3.Geometry.AngularReadouts.ArrivalDepthMask

namespace D5.S3.Geometry.AngularReadouts.PlaneGateBlocks
open BlueprintRayAddress ProjectiveRayTerminal IntervalBlueprintSlots SortedRayRecords
open GateOffsetRotation IntervalSlotReader PrimitiveGateReduction
set_option autoImplicit false

/-- Exactly the base-four triples with digits zero and one. -/
def planeGate (g : Gate) := g ∈ ([0,1,4,5,16,17,20,21] : List Gate)
instance (g : Gate) : Decidable (planeGate g) := inferInstanceAs (Decidable (_∈(_ : List Gate)))

def shear (digit : ℕ) (q : ℕ × ℕ) := if digit=0 then (q.1+q.2,q.2) else (q.1,q.1+q.2)
def act (g : Gate) (q : ℕ × ℕ) :=
  shear (g.val/16) (shear (g.val/4%4) (shear (g.val%4) q))
def run (gs : List Gate) (q : ℕ × ℕ) := gs.foldr act q

private def raw (gs : List Gate) := encode (word (blocksFor 0 gs))

private theorem shifted (gs : List Gate) (ok : ∀ g ∈ gs, planeGate g) :
    (raw gs).2.2=1 ∧ ((raw gs).1+1,(raw gs).2.1+1)=run gs (2,2) := by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    obtain ⟨z,xy⟩ := ih (fun v hv => ok v (List.mem_cons_of_mem _ hv))
    have one : encode (word (blocksFor 1 gs))=cycle (raw gs) := rotate_raw gs 0
    have law : raw (g::gs)=
        let k := fromGate 0 g
        lift k.1 (lift k.2.1 (lift k.2.2 (encode (word (blocksFor (frameRead 0 k).2 gs))))) := rfl
    change (raw (g::gs)).2.2=1 ∧ _=act g (run gs (2,2))
    have scan (c : Fin 3) : encode (word (blocksFor c gs))=![raw gs,cycle (raw gs),cycle (cycle (raw gs))] c := by
      fin_cases c
      · rfl
      · exact one
      · exact (rotate_raw gs 1).trans (congrArg cycle one)
    rw [←xy,law]
    dsimp only
    rw [scan]
    generalize raw gs=p at z ⊢
    obtain ⟨x,y,q⟩ := p
    change q=1 at z; subst q
    have h := ok g List.mem_cons_self
    simp only [planeGate,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | rw [show fromGate 0 0=(1,1,1) by rfl,show (frameRead 0 (1,1,1)).2=0 by rfl]
      | rw [show fromGate 0 1=(1,1,2) by rfl,show (frameRead 0 (1,1,2)).2=1 by rfl]
      | rw [show fromGate 0 4=(1,2,3) by rfl,show (frameRead 0 (1,2,3)).2=0 by rfl]
      | rw [show fromGate 0 5=(1,2,1) by rfl,show (frameRead 0 (1,2,1)).2=1 by rfl]
      | rw [show fromGate 0 16=(2,3,1) by rfl,show (frameRead 0 (2,3,1)).2=0 by rfl]
      | rw [show fromGate 0 17=(2,3,2) by rfl,show (frameRead 0 (2,3,2)).2=1 by rfl]
      | rw [show fromGate 0 20=(2,1,3) by rfl,show (frameRead 0 (2,1,3)).2=0 by rfl]
      | rw [show fromGate 0 21=(2,1,1) by rfl,show (frameRead 0 (2,1,1)).2=1 by rfl]
    all_goals
      constructor
      · rfl
      · apply Prod.ext
        all_goals dsimp [act,shear,cycle,lift,mass]
        all_goals omega

theorem geometry (gs : List Gate) (ok : ∀ g ∈ gs, planeGate g) :
    (address 0 gs).2.2=1 ∧ ((address 0 gs).1+1,(address 0 gs).2.1+1)=run gs (2,2) := by
  obtain ⟨z,xy⟩ := shifted gs ok
  have unit : content (raw gs)=1 := by simp [content,z]
  have fixed : address 0 gs=raw gs := by change primitive (raw gs)=_; simp [primitive,unit]
  simpa only [fixed] using And.intro z xy

private theorem mono (gs : List Gate) (x y : ℕ × ℕ) (le : x≤y) : run gs x≤run gs y := by
  have each (d : ℕ) {a b : ℕ × ℕ} (le : a≤b) : shear d a ≤ shear d b := by
    obtain ⟨u,v⟩ := le; unfold shear; split <;> exact ⟨by dsimp; omega,by dsimp; omega⟩
  induction gs with
  | nil => exact le
  | cons g gs ih => exact each _ (each _ (each _ ih))

private theorem hom (gs : List Gate) (t : ℕ) (x : ℕ × ℕ) :
    run gs (t*x.1,t*x.2)=(t*(run gs x).1,t*(run gs x).2) := by
  have each (d : ℕ) (x : ℕ × ℕ) :
      shear d (t*x.1,t*x.2)=(t*(shear d x).1,t*(shear d x).2) := by by_cases h : d=0 <;> simp [shear,h,Nat.mul_add]
  induction gs with
  | nil => rfl
  | cons g gs ih => change act g (run gs _)=_; rw [ih]; simp only [act,each]; rfl

def pair (r : Fin 9) : List Gate := ![[0,0],[0,1],[0,20],[0,21],[0,4],[0,5],[21,21],[0,16],[0,17]] r
def bridge (r : Fin 9) := pair r ++ pair (3-r) ++ pair (r-3)
def lastGate (r : Fin 9) : Gate := ![0,1,20,21,4,5,0,16,17] r

theorem parts : ∀ r : Fin 9, (bridge r).length=6 ∧ (∀ g ∈ bridge r, planeGate g) ∧
    planeGate (lastGate r) ∧ (r≠6 → modNine (lastGate r)=r) := by decide

theorem increments : ∀ r : Fin 9, (((bridge r).take 4).map modNine).sum=3 ∧
    ((((bridge r).drop 2).take 4).map modNine).sum=0 ∧ ((bridge r).map modNine).sum=r := by decide

/-- Coordinate growth can be bounded per compiler block even though a single mixed frame may exceed a factor four. -/
theorem bridge_box (r : Fin 9) (endGate : Option (Fin 9)) (xy : ℕ × ℕ) (t : ℕ) (le : xy≤(t,t)) :
    let gs := bridge r ++ (endGate.map lastGate).toList
    run gs xy ≤ (4^gs.length*t,4^gs.length*t) := by
  dsimp only
  let gs := bridge r ++ (endGate.map lastGate).toList
  have table : ∀ (r : Fin 9) (e : Option (Fin 9)),
      let g := bridge r ++ (e.map lastGate).toList
      run g (1,1)≤(4^g.length,4^g.length) := by decide
  have bound := table r endGate
  change run gs (1,1)≤(4^gs.length,4^gs.length) at bound
  have scaled := hom gs t (1,1)
  simp only [Nat.mul_one] at scaled
  apply (mono gs xy (t,t) le).trans
  rw [scaled]
  exact ⟨(Nat.mul_le_mul_left t bound.1).trans_eq (Nat.mul_comm ..),(Nat.mul_le_mul_left t bound.2).trans_eq (Nat.mul_comm ..)⟩

end D5.S3.Geometry.AngularReadouts.PlaneGateBlocks
