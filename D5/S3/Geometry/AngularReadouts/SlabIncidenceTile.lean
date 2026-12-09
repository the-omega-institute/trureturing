/- GID: D5/S3/Geometry/AngularReadouts/SlabIncidenceTile
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabIncidenceTile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six three-frame words return to residue zero and expose a bit and a ternary mark. The middle unordered slot recovers both values. Every concatenation fits the original unit slab. -/
import D5.S3.Geometry.AngularReadouts.WindowOnlySlabColoring

namespace D5.S3.Geometry.AngularReadouts.SlabIncidenceTile
open BlueprintRayAddress IntervalSlotReader PlaneGateBlocks PlaneGraphTape PrimitiveGateReduction
set_option autoImplicit false

abbrev Symbol := Bool × Fin 3

def bitColor (b : Bool) : Fin 9 := if b then 5 else 4
def modeColor (s : Fin 3) : Fin 9 := ![0,4,6] s
def left (b : Bool) : Gate := if b then 5 else 4
def middle (v : Symbol) : Gate := (if v.1 then ![4,17,1] else ![5,0,20]) v.2
def right (s : Fin 3) : Gate := ![0,5,21] s
def word (v : Symbol) : List Gate := [left v.1,middle v,right v.2]

theorem marks : ∀ v : Symbol, pref (word v) 1=bitColor v.1 ∧
    pref (word v) 2=modeColor v.2 ∧ total (word v)=0 := by decide

theorem middle_injective : Function.Injective (fun v : Symbol => slot (middle v)) := by
  unfold Function.Injective
  decide

/-- In-plane slot lookup is unambiguous even when an off-plane gate has the same unordered name. -/
theorem plane_injective : ∀ g h : Gate, planeGate g → planeGate h → slot g=slot h → g=h := by decide

/-- A closed word whose first and last slots mark b and s must have the specified middle gate. -/
theorem decode (x y z : Gate) (b : Bool) (s : Fin 3)
    (px : planeGate x) (py : planeGate y) (pz : planeGate z)
    (fst : slot x=slot (left b)) (last : slot z=slot (right s))
    (ret : modNine x + modNine y + modNine z=0) : [x,y,z]=word (b,s) := by
  have l : ∀ b, planeGate (left b) := by decide
  have r : ∀ s, planeGate (right s) := by decide
  rw [plane_injective _ _ px (l b) fst,plane_injective _ _ pz (r s) last] at ret ⊢
  have table : ∀ (b : Bool) (s : Fin 3) (y : Gate), planeGate y →
      modNine (left b)+modNine y+modNine (right s)=0 → y=middle (b,s) := by decide
  rw [table b s y py ret]
  rfl

def suffix : List Gate := [21,0,21]
def tape (vs : List Symbol) := vs.flatMap word ++ suffix

theorem tape_length (vs : List Symbol) : (tape vs).length=3*vs.length+3 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change (tape (v::vs)).length=3*(vs.length+1)+3
    have grow : tape (v::vs)=word v ++ tape vs := rfl
    rw [grow,List.length_append,ih]
    change 3+(3*vs.length+3)=3*(vs.length+1)+3
    omega

theorem tape_plane (vs : List Symbol) : ∀ g ∈ tape vs, planeGate g := by
  have each : ∀ (v : Symbol) (g : Gate), g∈word v → planeGate g := by decide
  intro g hg
  rcases List.mem_append.mp hg with pre|tail
  · obtain ⟨v,_,atGate⟩ := List.mem_flatMap.mp pre
    exact each v g atGate
  · exact (by decide : ∀ g : Gate, g∈suffix → planeGate g) g tail

theorem growth (v : Symbol) (t : ℕ) (q : ℕ × ℕ) (le : q≤(t,t)) :
    run (word v) q≤(53*t,53*t) := by
  obtain ⟨x,y⟩ := q
  obtain ⟨hx,hy⟩ := le
  change x≤t at hx
  change y≤t at hy
  obtain ⟨b,s⟩ := v
  cases b <;> fin_cases s <;> constructor <;>
    dsimp [run,word,left,middle,right,act,shear] <;> omega

theorem fits (vs : List Symbol) : address 0 (tape vs) ≤ UnitSlabRecords.box (tape vs).length := by
  have bound (us : List Symbol) : run (tape us) (2,2)≤(2*4^(tape us).length,2*4^(tape us).length) := by
    induction us with
    | nil => decide
    | cons u us ih =>
      let t := 2*4^(tape us).length
      have h := growth u t _ ih
      change run (word u ++ tape us) (2,2)≤_
      have lens : (tape (u::us)).length=(tape us).length+3 := by rw [tape_length,tape_length]; simp; omega
      rw [lens,pow_add]
      change run (word u ++ tape us) (2,2)≤(2*(4^(tape us).length*64),2*(4^(tape us).length*64))
      have e : 2*(4^(tape us).length*64)=64*t := by dsimp [t]; ring
      rw [e]
      have fold : run (word u ++ tape us) (2,2)=run (word u) (run (tape us) (2,2)) := List.foldr_append
      rw [fold]
      exact h.trans ⟨Nat.mul_le_mul_right _ (by decide : 53≤64),Nat.mul_le_mul_right _ (by decide : 53≤64)⟩
  obtain ⟨z,xy⟩ := geometry _ (tape_plane vs)
  have le := bound vs
  rw [←xy] at le
  obtain ⟨x,y⟩ := le
  exact ⟨by dsimp [UnitSlabRecords.box] at *; omega,by dsimp [UnitSlabRecords.box] at *; omega,by dsimp [UnitSlabRecords.box]; omega⟩

end D5.S3.Geometry.AngularReadouts.SlabIncidenceTile
