/- GID: D5/S3/Geometry/AngularReadouts/TwoSlotReturnTape
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSlotReturnTape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Concatenated return blocks give a bijection between directed guarded paths and signed ternary prefix paths for arbitrary compiled windows. -/
import D5.S3.Geometry.AngularReadouts.TwoSlotReturnBlock

namespace D5.S3.Geometry.AngularReadouts.TwoSlotReturnTape
open FreeSlotPrefixSum IntervalTape TwoSlotReturnBlock TwoSlotDifferenceClasses
open TwoSlotGuardedPaths FreeSlotPolynomial DiagonalSlotWiring
set_option autoImplicit false
variable {m : ℕ}

def outer (j : Fin (m+1)) : Fin (12*m+1) := ⟨12*j.val,by omega⟩
def point (i : Fin m) (k : Fin 13) : Fin (12*m+1) := ⟨12*i.val+k.val,by omega⟩
def index (i : Fin m) (k : Fin 12) : Fin (12*m) := ⟨12*i.val+k.val,by omega⟩
def restrict (p : Path (12*m)) : Path m := p ∘ outer
def bit (p : Path m) (i : Fin m) := decide (p i.succ-p i.castSucc=6)
abbrev signed (p : Path m) := ∀ i : Fin m, p i.succ-p i.castSucc=3 ∨ p i.succ-p i.castSucc=6

def expand (r : Fin 3) (p : Path m) (j : Fin (12*m+1)) : Fin 9 :=
  if z : j.val%12=0 then p ⟨j.val/12,by omega⟩ else
    let i : Fin m := ⟨j.val/12,by omega⟩
    p i.castSucc + (j.val%12) • increment r (bit p i)

theorem inverse (r : Fin 3) (p : Path m) : restrict (expand r p)=p := by
  funext j
  simp [restrict,outer,expand]

theorem segment (r : Fin 3) (p : Path m) (ok : signed p) (i : Fin m) (k : Fin 13) :
    expand r p (point i k)=straight (p i.castSucc) r (bit p i) k := by
  by_cases last : k.val=12
  · have ek : k=12 := Fin.ext last
    have edge : point i k=outer i.succ := Fin.ext (by simp [point,outer,last,Nat.mul_succ])
    rw [edge,← Function.comp_apply (f:=expand r p) (g:=outer),← restrict,inverse,ek,(ends ..).2.2]
    rcases ok i with h|h <;> simp [bit,h] <;> rw [← h] <;> abel
  · have quo : (12*i.val+k.val)/12=i.val := by omega
    have rem : (12*i.val+k.val)%12=k.val := by omega
    by_cases z : k.val=0 <;> simp [expand,point,straight,quo,rem,z]
    rfl

private def tie (i j : ℕ) : Window := ⟨i,j,0⟩
def stretch (w : Window) : Window := ⟨12*w.first,12*w.last,w.color⟩
def windows (m : ℕ) (ws : List Window) :=
  List.ofFn (fun i : Fin m => tie (12*i.val) (12*i.val+9)) ++
  List.ofFn (fun i : Fin m => tie (12*i.val+3) (12*i.val+12)) ++ ws.map stretch

theorem window_count (m : ℕ) (ws : List Window) : (windows m ws).length=2*m+ws.length := by simp [windows]; omega

private theorem stretched (p : Path (12*m)) (w : Window) : endpoint p (stretch w) ↔ endpoint (restrict p) w := by
  have cutoff (j : ℕ) : cut (12*m) (12*j)=outer (cut m j) := Fin.ext (by simp [cut,outer,Nat.mul_min_mul_left])
  simp [endpoint,stretch,Nat.mul_max_mul_left,cutoff,restrict]

private theorem returns (p : Path (12*m)) (i : Fin m) (u v : Fin 13) (le : u≤v) :
    endpoint p (tie (12*i.val+u.val) (12*i.val+v.val)) ↔ p (point i v)=p (point i u) := by
  have cutAt (j : Fin 13) : cut (12*m) (12*i.val+j.val)=point i j := Fin.ext (Nat.min_eq_left (by omega))
  have cancel : ∀ x y : Fin 9, 1+x-y=1 ↔ x=y := by decide
  simp [endpoint,tie,Nat.max_eq_left (show 12*i.val+u.val≤12*i.val+v.val by omega),cutAt,IntervalRayColoring.obs,cancel]

theorem tests (p : Path (12*m)) (ws : List Window) :
    allowed p (windows m ws) ↔ allowed (restrict p) ws ∧ ∀ i : Fin m,
      p (point i 9)=p (point i 0) ∧ p (point i 12)=p (point i 3) := by
  have f (i : Fin m) : endpoint p (tie (12*i.val) (12*i.val+9)) ↔ _ := returns p i 0 9 (by decide)
  have l (i : Fin m) : endpoint p (tie (12*i.val+3) (12*i.val+12)) ↔ _ := returns p i 3 12 (by decide)
  have root : restrict p 0=p 0 := rfl
  simp only [allowed,windows,List.forall_mem_append,List.forall_mem_ofFn_iff,List.forall_mem_map,f,l,stretched,root]
  grind

abbrev admissible (a b : Name) (p : Path m) := ∀ i : Fin m, possible a b (p i.succ-p i.castSucc)

theorem restrict_valid (a b : Name) (r : Fin 3) (h : kind a b=directed r) (p : Path (12*m))
    (ws : List Window) (ok : allowed p (windows m ws)) (steps : admissible a b p) :
    allowed (restrict p) ws ∧ signed (restrict p) ∧ expand r (restrict p)=p := by
  obtain ⟨good,ties⟩ := (tests p ws).mp ok
  have localTrace (i : Fin m) : ∃ z, p ∘ point i = straight (restrict p i.castSucc) r z :=
    ((decode r a b h (p ∘ point i) (fun k => steps (index i k)) (ties i).1 (ties i).2).exists)
  choose z eq using localTrace
  have endpt (i : Fin m) : point i 12=outer i.succ := Fin.ext (by simp [point,outer,Nat.mul_succ])
  have delta (i : Fin m) : restrict p i.succ-restrict p i.castSucc=if z i then 6 else 3 := by
    have e := congrFun (eq i) 12
    simp only [Function.comp_apply,endpt,(ends ..).2.2] at e
    change p (outer i.succ)-restrict p i.castSucc=_
    rw [e,add_sub_cancel_left]
  have signs : signed (restrict p) := fun i => by rw [delta]; cases z i <;> simp
  refine ⟨good,signs,?_⟩
  funext j
  by_cases last : j.val=12*m
  · have je : j=outer (Fin.last m) := Fin.ext last
    rw [je]; exact congrFun (inverse r (restrict p)) _
  · let i : Fin m := ⟨j.val/12,by omega⟩
    let k : Fin 13 := ⟨j.val%12,by omega⟩
    have je : point i k=j := Fin.ext (by dsimp [point,i,k]; omega)
    have readBit : bit (restrict p) i=z i := by simp [bit,delta]
    rw [← je,segment r _ signs,readBit]
    exact (congrFun (eq i) k).symm

theorem expand_valid (a b : Name) (r : Fin 3) (h : kind a b=directed r) (p : Path m)
    (ws : List Window) (ok : allowed p ws) (sg : signed p) :
    allowed (expand r p) (windows m ws) ∧ admissible a b (expand r p) := by
  constructor
  · rw [tests,inverse]
    refine ⟨ok,fun i => ?_⟩
    simp only [segment r p sg]
    exact ⟨by rw [(ends ..).1]; simp [straight],(ends ..).2.1⟩
  · intro j
    let i : Fin m := ⟨j.val/12,by omega⟩
    let k : Fin 12 := ⟨j.val%12,by omega⟩
    have je : index i k=j := Fin.ext (by dsimp [index,i,k]; omega)
    apply (moves r a b h _).mpr
    refine ⟨bit p i,?_⟩
    rw [← je]
    change expand r p (point i k.succ)-expand r p (point i k.castSucc)=_
    simp only [segment r p sg,straight_diff]

end D5.S3.Geometry.AngularReadouts.TwoSlotReturnTape
