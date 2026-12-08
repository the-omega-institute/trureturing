/- GID: D5/S3/Geometry/AngularReadouts/SerialEdgeWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SerialEdgeWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit six-frame schedule with first-occurrence equality windows identifies native paths with shared endpoint colors and the private middle color on each edge. -/
import D5.S3.Geometry.AngularReadouts.CanonicalGatePaths
import D5.S3.Geometry.AngularReadouts.SixFrameResidueLifts
import D5.S3.Geometry.AngularReadouts.DiagonalSlotWiring

namespace D5.S3.Geometry.AngularReadouts.SerialEdgeWindows
open FreeSlotPrefixSum CanonicalGatePaths GapStarEdges PartialSlotFeasibility FreeSlotPolynomial
set_option autoImplicit false
variable {V : Type} {n : ℕ}

abbrev Nodes (V : Type) (n : ℕ) := Option (V ⊕ Fin n)
def leftNode (v : V) : Nodes V n := some (.inl v)
def middleNode (i : Fin n) : Nodes V n := some (.inr i)

def pos (i : Fin n) (j : Fin 7) : Fin (6*n+1) := ⟨6*i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩
def frame (i : Fin n) (j : Fin 6) : Fin (6*n) := ⟨6*i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩

def label (l r : Fin n → V) (t : Fin (6*n+1)) : Nodes V n :=
  if ht : t.val/6<n then
    let i : Fin n := ⟨t.val/6,ht⟩
    if t.val%6=3 then leftNode (l i) else if t.val%6=4 then middleNode i else
    if t.val%6=5 then leftNode (r i) else none
  else none

def mask (s : Fin n → Names) (j : Fin (6*n)) : Option Name :=
  let i : Fin n := ⟨j.val/6,by have := j.isLt; omega⟩
  tape (fun _ => s i) (j.val%6)

theorem atPos (l r : Fin n → V) (i : Fin n) (j : Fin 7) :
    label l r (pos i j) = (![none,none,none,leftNode (l i),middleNode i,leftNode (r i),none] : Fin 7 → Nodes V n) j := by
  have hit (k : ℕ) (hk : k < 6) : (6*i.val+k)/6=i.val := by omega
  have boundary : (6*i.val+6)%6=0 := by omega
  fin_cases j <;> simp [label,pos,hit,i.isLt,boundary]

private theorem atFrame (s : Fin n → Names) (i : Fin n) (j : Fin 6) :
    mask s (frame i j)=tape (fun _ => s i) j.val := by
  simp [mask,frame,Nat.mul_add_div (by decide : 6>0),Nat.div_eq_of_lt j.isLt,Nat.mod_eq_of_lt j.isLt]

private theorem coversFrame (j : Fin (6*n)) : ∃ i k, frame i k=j :=
  ⟨⟨j.val/6,by have := j.isLt; omega⟩,⟨j.val%6,by omega⟩,Fin.ext (by dsimp [frame]; omega)⟩

def Covered (l r : Fin n → V) := ∀ v, ∃ i, l i=v ∨ r i=v

theorem onto (l r : Fin n → V) (all : Covered l r) : Function.Surjective (label l r) := by
  rintro (_|v|i)
  · exact ⟨0,by simp [label]⟩
  · obtain ⟨i,hl|hr⟩ := all v
    · exact ⟨pos i 3,by rw [atPos]; exact congrArg leftNode hl⟩
    · exact ⟨pos i 5,by rw [atPos]; exact congrArg leftNode hr⟩
  · exact ⟨pos i 4,atPos l r i 4⟩

def anchor [DecidableEq V] (l r : Fin n → V) (v : Nodes V n) : Fin (6*n+1) :=
  ((List.finRange (6*n+1)).find? (fun j => decide (label l r j=v))).getD 0

theorem represented [DecidableEq V] (l r : Fin n → V) (all : Covered l r) (v : Nodes V n) :
    label l r (anchor l r v)=v := by
  obtain ⟨t,ht⟩ := onto l r all v
  unfold anchor
  cases h : (List.finRange (6*n+1)).find? (fun j => decide (label l r j=v)) with
  | none => exact False.elim (((List.find?_eq_none.mp h) t (List.mem_finRange t)) (by simp [ht]))
  | some i => simpa using List.find?_some h

def windows [DecidableEq V] (l r : Fin n → V) := DiagonalSlotWiring.ties (label l r) (anchor l r)

theorem length [DecidableEq V] (l r : Fin n → V) : (windows l r).length=6*n+1 := List.length_ofFn

def Good (s : Fin n → Names) (l r : Fin n → V) (C : Nodes V n → Z) :=
  C none=1 ∧ ∀ i, step (s i).1 (C (middleNode i)-C (leftNode (l i))) ∧
    step (s i).2 (C (leftNode (r i))-C (middleNode i))

private theorem local_steps (s : Fin n → Names) (l r : Fin n → V) (C : Nodes V n → Z) (i : Fin n) :
    (∀ j : Fin 6, step (mask s (frame i j)) ((C ∘ label l r) (frame i j).succ - (C ∘ label l r) (frame i j).castSucc)) ↔
    step (s i).1 (C (middleNode i)-C (leftNode (l i))) ∧ step (s i).2 (C (leftNode (r i))-C (middleNode i)) := by
  have atEnd (j : Fin 6) : (frame i j).succ=pos i j.succ := Fin.ext (by simp [frame,pos,Nat.add_assoc])
  have atStart (j : Fin 6) : (frame i j).castSucc=pos i j.castSucc := rfl
  simp only [Function.comp_apply,atEnd,atStart,atPos,atFrame]
  constructor
  · intro all
    exact ⟨all 3,all 4⟩
  · rintro ⟨a,b⟩ j
    fin_cases j
    · change step (some StarCutWords.zero) (C none-C none); simp [step,StarCutWords.zero,delta]
    · change step (some StarCutWords.zero) (C none-C none); simp [step,StarCutWords.zero,delta]
    · trivial
    · exact a
    · exact b
    · trivial

def colors [DecidableEq V] (s : Fin n → Names) (l r : Fin n → V) (all : Covered l r) :
    {C // Good s l r C} ≃ Accepted (mask s) (windows l r) where
  toFun c := ⟨c.val ∘ label l r,by simpa [label] using c.property.1,
    (DiagonalSlotWiring.consistent ..).mpr (funext (fun j => congrArg c.val (represented l r all _))),
    fun j => by obtain ⟨i,k,rfl⟩ := coversFrame j; exact ((local_steps ..).mpr (c.property.2 i)) k⟩
  invFun p := by
    let C := p.val ∘ anchor l r
    have eq : C ∘ label l r = p.val := (DiagonalSlotWiring.consistent ..).mp p.property.2.1
    have atRoot : label l r 0=none := by simp [label]
    refine ⟨C,?_,fun i => (local_steps s l r C i).mp (fun j => ?_)⟩
    · exact (congrArg C atRoot).symm.trans ((congrFun eq 0).trans p.property.1)
    · rw [eq]; exact p.property.2.2 _
  left_inv c := Subtype.ext (funext (fun v => congrArg c.val (represented l r all v)))
  right_inv p := Subtype.ext ((DiagonalSlotWiring.consistent ..).mp p.property.2.1)

end D5.S3.Geometry.AngularReadouts.SerialEdgeWindows
