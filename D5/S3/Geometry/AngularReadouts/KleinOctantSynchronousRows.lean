/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSynchronousRows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSynchronousRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two additional coordinates encode the glue and terminal inequality. A zero-pattern test on the combined ternary system is equivalent to existence of the original chain lift for fixed rational data. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantEndpointLifts
import D5.S3.Geometry.AngularReadouts.TernarySupportTransfer

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSynchronousRows
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantFoldedChain KleinOctantFoldedInterval
open KleinOctantEndpointLifts ColorSameLayerWire
abbrev Cell (m : ℕ) := (Fin (m+1) × Fin 107) ⊕ Bool
abbrev Row (m : ℕ) := (Fin (m+1) × Fin 83) ⊕ (Fin m ⊕ Unit)
variable {m : ℕ}
def physical (i : Fin (m+1)) (j : Fin 107) : Cell m := .inl (i,j)
def zeroCell : Cell m := .inr false
def tipCell : Cell m := .inr true

def lines : Row m → Fin 3 → Cell m
  | .inl (i,r) => fun j => physical i (rows r j)
  | .inr (.inl i) => ![physical i.castSucc (slack 47), physical i.succ (coord 0 2), zeroCell]
  | .inr (.inr ()) => ![physical (Fin.last m) (coord 0 2), physical (Fin.last m) (coord 4 2), tipCell]

def sums {V : Type} [Add V] (D : V) (u : Cell m → V) :=
  ∀ r, u (lines r 0)+u (lines r 1)+u (lines r 2)=D
def pins (j : Cell m) := j=zeroCell ∨ ∃ i e, e ∈ marks ∧ j=physical i (slack e)
def lifted (S : Finset (Cell m)) := ∃ z : Cell m → ℤ, sums 1 z ∧ ∀ j ∈ S, z j=0

def extend {V : Type} [Sub V] [Zero V] (D : V) (a : Fin (m+1) → Fin 107 → V) : Cell m → V
  | .inl (i,j) => a i j
  | .inr false => 0
  | .inr true => D-a (Fin.last m) (coord 0 2)-a (Fin.last m) (coord 4 2)

def zeroSet (u : Cell m → ℚ) := Finset.univ.filter fun j => u j=0

/-- The extra numerator is forced by the last row, including when it is zero. -/
theorem unique_extension {u : Cell m → ℚ} (eqs : sums 1 u) (zero : u zeroCell=0) :
    u=extend 1 (fun i j => u (physical i j)) := by
  funext j
  rcases j with ⟨i,j⟩|(_|_)
  · rfl
  · exact zero
  · have eq := eqs (.inr (.inr ()))
    change u (physical (Fin.last m) (coord 0 2))+u (physical (Fin.last m) (coord 4 2))+u tipCell=1 at eq
    change u tipCell=1-_-_
    linarith only [eq]

theorem exact (a : Fin (m+1) → Array107 ℚ) :
    projects a ↔ (∀ j, 0≤extend 1 a j) ∧ sums 1 (extend 1 a) ∧
      (∀ j, pins j → extend 1 a j=0) ∧ lifted (zeroSet (extend 1 a)) := by
  constructor
  · rintro ⟨f,hf,ha⟩
    let z := extend (1:ℤ) (fun i j => (f i j).2)
    have fg (j : Cell m) : good (extend 1 a j,z j) := by
      rcases j with ⟨i,j⟩|(_|_)
      · simpa only [extend,z,←ha] using hf.1 i |>.1 j
      · exact ⟨by rfl,fun _ => rfl⟩
      · change good (1-a (Fin.last m) (coord 0 2)-a (Fin.last m) (coord 4 2),_)
        rw [←ha,←ha]
        exact hf.2.2
    have all (r : Row m) :
        (extend 1 a (lines r 0),z (lines r 0))+(extend 1 a (lines r 1),z (lines r 1))+
        (extend 1 a (lines r 2),z (lines r 2))=1 := by
      rcases r with ⟨i,r⟩|i|u
      · simpa only [lines,physical,extend,z,←ha] using (hf.1 i).2.1 r
      · change (a i.castSucc (slack 47),(f i.castSucc (slack 47)).2)+
            (a i.succ (coord 0 2),(f i.succ (coord 0 2)).2)+0=1
        simpa only [←ha,Prod.mk.eta,add_zero] using hf.2.1 i
      · cases u
        apply Prod.ext
        · change a _ _+a _ _+(1-a _ _-a _ _)=1
          ring
        · change (f _ _).2+(f _ _).2+(1-(f _ _).2-(f _ _).2)=1
          ring
    refine ⟨fun j => (fg j).1,fun r => congrArg Prod.fst (all r),?_,
      z,fun r => congrArg Prod.snd (all r),fun j hj => (fg j).2 (by simpa [zeroSet] using hj)⟩
    rintro j (rfl|⟨i,e,he,rfl⟩)
    · rfl
    · exact (ha i _).symm.trans (congrArg Prod.fst ((hf.1 i).2.2 e he))
  · rintro ⟨pos,eqs,pin,z,ez,hz⟩
    let f : Chain m := fun i j => (a i j,z (physical i j))
    have ok (j : Cell m) : good (extend 1 a j,z j) :=
      ⟨pos j,fun h => hz j (by simpa [zeroSet] using h)⟩
    have p (j) (h : pins j) : (extend 1 a j,z j)=(0 : A) :=
      Prod.ext (pin j h) ((ok j).2 (pin j h))
    have signedZero := congrArg Prod.snd (p zeroCell (Or.inl rfl))
    change z zeroCell=0 at signedZero
    refine ⟨f,⟨fun i => ⟨fun j => ok (physical i j),
      fun r => Prod.ext (eqs (.inl (i,r))) (ez (.inl (i,r))),
      fun e he => p _ (Or.inr ⟨i,e,he,rfl⟩)⟩,?_,?_⟩,fun _ _ => rfl⟩
    · intro i
      have h := eqs (.inr (.inl i))
      have k := ez (.inr (.inl i))
      change a i.castSucc (slack 47)+a i.succ (coord 0 2)+0=1 at h
      change z (physical i.castSucc (slack 47))+z (physical i.succ (coord 0 2))+z zeroCell=1 at k
      apply Prod.ext
      · change a i.castSucc (slack 47)+a i.succ (coord 0 2)=1
        simpa only [add_zero] using h
      · change z (physical i.castSucc (slack 47))+z (physical i.succ (coord 0 2))=1
        simpa only [signedZero,add_zero] using k
    · have h := ez (.inr (.inr ()))
      change z (physical (Fin.last m) (coord 0 2))+z (physical (Fin.last m) (coord 4 2))+z tipCell=1 at h
      have he : 1-z (physical (Fin.last m) (coord 0 2))-z (physical (Fin.last m) (coord 4 2))=z tipCell := by omega
      exact ⟨(ok tipCell).1,fun v => he.trans ((ok tipCell).2 v)⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSynchronousRows
