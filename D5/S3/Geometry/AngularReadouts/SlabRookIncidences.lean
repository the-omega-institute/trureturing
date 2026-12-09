/- GID: D5/S3/Geometry/AngularReadouts/SlabRookIncidences
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabRookIncidences
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A quadratic list of native windows wires row and column occupancy transitions. The ordinary leaf substitution uses only zero, one, and the corresponding matrix entry. -/
import D5.S3.Geometry.AngularReadouts.SlabIncidenceTile
import D5.S3.Geometry.AngularReadouts.SlabRookTransitions
import D5.S3.Geometry.AngularReadouts.RectangularRayVNP

namespace D5.S3.Geometry.AngularReadouts.SlabRookIncidences
open IntervalTape IntervalSlotReader SlabIncidenceTile SlabRookTransitions
set_option autoImplicit false

def frames (k : ℕ) := 18*k*k+3
def start (k i j side role : ℕ) := 18*(i*k+j)+9*side+3*role
private def eqWin (i j : ℕ) : Window := ⟨i,j,0⟩

def cellWindows (k i j : ℕ) : List Window :=
  let o := start k i j 0 0
  (List.range 6).map (fun s => eqWin (o+3*s) (o+3*s+3)) ++
    [eqWin (o+2) (o+5),eqWin (o+5) (o+8),eqWin (o+11) (o+14),eqWin (o+14) (o+17),
     eqWin (o+4) (o+13)]

def windows (k : ℕ) : List Window :=
  ((List.range k ×ˢ List.range k).flatMap (fun ij => cellWindows k ij.1 ij.2)) ++
    ((List.range k ×ˢ List.range (k-1)).flatMap (fun ij =>
      [eqWin (start k ij.1 ij.2 0 2+1) (start k ij.1 (ij.2+1) 0 0+1),
       eqWin (start k ij.2 ij.1 1 2+1) (start k (ij.2+1) ij.1 1 0+1)])) ++
    WindowOnlySlabColoring.tail (18*k*k)

/-- The source has one native variable per frame and unordered slot. -/
noncomputable def family : Statement.Family ℚ :=
  RectangularRayVNP.family frames (fun _ => ∅) windows (fun _ => 0) (fun k => UnitSlabRecords.box (frames k))

theorem resources (k : ℕ) : (windows k).length=11*(k*k)+2*(k*(k-1))+3 := by
  have core (ij : ℕ × ℕ) : (cellWindows k ij.1 ij.2).length=11 := by simp [cellWindows]
  simp [windows,List.length_flatMap,core,WindowOnlySlabColoring.tail,List.length_product,Nat.mul_comm,Nat.add_assoc]

theorem member : family ∈ Statement.VNP ℚ := by
  apply RectangularRayVNP.member
  refine ⟨max (6*(1+5)) ((1+5)^6),fun k => ?_⟩
  change frames k+(windows k).length+0≤_
  rw [resources]
  have bound := SharedSlotBoxVP.power_envelope 6 1 k (k+4) (by simp)
  have cut := Nat.mul_le_mul_left k (Nat.sub_le k 1)
  apply le_trans _ bound
  unfold frames
  nlinarith only [cut,Nat.zero_le (k^6),Nat.zero_le (k^5),Nat.zero_le (k^4),
    Nat.zero_le (k^3),Nat.zero_le (k^2),Nat.zero_le k]

/-- A middle slot has at most one interpretation for each role. -/
def roleSlot (role mode : Fin 3) := slot (middle (bitAt role mode,mode))
theorem role_decode (role : Fin 3) (b : Bool) (s : Fin 3) :
    (∃ t : Fin 3, roleSlot role t=slot (middle (b,s))) ↔ b=bitAt role s := by
  constructor
  · rintro ⟨t,h⟩
    have eq := middle_injective h
    obtain rfl : t=s := congrArg Prod.snd eq
    exact (congrArg Prod.fst eq).symm
  · rintro rfl; exact ⟨s,rfl⟩

inductive Label (k : ℕ)
  | zero | one | entry (i j : Fin k)
  deriving DecidableEq, Repr

/-- Slots at the first and last tile positions impose alphabets and path boundaries.
    Only the row selection occurrence carries an entry of the input matrix. -/
def label (k : ℕ) (i : AxisFramePolynomial.Var (frames k)) : Label k :=
  let pos := i.1.val
  let s := FreeSlotPolynomial.readName i.2
  if pos≥18*k*k then
    if s=slot (if pos-18*k*k=1 then 0 else 21) then .one else .zero
  else
    let row := pos/18/k
    let col := pos/18%k
    let side := pos/9%2
    let role : Fin 3 := ⟨pos/3%3,by omega⟩
    let along := if side=0 then col else row
    if pos%3=0 then
      if (s=slot (left false) ∧ ¬(role=2 ∧ along+1=k)) ∨
         (s=slot (left true) ∧ ¬(role=0 ∧ along=0)) then .one else .zero
    else if pos%3=2 then
      if ∃ t : Fin 3, s=slot (right t) then .one else .zero
    else if ∃ t : Fin 3, s=roleSlot role t then
      if side=0 ∧ role=1 ∧ s=roleSlot 1 1 then
        if h : row<k ∧ col<k then .entry ⟨row,h.1⟩ ⟨col,h.2⟩ else .zero
      else .one
    else .zero

def substitution {k : ℕ} {R : Type*} [Zero R] [One R] (A : Matrix (Fin k) (Fin k) R)
    (v : AxisFramePolynomial.Var (frames k)) : R :=
  match label k v with
  | .zero => 0
  | .one => 1
  | .entry i j => A i j

theorem ordinary {k : ℕ} {R : Type*} [Zero R] [One R] (A : Matrix (Fin k) (Fin k) R)
    (v : AxisFramePolynomial.Var (frames k)) : substitution A v=0 ∨ substitution A v=1 ∨
      ∃ i j, substitution A v=A i j := by
  unfold substitution
  cases label k v with
  | zero => exact Or.inl rfl
  | one => exact Or.inr (Or.inl rfl)
  | entry i j => exact Or.inr (Or.inr ⟨i,j,rfl⟩)

end D5.S3.Geometry.AngularReadouts.SlabRookIncidences
