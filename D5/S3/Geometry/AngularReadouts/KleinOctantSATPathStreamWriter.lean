/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathStreamWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathStreamWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Partition the exact intermediate graph payload into contiguous path, prohibition, and palette blocks. Finite stack programs write every block with an explicit cost in unary vertex numbers. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathNumberedRows
import D5.S3.Geometry.AngularReadouts.KleinOctantSATLiteralGraphFields

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathStreamWriter
open Complexity StackProgram
open KleinOctantSATPathNumberedRows (rows rowAt pathEnds banAxis)
open KleinOctantSATPathGraphFiles (pathCount)
open KleinOctantSATFormulaGraphWords (edgeBits)
open KleinOctantSATLiteralGraphFields (Piece word time program program_run nums labelsEncoding)
open KleinOctantSATAxisCycleWriter (bank unary)
open StackMachine (Registers)
set_option autoImplicit false

def legs (left base right : ℕ) := [(left,base),(base,base+1),(base+1,right)]
def bans (base first second : ℕ) := [(base,first),(base+1,second)]
def cycle (base : ℕ) := [(base,base+1),(base+1,base+2),(base+2,base)]

private theorem ranges (k p : ℕ) : (List.range p).flatMap (fun t =>
    (List.range k).map (fun j => k*t+j))=List.range (k*p) := by
  induction p with
  | zero => simp
  | succ p ih => rw [List.range_succ,List.flatMap_append, Nat.mul_succ, List.range_add,ih]; simp

theorem layout (v m : ℕ) (src : ℕ → ℕ × ℕ) : let p := pathCount v m; let palette := 2*v+2*p
    rows v m src=(List.range p).flatMap (fun t => let ab := pathEnds m src t
      legs ab.1 (2*v+2*t) (v+ab.2)) ++ ((List.range p).flatMap (fun t =>
        bans (2*v+2*t) (palette+banAxis m t 0) (palette+banAxis m t 1)) ++ cycle palette) := by
  let p := pathCount v m
  let pal := 2*v+2*p
  let atRow := rowAt v m src
  have partition (k off : ℕ) : ((List.range (k*p)).map (fun i => atRow (off+i)))=
      (List.range p).flatMap (fun t => (List.range k).map (fun j => atRow (off+(k*t+j)))) := by
    rw [←ranges]
    simp [List.map_flatMap,List.map_map,Function.comp_def]
  have path (t j : ℕ) (ht : t<p) (hj : j<3) :
      atRow (3*t+j)=KleinOctantSATPathNumberedRows.pathRow v t j (pathEnds m src t) := by
    change rowAt v m src _=_
    rw [rowAt,ite_eq_left (show 3*t+j<3*pathCount v m by change _<3*p; omega)]
    rw [show (3*t+j)/3=t by omega,show (3*t+j)%3=j by omega]
  have ban (t j : ℕ) (ht : t<p) (hj : j<2) :
      atRow (3*p+(2*t+j))=(2*v+(2*t+j),pal+banAxis m t j) := by
    change rowAt v m src _=_
    rw [rowAt,ite_eq_right (show ¬_<3*pathCount v m by change ¬_<3*p; omega),
      ite_eq_left (show _<5*pathCount v m by change _<5*p; omega),Nat.add_sub_cancel_left]
    dsimp only
    rw [show (2*t+j)/2=t by omega,show (2*t+j)%2=j by omega]
  have palette (j : ℕ) : atRow (5*p+j)=(pal+j,pal+(j+1)%3) := by
    change rowAt v m src _=_
    rw [rowAt,ite_eq_right (show ¬_<3*pathCount v m by change ¬_<3*p; omega),
      ite_eq_right (show ¬_<5*pathCount v m by change ¬_<5*p; omega),Nat.add_sub_cancel_left]
  change (List.range (5*p+3)).map atRow=_
  rw [List.range_add,List.map_append,List.map_map,show 5*p=3*p+2*p by omega,List.range_add,List.map_append,List.map_map]
  have first := partition 3 0
  simp only [Nat.zero_add] at first
  rw [first]
  change _ ++ (List.range (2*p)).map (fun i => atRow (3*p+i)) ++ _=_
  rw [partition, List.append_assoc]
  apply congrArg₂ List.append
  · apply List.flatMap_congr
    intro t ht
    have h := List.mem_range.mp ht
    simp [show List.range 3=[0,1,2] by decide,path t 1 h (by decide),
      path t 2 h (by decide),legs,KleinOctantSATPathNumberedRows.pathRow]
    exact path t 0 h (by decide)
  · apply congrArg₂ List.append
    · apply List.flatMap_congr
      intro t ht
      have h := List.mem_range.mp ht
      simp only [show List.range 2=[0,1] by decide,List.map_cons,List.map_nil,ban t 0 h (by decide),ban t 1 h (by decide)]
      simp [bans,pal,p,Nat.add_assoc]
    · change (List.range 3).map (fun i => atRow ((3*p+2*p)+i))=_
      rw [show 3*p+2*p=5*p by omega]
      simp [show List.range 3=[0,1,2] by decide,palette,cycle,pal,p]

inductive Block where | legs | bans | cycle

private def pieces : Block → List Piece
  | .legs => [.number 0,.number 1,.number 1,.ticks 1,.number 1,.ticks 1,.number 1,.number 2]
  | .bans => [.number 0,.number 1,.ticks 1,.number 0,.number 2]
  | .cycle => [.number 0,.ticks 1,.number 0,.ticks 1,.number 0,.ticks 2,.number 0,.ticks 2,.number 0,.number 0]

def writer (b : Block) := program (pieces b)
def encoding (b : Block) := labelsEncoding (pieces b)

def output (b : Block) (x y z : ℕ) := match b with
  | .legs => (legs x y z).flatMap edgeBits
  | .bans => (bans x y z).flatMap edgeBits
  | .cycle => (cycle x).flatMap edgeBits

def steps (b : Block) (x y z : ℕ) := match b with
  | .legs => 5*x+20*y+5*z+43
  | .bans => 10*x+5*y+5*z+28
  | .cycle => 30*x+53

theorem block_run (b : Block) (x y z n : ℕ) (out : Word) (r : Registers 8) :
    Exec (writer b) (writer b).start (bank (nums x y z) n out r) (steps b x y z)
      (true,bank (nums x y z) n ((output b x y z).reverse++out) r) := by
  have run := program_run (pieces b) (nums x y z) n out r
  have join (u k : ℕ) (w : Word) : unary u++(SAT.writeNat k++w)=SAT.writeNat (u+k)++w := by
    rw [←List.append_assoc,KleinOctantSATLiteralGraphFields.add_word]
  have bytes : (pieces b).flatMap (word (nums x y z))=output b x y z := by
    cases b <;> simp [pieces,output,legs,bans,cycle,edgeBits,word,nums,List.append_assoc,join,
      Nat.add_comm 1,Nat.add_comm 2]
  have cost : ((pieces b).map (time (nums x y z))).sum+1=steps b x y z := by
    cases b <;> simp [pieces,time,nums,steps] <;> omega
  rwa [bytes,cost] at run

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathStreamWriter
