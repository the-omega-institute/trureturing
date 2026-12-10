/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidBlockWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidBlockWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Write the twelve triangles of a hexagonal bipyramid using finite stack instructions, with exact output length and instruction count indexed by the endpoints and private vertex base. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidFiles

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidBlockWriter
open Complexity StackProgram KleinOctantSATLiteralGraphFields
open KleinOctantSATAxisClosedEdges (Corner panel)
open KleinOctantSATAxisCycleWriter (bank)
open KleinOctantSATAxisTableWords (Table file emit)
open KleinOctantSATAxisGraphWriter (blocks grouped inputRows)
open StackMachine (Registers)
set_option autoImplicit false

def index (a b k : ℕ) : Corner → ℕ
  | .inl flag => if flag then b else a
  | .inr j => k+j.val

def order : List Corner := (List.ofFn fun r : Fin 12 => List.ofFn (panel r)).flatten

def block (a b k : ℕ) := order.flatMap fun v => SAT.writeNat (index a b k v)

private def instructions : Corner → List Piece
  | .inl b => [.number (if b then 1 else 0)]
  | .inr j => [.ticks j.val,.number 2]

def writer := program (order.flatMap instructions)
def encoding := labelsEncoding (order.flatMap instructions)

private theorem field_bits (a b k : ℕ) (v : Corner) :
    (instructions v).flatMap (word (nums a b k))=SAT.writeNat (index a b k v) := by
  rcases v with f|j
  · cases f <;> simp [instructions,word,nums,index]
  · simp [instructions,word,nums,index,add_word,Nat.add_comm]

private theorem sum_order (f : Corner → ℕ) : (order.map f).sum =
    4*f (.inl false)+4*f (.inl true)+4*f (.inr 0)+4*f (.inr 1)+4*f (.inr 2)+4*f (.inr 3)+6*f (.inr 4)+6*f (.inr 5) := by
  let copies : List Corner := List.replicate 4 (.inl false)++List.replicate 4 (.inl true)++
    List.replicate 4 (.inr 0)++List.replicate 4 (.inr 1)++List.replicate 4 (.inr 2)++List.replicate 4 (.inr 3)++
    List.replicate 6 (.inr 4)++List.replicate 6 (.inr 5)
  have perm : order.Perm copies := by decide +kernel
  rw [(perm.map f).sum_eq]
  simp only [copies,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate_nat]

theorem block_length (a b k : ℕ) : (block a b k).length=4*a+4*b+28*k+114 := by
  simp only [block,List.length_flatMap]
  rw [sum_order]
  simp [index]; omega

theorem block_run (a b k n : ℕ) (out : Word) (r : Registers 8) :
    Exec writer writer.start (bank (nums a b k) n out r) (20*a+20*b+140*k+401)
      (true,bank (nums a b k) n ((block a b k).reverse++out) r) := by
  have run := program_run (order.flatMap instructions) (nums a b k) n out r
  have bits : (order.flatMap instructions).flatMap (word (nums a b k))=block a b k := by
    simp only [List.flatMap_assoc,field_bits,block]
  have cost : ((order.flatMap instructions).map (time (nums a b k))).sum+1=20*a+20*b+140*k+401 := by
    have group (xs : List Corner) : ((xs.flatMap instructions).map (time (nums a b k))).sum=
        (xs.map (fun v => ((instructions v).map (time (nums a b k))).sum)).sum := by
      induction xs with
      | nil => rfl
      | cons v vs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
    rw [group,sum_order]
    simp [instructions,time,nums]; omega
  rwa [bits,cost] at run

def segment {v n : ℕ} (rs : Fin n → Fin 2 → Fin v) (k : ℕ) :=
  blocks (fun i => block (rs i 0) (rs i 1) (k+6*i.val))

theorem segment_succ {v n : ℕ} (rs : Fin (n+1) → Fin 2 → Fin v) (k : ℕ) :
    segment rs k=block (rs 0 0) (rs 0 1) k++segment (Fin.tail rs) (k+6) := by
  simp only [segment,blocks,List.ofFn_succ,List.flatten_cons,Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  congr 2
  apply congrArg List.ofFn; funext i
  simp only [Fin.tail_def,Fin.val_succ]
  rw [show k+6*(i.val+1)=k+6+6*i.val by omega]

theorem file_layout (G : Table 2) :
    file (KleinOctantSATBipyramidFiles.table G)=
      SAT.writeNat (G.vertices+G.rows*6)++SAT.writeNat (G.rows*12)++segment G.atIndex G.vertices := by
  let T := KleinOctantSATBipyramidFiles.table G
  let row (i : Fin T.rows) := emit (fun x : Fin T.vertices => SAT.writeNat x.val) (T.atIndex i)
  have piece (e : Fin G.rows) : blocks (fun j : Fin 12 => row (finProdFinEquiv (e,j)))=
      block (G.atIndex e 0) (G.atIndex e 1) (G.vertices+6*e.val) := by
    have point (r : Fin 12) (j : Fin 3) : (T.atIndex (finProdFinEquiv (e,r)) j).val=
        index (G.atIndex e 0) (G.atIndex e 1) (G.vertices+6*e.val) (panel r j) := by
      rw [KleinOctantSATBipyramidFiles.row_indices]
      cases panel r j with
      | inl b => cases b <;> rfl
      | inr t => change G.vertices+e.val*6+t.val=G.vertices+6*e.val+t.val; omega
    simp only [blocks,row,emit,List.flatMap_def,List.map_ofFn,point,
      block,order,List.map_flatten,Function.comp_def,List.flatten_flatten]
  have rows : emit (emit (fun x : Fin T.vertices => SAT.writeNat x.val)) T.atIndex=blocks row := by
    simp [emit,blocks,row,List.flatMap_def,List.map_ofFn,Function.comp_def]
  change SAT.writeNat T.vertices++SAT.writeNat T.rows++_ = _
  rw [rows]
  congr 1
  change blocks row=_
  exact (grouped (m:=G.rows) (n:=12) row).trans (by simp only [piece,segment])

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidBlockWriter
