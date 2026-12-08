/- GID: D5/S3/Geometry/AngularReadouts/PackedRayFrames
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PackedRayFrames
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Regroup binary ray batches into triples across every boundary, retaining at most two dangling digits and four compressed gate runs per batch. -/
import D5.S3.Geometry.AngularReadouts.BinaryRayTrace
import D5.S3.Geometry.AngularReadouts.IntervalBlueprintSlots

namespace D5.S3.Geometry.AngularReadouts.PackedRayFrames
open BlueprintRayAddress IntervalBlueprintSlots IntervalSlotReader
set_option autoImplicit false

inductive Buffer
  | empty | one (a : Fin 4) | two (a b : Fin 4)
  deriving Repr

def Buffer.word : Buffer → Word
  | .empty => [] | .one a => [a] | .two a b => [a,b]

inductive Piece
  | single (k : Block) | uniform (d : Fin 4) (n : ℕ)

def Piece.blocks : Piece → List Block
  | .single k => [k]
  | .uniform d n => List.replicate n (d,d,d)

private def aligned (d : Fin 4) (n : ℕ) : List Piece × Buffer :=
  ([.uniform d (n/3)], match n%3 with | 0 => .empty | 1 => .one d | _ => .two d d)

private def prepend (k : Block) (out : List Piece × Buffer) : List Piece × Buffer :=
  (.single k :: out.1,out.2)

private def push : Buffer → Fin 4 → ℕ → List Piece × Buffer
  | .empty,d,n => aligned d n
  | .one a,_,0 => ([],.one a)
  | .one a,d,1 => ([],.two a d)
  | .one a,d,n+2 => prepend (a,d,d) (aligned d n)
  | .two a b,_,0 => ([],.two a b)
  | .two a b,d,n+1 => prepend (a,b,d) (aligned d n)

def pack : Buffer → List BinaryRayTrace.Batch → List Piece × Buffer
  | buf,[] => ([],buf)
  | buf,(d,n)::bs =>
    let fst := push buf d 1
    let rst := push fst.2 1 n
    let tail := pack rst.2 bs
    (fst.1 ++ rst.1 ++ tail.1,tail.2)

def frameWord (ps : List Piece) := word (ps.flatMap Piece.blocks)

private theorem word_append (l r : List Block) : word (l++r)=word l++word r := by
  simp [word]

private theorem uniform_word (d : Fin 4) (n : ℕ) :
    word (List.replicate n (d,d,d))=List.replicate (3*n) d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change d::d::d::word (List.replicate n (d,d,d))=_
    rw [ih,show 3*(n+1)=3*n+3 by omega]
    simp [List.replicate_succ]

private theorem aligned_spec (d : Fin 4) (n : ℕ) :
    frameWord (aligned d n).1 ++ (aligned d n).2.word=List.replicate n d := by
  have split : 3*(n/3)+n%3=n := by omega
  have full : frameWord (aligned d n).1=List.replicate (3*(n/3)) d := by
    simpa [frameWord,aligned,Piece.blocks] using uniform_word d (n/3)
  have residual : (aligned d n).2.word=List.replicate (n%3) d := by
    rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h|h|h <;> simp [aligned,h,Buffer.word]
  rw [full,residual,← List.replicate_add,split]

private theorem push_spec (buf : Buffer) (d : Fin 4) (n : ℕ) :
    frameWord (push buf d n).1 ++ (push buf d n).2.word=buf.word++List.replicate n d := by
  cases buf with
  | empty => exact aligned_spec d n
  | one a =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        change a::d::d::(frameWord (aligned d n).1 ++ (aligned d n).2.word)=_
        rw [aligned_spec]
        rfl
  | two a b =>
    cases n with
    | zero => rfl
    | succ n =>
      change a::b::d::(frameWord (aligned d n).1 ++ (aligned d n).2.word)=_
      rw [aligned_spec]
      rfl

private theorem push_count (buf : Buffer) (d : Fin 4) (n : ℕ) : (push buf d n).1.length≤2 := by
  fun_cases push buf d n <;> simp [aligned,prepend]

theorem pack_count (buf : Buffer) (bs : List BinaryRayTrace.Batch) :
    (pack buf bs).1.length ≤ 4*bs.length := by
  induction bs generalizing buf with
  | nil => exact le_refl _
  | cons b bs ih =>
    obtain ⟨d,n⟩ := b
    have fst := push_count buf d 1
    have rst := push_count (push buf d 1).2 1 n
    have tail := ih (push (push buf d 1).2 1 n).2
    simp only [pack,List.length_append,List.length_cons]
    omega

theorem pack_word (buf : Buffer) (bs : List BinaryRayTrace.Batch) :
    frameWord (pack buf bs).1 ++ (pack buf bs).2.word = buf.word++bs.flatMap BinaryRayTrace.digits := by
  induction bs generalizing buf with
  | nil => simp [pack,frameWord,word]
  | cons b bs ih =>
    obtain ⟨d,n⟩ := b
    let fst := push buf d 1
    let rst := push fst.2 1 n
    change frameWord (fst.1++rst.1++(pack rst.2 bs).1) ++ (pack rst.2 bs).2.word=_
    have add (ps qs : List Piece) : frameWord (ps++qs)=frameWord ps++frameWord qs := by
      simp [frameWord,word_append]
    rw [add,add,List.append_assoc,List.append_assoc, ih,← List.append_assoc (frameWord rst.1),
        push_spec fst.2 1 n,List.append_assoc fst.2.word,← List.append_assoc (frameWord fst.1),
        push_spec buf d 1]
    simp [BinaryRayTrace.digits,List.append_assoc]

/-- Complete the ray record with its counted central suffix, including a frame
    split across the last corner and the first central digit. -/
def withZeros (bs : List BinaryRayTrace.Batch) (n : ℕ) : List Piece × Buffer :=
  let (ps,buf) := pack .empty bs
  let (tail,rest) := push buf 0 n
  (ps++tail,rest)

theorem withZeros_word (bs : List BinaryRayTrace.Batch) (n : ℕ) :
    frameWord (withZeros bs n).1 ++ (withZeros bs n).2.word =
      bs.flatMap BinaryRayTrace.digits ++ List.replicate n 0 := by
  simp only [withZeros,frameWord,List.flatMap_append,word_append,List.append_assoc]
  rw [show ∀ buf, word ((push buf 0 n).1.flatMap Piece.blocks) ++ (push buf 0 n).2.word =
      buf.word ++ List.replicate n 0 from fun buf => push_spec buf 0 n]
  rw [← List.append_assoc]
  change (frameWord (pack .empty bs).1 ++ (pack .empty bs).2.word) ++ _=_
  rw [pack_word]
  rfl

theorem withZeros_count (bs : List BinaryRayTrace.Batch) (n : ℕ) :
    (withZeros bs n).1.length ≤ 4*bs.length+2 := by
  simp only [withZeros,List.length_append]
  exact Nat.add_le_add (pack_count _ _) (push_count _ _ _)

abbrev GateRun := Gate × ℕ
def expand (rs : List GateRun) := rs.flatMap (fun r => List.replicate r.2 r.1)

def compressedGates : Fin 3 → List Piece → List GateRun
  | _,[] => []
  | c,.single k::ps =>
    let out := frameRead c k
    (out.1,1)::compressedGates out.2 ps
  | c,.uniform d n::ps => ((frameRead c (d,d,d)).1,n)::compressedGates c ps

theorem compressed_count (c : Fin 3) (ps : List Piece) :
    (compressedGates c ps).length=ps.length := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [compressedGates,ih]

private theorem returns_offset : ∀ (c : Fin 3) (d : Fin 4), (frameRead c (d,d,d)).2=c := by decide

theorem compressed_exact (c : Fin 3) (ps : List Piece) :
    expand (compressedGates c ps)=gates c (ps.flatMap Piece.blocks) := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | single k =>
      change (frameRead c k).1::expand (compressedGates (frameRead c k).2 ps)=_
      rw [ih]; rfl
    | uniform d n =>
      change List.replicate n (frameRead c (d,d,d)).1 ++ expand (compressedGates c ps)=_
      rw [ih]
      induction n with
      | zero => rfl
      | succ n ih' =>
        simp only [List.replicate_succ,List.cons_append,List.flatMap_cons,Piece.blocks] at ih' ⊢
        simp [gates,returns_offset,ih']

end D5.S3.Geometry.AngularReadouts.PackedRayFrames
