/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantHeaderTags
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantHeaderTags
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A uniform binary transducer marks the ends of the paired grid length, row count and precision with separate tracks while preserving every original bit. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPermissionTape

namespace D5.S3.Geometry.AngularReadouts.KleinOctantHeaderTags
set_option autoImplicit false

open Complexity StackProgram
open StackMachine (Registers set)

abbrev Phase := Fin 4

def next (s : Phase) (v : Bool) : Phase := if v then s else ⟨s.val-1,by have := s.isLt; omega⟩
def flag (s target : Phase) (v : Bool) := !v && decide (s=target)

def block (s : Phase) (v : Bool) := [v,flag s 3 v,flag s 2 v,flag s 1 v]

def tags (s : Phase) : List Bool → List Bool
  | [] => []
  | v::xs => block s v ++ tags (next s v) xs

theorem length_tags (s : Phase) (xs : List Bool) : (tags s xs).length=4*xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons v xs ih => simp [tags,block,ih]; omega

/-- Column zero keeps the original bit. Columns one, two and three mark successive headers. -/
inductive Label where
  | read (s : Phase)
  | value (s : Phase) (v : Bool)
  | first (s : Phase) (v : Bool)
  | second (s : Phase) (v : Bool)
  | third (s : Phase) (v : Bool)
  | done
  deriving DecidableEq, Fintype

def tagger : Program 1 Label where
  start := .read 3
  code
    | .read s => .pop 0 .done (.value s false) (.value s true)
    | .value s v => .push 1 v (.first s v)
    | .first s v => .push 1 (flag s 3 v) (.second s v)
    | .second s v => .push 1 (flag s 2 v) (.third s v)
    | .third s v => .push 1 (flag s 1 v) (.read (next s v))
    | .done => .halt true

private def frame (input out : List Bool) : Registers 1 := fun j => if j=0 then input else out
private theorem setInput (input out v : List Bool) : set (frame input out) 0 v=frame v out := by
  funext j; fin_cases j <;> rfl
private theorem setOutput (input out v : List Bool) : set (frame input out) 1 v=frame input v := by
  funext j; fin_cases j <;> rfl

private theorem tag_run (s : Phase) (input out : List Bool) :
    Exec tagger (.read s) (frame input out) (5*input.length+2)
      (true,frame [] ((tags s input).reverse++out)) := by
  induction input generalizing s out with
  | nil => exact .next (congrArg (fun r => Sum.inr (Label.done,r)) (setInput [] out [])) (.halt rfl)
  | cons v xs ih =>
    let a := flag s 3 v
    let b := flag s 2 v
    let c := flag s 1 v
    have pop : step tagger (.read s) (frame (v::xs) out)=.inr (.value s v,frame xs out) := by
      cases v <;> exact congrArg (fun r => Sum.inr (_,r)) (setInput _ _ _)
    have rest := ih (next s v) (c::b::a::v::out)
    rw [show 5*(v::xs).length+2=5*xs.length+2+1+1+1+1+1 by simp; omega]
    have e := Exec.next pop (.next (congrArg (fun r => Sum.inr (Label.first s v,r)) (setOutput xs out (v::out)))
      (.next (congrArg (fun r => Sum.inr (Label.second s v,r)) (setOutput xs (v::out) (a::v::out)))
      (.next (congrArg (fun r => Sum.inr (Label.third s v,r)) (setOutput xs (a::v::out) (b::a::v::out)))
      (.next (congrArg (fun r => Sum.inr (Label.read (next s v),r)) (setOutput xs (b::a::v::out) (c::b::a::v::out))) rest))))
    simpa only [tags,List.reverse_append,List.append_assoc,block,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.singleton_append,a,b,c] using e

private noncomputable def labels : Encoding Label :=
  let e := (Fintype.equivFin Label).trans (finCongr (show Fintype.card Label=Fintype.card Label-1+1 by
    have := Fintype.card_pos_iff.mpr (⟨Label.done⟩ : Nonempty Label)
    omega))
  ⟨_,e,e.symm,e.symm_apply_apply⟩

private def program := seq tagger (StackWords.transfer (k:=1) 1 0)
noncomputable def stack := StackProgram.compile program (labels.sum (Encoding.fin 3))

theorem run_stack (xs : Word) : ∃ out, StackMachine.runInput stack (13*xs.length+4) xs=
    some (true,out) ∧ out 0=tags 3 xs := by
  let coded := tags 3 xs
  have read := tag_run 3 xs []
  rw [List.append_nil] at read
  have put := StackWords.exec_transfer (k:=1) 1 0 (by decide) (frame [] coded.reverse)
  change Exec _ _ _ (2*coded.reverse.length+2) (true,set (set _ 1 []) 0 (coded.reverse.reverse++[])) at put
  rw [List.length_reverse,List.reverse_reverse,List.append_nil,setOutput,setInput] at put
  have e := exec_seq _ _ read put
  have len : coded.length=4*xs.length := length_tags ..
  rw [len,show 5*xs.length+2+(2*(4*xs.length)+2)=13*xs.length+4 by omega] at e
  exact ⟨_,compile_exec _ e,rfl⟩

theorem polytime : PolyTime (tags 3) := by
  apply StackCompile.polyTime_of_stack stack (fun n => 13*n+4)
  · exact ⟨13,1,by intro n; simp [powerBound_eq]; omega⟩
  · intro xs
    obtain ⟨out,h,v⟩ := run_stack xs
    exact ⟨_,out,le_rfl,h,v⟩

/-- The j-th mark appears exactly on a zero preceded by the appropriate number of zeros. -/
private theorem mark_at (s q : Phase) (nonzero : 0<q.val) (xs : Word) (i : ℕ) :
    (tags s xs)[4*i+(4-q.val)]?=some true ↔
      xs[i]?=some false ∧ (xs.take i).count false+q.val=s.val := by
  induction xs generalizing s i with
  | nil => simp [tags]
  | cons v xs ih =>
    cases i with
    | zero =>
      fin_cases q <;> fin_cases s <;> cases v <;> first | contradiction | simp [tags,block,flag]
    | succ i =>
      have le : (block s v).length≤4*(i+1)+(4-q.val) := by simp [block]; omega
      have sub : 4*(i+1)+(4-q.val)-(block s v).length=4*i+(4-q.val) := by simp [block]; omega
      rw [tags,List.getElem?_append_right le,sub,ih]
      simp only [List.getElem?_cons_succ,List.take_succ_cons,List.count_cons]
      cases v
      · simp [next]
        omega
      · simp [next]

theorem data_at (s : Phase) (xs : Word) (i : ℕ) : (tags s xs)[4*i]?=xs[i]? := by
  induction xs generalizing s i with
  | nil => simp [tags]
  | cons v xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have le : (block s v).length≤4*(i+1) := by simp [block]
      have sub : 4*(i+1)-(block s v).length=4*i := by simp [block]; omega
      rw [tags,List.getElem?_append_right le,sub,ih,List.getElem?_cons_succ]

private theorem delimiter (xs : Word) (n : ℕ) :
    (xs[n]?=some false ∧ (xs.take n).count false=0) ↔ ∃ tail, xs=SAT.writeNat n++tail := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [SAT.writeNat]
    | cons v vs => cases v <;> simp [SAT.writeNat]
  | succ n ih =>
    cases xs with
    | nil => simp [SAT.writeNat]
    | cons v vs =>
      cases v <;> simp [SAT.writeNat,ih]

private theorem after_header (q : Phase) (hq : 0<q.val) (s : Phase) (hs : 0<s.val)
    (n i : ℕ) (tail : Word) :
    ((tags s (SAT.writeNat n++tail))[4*(n+1+i)+(4-q.val)]?=some true) ↔
      (tags (next s false) tail)[4*i+(4-q.val)]?=some true := by
  rw [mark_at s q hq,mark_at _ q hq,StackParse.writeNat_eq]
  simp only [List.append_assoc,List.singleton_append]
  have lo : n≤n+1+i := by omega
  have sub : n+1+i-n=i+1 := by omega
  rw [List.getElem?_append_right (by simpa using lo),List.take_append]
  have no : (List.replicate n true).count false=0 := List.count_eq_zero.mpr (by simp)
  simp [sub,Nat.min_eq_right lo,next,no]
  omega

/-- These three local tests reconstruct both dimensions and the outer length even on arbitrary inputs. -/
theorem headers (xs : Word) (a m b : ℕ) :
    ((tags 3 xs)[4*a+1]?=some true ∧
      (tags 3 xs)[4*(a+1+m)+2]?=some true ∧
      (tags 3 xs)[4*(a+1+(m+1+b))+3]?=some true) ↔
      ∃ tail, xs=SAT.writeNat a++(SAT.writeNat m++(SAT.writeNat b++tail)) := by
  have first (q : Phase) (hq : 0<q.val) (ys : Word) (i : ℕ) :
      (tags q ys)[4*i+(4-q.val)]?=some true ↔ ∃ tail, ys=SAT.writeNat i++tail := by
    rw [mark_at q q hq,←delimiter]
    simp
  have a_mark := first 3 (by decide) xs a
  constructor
  · rintro ⟨ha,hm,hb⟩
    obtain ⟨ys,rfl⟩ := a_mark.1 ha
    have hm' := (after_header 2 (by decide) 3 (by decide) a m ys).1 hm
    obtain ⟨zs,rfl⟩ := (first 2 (by decide) ys m).1 hm'
    have hb' := (after_header 1 (by decide) 3 (by decide) a (m+1+b) _).1 hb
    have hb'' := (after_header 1 (by decide) 2 (by decide) m b zs).1 hb'
    obtain ⟨tail,rfl⟩ := (first 1 (by decide) zs b).1 hb''
    exact ⟨tail,rfl⟩
  · rintro ⟨tail,rfl⟩
    refine ⟨a_mark.2 ⟨_,rfl⟩,(after_header 2 (by decide) 3 (by decide) a m _).2 ?_,
      (after_header 1 (by decide) 3 (by decide) a (m+1+b) _).2 ?_⟩
    · exact (first 2 (by decide) _ m).2 ⟨_,rfl⟩
    · exact (after_header 1 (by decide) 2 (by decide) m b _).2 ((first 1 (by decide) _ b).2 ⟨_,rfl⟩)


end D5.S3.Geometry.AngularReadouts.KleinOctantHeaderTags
