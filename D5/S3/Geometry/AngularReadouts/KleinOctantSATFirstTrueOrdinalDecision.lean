/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueOrdinalDecision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueOrdinalDecision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One binary single-tape machine decides a mixed first-true graph edge from the original CNF and two unary vertex indices. The directory, query fields and their sequencing are computed in the same execution. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueOrdinalInput

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueOrdinalDecision
open Complexity StackProgram KleinOctantSATFirstTrueOrdinalInput
open KleinOctantSATClauseConflictGraph KleinOctantSATClauseFreeVariables KleinOctantSATFirstTrueGraph
open KleinOctantSATFirstTrueSourceAddress (prior before input)
open KleinOctantSATFirstTrueAddressFields (record)
open KleinOctantSATFirstTrueAddressSweep (addresses directory)
open StackMachine (Registers set)
set_option autoImplicit false

def source (f : SAT.CNF) (v : Var f) (b : Bool) (i : Occ f) := packet b v.val i.val (SAT.encode f)
private theorem indices (f : SAT.CNF) (v : Var f) (i : Occ f) :
    v.val < (SAT.encode f).length ∧ i.val < (SAT.encode f).length := by
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp v.property
  have hv := KleinOctantLiteralListReduction.index_lt (List.get_mem f (row f j)) (literal_mem f j)
  change (lit f j).var=v.val at eq
  rw [eq] at hv
  have h := KleinOctantSATClauseQuotaReduction.counts f
  exact ⟨hv,by have := i.isLt; omega⟩

theorem source_length (f : SAT.CNF) (v : Var f) (b : Bool) (i : Occ f) :
    (source f v b i).length ≤ 3*(SAT.encode f).length+1 := by
  obtain ⟨h,k⟩ := indices f v i
  simp only [source,packet,variableField,List.length_append,List.length_cons,SATBounds.writeNat_length]
  omega

private def querySlot (j : Fin 4) : Fin 13 := ⟨j.val,by omega⟩
def assemble := seq prepare (seq (StackFrame.lift selectSlot KleinOctantSATFirstTrueRecordReader.select)
  (StackWords.transfer (k:=12) 1 0))
def program := seq assemble (StackFrame.lift querySlot KleinOctantSATFirstTrueQueryMachine.program)
private def assembleEncoding := KleinOctantSATFirstTrueOrdinalInput.encoding.sum
  (KleinOctantSATFirstTrueRecordReader.encoding.sum (Encoding.fin 3))
noncomputable def machine := compile program (assembleEncoding.sum KleinOctantSATFirstTrueQueryMachine.encoding)

theorem assemble_run (f : SAT.CNF) (v : Var f) (b : Bool) (i : Occ f) :
    ∃ t mid, t ≤ 850*((SAT.encode f).length+1)^2 ∧
      Exec assemble assemble.start (initial (source f v b i)) t (true,mid) ∧
      StackFrame.pull querySlot mid=KleinOctantSATFirstTrueLiteralProbe.bank (input f v b i) 0 0 0 := by
  let w := SAT.encode f
  let L := w.length
  let xs := addresses (f.length+1) f
  let a := ((prior f i).length,(before f (row f i)).length)
  let raw := variableField b v.val ++ record a.1 a.2
  have queryEq : input f v b i=raw++w := by simp [input,KleinOctantSATFirstTrueQueryMachine.query,
    raw,variableField,record,a,w,List.append_assoc]
  obtain ⟨t,mid,ht,hd,prep,src,spare,view⟩ := prepare_run f b v.val i.val
  have hit := KleinOctantSATFirstTrueDirectoryLookup.lookup f i
  obtain ⟨u,rest,hu,sel⟩ := KleinOctantSATFirstTrueRecordReader.select_run xs i.val a hit (variableField b v.val).reverse
  obtain ⟨s,sr,fields,frame⟩ := StackFrame.exec_lift selectSlot (by decide +revert) _ sel mid view
  have s0 : s 0=w := (frame 0 (by decide)).trans src
  have s1 : s 1=raw.reverse := by
    rw [show raw.reverse = (record a.1 a.2).reverse ++ (variableField b v.val).reverse from List.reverse_append]
    exact congrFun fields 1
  have s2 : s 2=[] := congrFun fields 2
  have s3 : s 3=[] := (frame 3 (by decide)).trans spare
  have flush := StackWords.exec_transfer (k:=12) 1 0 (by decide) s
  rw [s1,s0,List.length_reverse,List.reverse_reverse,←queryEq] at flush
  let out := set (set s 1 []) 0 (input f v b i)
  have ready : StackFrame.pull querySlot out=KleinOctantSATFirstTrueLiteralProbe.bank (input f v b i) 0 0 0 := by
    funext j; fin_cases j <;> first | rfl | exact s2 | exact s3
  refine ⟨_,out,?_,exec_seq _ _ prep (exec_seq _ _ sr flush),ready⟩
  have sz := KleinOctantSATFirstTrueSourceAddress.input_length f v b i
  rw [queryEq,List.length_append] at sz
  obtain ⟨hv,hi⟩ := indices f v i
  change t ≤ 2*v.val+2*i.val+5*L+16+185*(L+1)^2 at ht
  change (directory f).length ≤ L+185*(L+1)^2 at hd
  change u ≤ 3*(directory f).length+4 at hu
  change raw.length+L ≤ 3*L+3 at sz
  change v.val<L at hv
  change i.val<L at hi
  change t+(u+(2*raw.length+2)) ≤ 850*(L+1)^2
  nlinarith only [ht,hd,hu,sz,hv.le,hi.le,Nat.zero_le L,Nat.zero_le (L^2)]

theorem stack_run (f : SAT.CNF) (v : Var f) (b : Bool) (i : Occ f) :
    ∃ n out, n ≤ 900*((SAT.encode f).length+1)^2 ∧ StackMachine.runInput machine n (source f v b i) =
      some (decide (adjacent f (.inl (v,b)) (.inr i)),out) := by
  obtain ⟨t,mid,ht,assembly,ready⟩ := assemble_run f v b i
  obtain ⟨tail,eq⟩ := KleinOctantSATFirstTrueSourceAddress.source_split f i
  obtain ⟨u,out,hu,h⟩ := KleinOctantSATFirstTrueQueryMachine.query_run b v.val (before f (row f i))
    (prior f i) (lit f i) tail
  rw [←eq] at hu h
  change u ≤ 8*((input f v b i).length+1) at hu
  simp only [propext (KleinOctantSATFirstTrueSourceAddress.local_iff f v b i)] at h
  obtain ⟨last,check,_,_⟩ := StackFrame.exec_lift querySlot (by decide +revert) _ h mid ready
  have all := exec_seq _ _ assembly check
  refine ⟨t+u,last,?_,?_⟩
  · have bound := KleinOctantSATFirstTrueSourceAddress.input_length f v b i
    nlinarith only [ht,hu,bound,Nat.zero_le (SAT.encode f).length,Nat.zero_le ((SAT.encode f).length^2)]
  · exact compile_exec _ all

theorem tape_run (f : SAT.CNF) (v : Var f) (b : Bool) (i : Occ f) :
    ∃ t tape, t ≤ 50000000*((SAT.encode f).length+1)^4 ∧
      Complexity.runInput (StackCompile.compile machine) t (source f v b i) =
        some (decide (adjacent f (.inl (v,b)) (.inr i)),tape) := by
  let L := (SAT.encode f).length
  let Q := (source f v b i).length
  obtain ⟨u,out,hu,run⟩ := stack_run f v b i
  obtain ⟨t,tape,ht,h,_⟩ := StackCompile.simulate machine u _ _ run
  have len := source_length f v b i
  change Q ≤ 3*L+1 at len
  change u ≤ 900*(L+1)^2 at hu
  refine ⟨t,tape,ht.trans ?_,h⟩
  change 2*Q+2*12+9+u*(4*((12+1)*(Q+u+1)+1)+13) ≤ 50000000*(L+1)^4
  calc
    _ ≤ 2*(3*L+1)+2*12+9+900*(L+1)^2*(4*(13*(3*L+1+900*(L+1)^2+1)+1)+13) := by gcongr
    _ ≤ _ := by ring_nf; omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueOrdinalDecision
