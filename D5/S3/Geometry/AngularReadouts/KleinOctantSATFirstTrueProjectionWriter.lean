/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueProjectionWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueProjectionWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Render the entire signed rational projection from a counted name directory followed by five unary run lengths. Include output reversal, prove a linear stack bound and a quadratic single-tape bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueChoiceWriter
import D5.S0.Computability.BinaryMachine.StackFrame
import D5.S0.Computability.BinaryMachine.StackCompile

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionWriter
open Complexity StackProgram
open StackMachine (Registers set)
open KleinOctantSATFirstTrueProjectionBlocks (choice blocks)
open KleinOctantSATFirstTrueProjectionLength (bits bits_append block_length)
open KleinOctantSATFirstTrueChoiceWriter (bank)
open KleinOctantSATFirstTrueConstantWriter (counts)
open KleinOctantSATFirstTrueVertexNumbers (nameList)
open KleinOctantSATFirstTrueSourceProjection (sizes)
open KleinOctantSATFirstTrueProjectionDirectory (directory)
set_option autoImplicit false

private def slot (i : Fin 3) : Fin 4 := ⟨i.val,by omega⟩
private def suffixProg := StackFrame.lift slot KleinOctantSATFirstTrueConstantWriter.program
def program := seq KleinOctantSATFirstTrueChoiceWriter.program (seq suffixProg (StackWords.transfer 2 0))
def machine := compile program (KleinOctantSATFirstTrueChoiceWriter.encoding.sum
  (KleinOctantSATFirstTrueConstantWriter.encoding.sum (Encoding.fin 3)))

def file (ns : List ℕ) (m q e : ℕ) :=
  let v := 2*ns.length+m+q
  SAT.writeList SAT.writeNat ns++counts m q v (e+2*v)
def ticks (ns : List ℕ) (m q e : ℕ) :=
  let v := 2*ns.length+m+q
  KleinOctantSATFirstTrueChoiceWriter.cost ns+(KleinOctantSATFirstTrueConstantWriter.cost m q v (e+2*v)+
    (2*(bits (blocks ns m q e)).length+2))
def initial (w : Word) : Registers 3 := fun i => if i=0 then w else []

theorem render (ns : List ℕ) (m q e : ℕ) : Exec program program.start (initial (file ns m q e)) (ticks ns m q e)
    (true,bank (bits (blocks ns m q e)) 0 [] []) := by
  let v := 2*ns.length+m+q
  let tail := counts m q v (e+2*v)
  let pre := (bits (ns.flatMap choice)).reverse
  let out := bits (blocks ns m q e)
  have h := KleinOctantSATFirstTrueChoiceWriter.program_run ns tail []
  rw [List.append_nil] at h
  have start : bank (SAT.writeList SAT.writeNat ns++tail) 0 [] []=initial (file ns m q e) := by
    funext i; fin_cases i <;> rfl
  rw [start] at h
  have c := KleinOctantSATFirstTrueConstantWriter.program_run ns m q e []
  dsimp only at c
  rw [List.append_nil] at c
  let mid := bank tail 0 pre []
  have view : StackFrame.pull slot mid=KleinOctantSATFirstTrueConstantWriter.bank tail 0 pre := by
    funext i; fin_cases i <;> rfl
  obtain ⟨r,hc,post,frame⟩ := StackFrame.exec_lift slot (by decide +revert) _ c mid view
  have eq : r=bank [] 0 out.reverse [] := by
    funext i; fin_cases i
    · exact congrFun post 0
    · exact congrFun post 1
    · exact congrFun post 2
    · exact frame _ (by decide)
  rw [eq] at hc
  let b := bank [] 0 out.reverse []
  have mv := StackWords.exec_transfer (k:=3) 2 0 (by decide) b
  change Exec _ _ b (2*out.reverse.length+2) (true,set (set b 2 []) 0 (out.reverse.reverse++[])) at mv
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at mv
  have done' : set (set b 2 []) 0 out=bank out 0 [] [] := by funext i; fin_cases i <;> rfl
  rw [done'] at mv
  exact exec_seq _ _ h (exec_seq _ _ hc mv)

theorem stack_bound (ns : List ℕ) (m q e : ℕ) : ticks ns m q e≤8*(bits (blocks ns m q e)).length+8 := by
  have names := KleinOctantSATFirstTrueChoiceWriter.cost_le_output ns
  have rest := KleinOctantSATFirstTrueConstantWriter.cost_le_bits ns m q e
  have pre : (bits (ns.flatMap choice)).length ≤ (bits (blocks ns m q e)).length := by
    simp only [blocks,bits_append,List.length_append]; omega
  dsimp only [ticks] at *
  omega

private theorem name_length (ns : List ℕ) :
    (SAT.writeList SAT.writeNat ns).length=(ns.map (fun n => n+2)).sum+1 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [SAT.writeList,List.length_append,SATBounds.writeNat_length,List.length_cons,SAT.writeValues,
      List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem length_comparison (ns : List ℕ) (m q e : ℕ) : let Q := (file ns m q e).length
    let D := (bits (blocks ns m q e)).length; Q≤D ∧ D≤8*Q := by
  have names (xs : List ℕ) : (xs.map (fun n => n+2)).sum≤(xs.map (fun n => 15+4*n)).sum ∧
      (xs.map (fun n => 15+4*n)).sum≤8*(xs.map (fun n => n+2)).sum := by
    induction xs with
    | nil => decide
    | cons n xs ih => simp only [List.map_cons,List.sum_cons]; omega
  have h := names ns
  simp only [file,counts,List.length_append,name_length,block_length,bits,SAT.writeValues,SATBounds.writeNat_length,List.length_nil]
  omega

theorem single_tape (ns : List ℕ) (m q e : ℕ) : let w := file ns m q e; let out := bits (blocks ns m q e)
    ∃ t tape, t ≤ 1600*(out.length+1)^2 ∧ Complexity.runInput (StackCompile.compile machine) t w=some (true,tape) ∧
      tape.output=out := by
  let Q := (file ns m q e).length
  let D := (bits (blocks ns m q e)).length
  let u := ticks ns m q e
  have hu : u ≤ 8*D+8 := stack_bound ..
  have hq : Q≤D := (length_comparison ns m q e).1
  have ex := render ns m q e
  have compiled := compile_exec (KleinOctantSATFirstTrueChoiceWriter.encoding.sum
    (KleinOctantSATFirstTrueConstantWriter.encoding.sum (Encoding.fin 3))) ex
  have stack : StackMachine.runInput machine u (file ns m q e)=some (true,bank (bits (blocks ns m q e)) 0 [] []) := compiled
  obtain ⟨t,tape,ht,r,h⟩ := StackCompile.simulate machine u _ _ stack
  refine ⟨t,tape,ht.trans ?_,r,h⟩
  change 2*Q+2*3+9+u*(4*((3+1)*(Q+u+1)+1)+13) ≤ 1600*(D+1)^2
  calc
    _ ≤ 2*D+2*3+9+(8*D+8)*(4*(4*(D+(8*D+8)+1)+1)+13) := by gcongr
    _ ≤ _ := by ring_nf; omega

def summaryFile (f : SAT.CNF) :=
  let ns := nameList f
  let m := f.flatten.length
  let (_,e) := sizes f ns.length m
  file ns m (ns.length+f.length) e

theorem directory_tape (f : SAT.CNF) : ∃ t tape, t ≤ 1600*((directory f).length+1)^2 ∧
    Complexity.runInput (StackCompile.compile machine) t (summaryFile f)=some (true,tape) ∧ tape.output=directory f := by
  let ns := nameList f
  let m := f.flatten.length
  let q := ns.length+f.length
  let e := (sizes f ns.length m).2
  have eq : bits (blocks ns m q e)=directory f := KleinOctantSATFirstTrueProjectionBlocks.directory_eq f
  have h := single_tape ns m q e
  dsimp only at h
  rw [eq] at h
  exact h

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionWriter
