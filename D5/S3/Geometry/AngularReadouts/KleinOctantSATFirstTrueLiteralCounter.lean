/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueLiteralCounter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueLiteralCounter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read one signed field directly from the clause stream. Frame the destructive prefix probe and its update into one finite stack program with an explicit bound in bits, column, and distinct records. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRowUpdate

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueLiteralCounter
open Complexity StackProgram
open SAT (Literal Clause encodeLiteral)
open StackMachine (Registers set)
open KleinOctantSATFirstTruePrefixMachine (fields)
open KleinOctantSATFirstTrueLiteralProbe (unary)
open KleinOctantSATFirstTrueColumnCount (flip)
set_option autoImplicit false

def bank (src : Word) (v n p s : ℕ) (pre : Word) (j e left : ℕ) : Registers 10 :=
  ![src,[],unary v,[],unary n,unary p,unary s,pre,unary j,unary e,unary left]
def idle (src : Word) (seen : Clause) (j e left : ℕ) := bank src 0 0 0 0 (fields seen) j e left
private def probeSlot : Fin 7 → Fin 11 := ![1,2,3,4,5,6,7]
private def updateSlot (sign : Bool) : Fin 8 → Fin 11 := ![2,if sign then 5 else 4,if sign then 4 else 5,6,8,9,7,3]
private def query := StackFrame.lift probeSlot KleinOctantSATFirstTruePrefixMachine.program
private def update (sign : Bool) := StackFrame.lift (updateSlot sign) (KleinOctantSATFirstTrueRowUpdate.program sign)
private def signed (sign : Bool) := seq (seq (pop (k:=10) 0) (StackParse.readUnary 0 2)) (seq query (update sign))
def program := peekCase (k:=10) 0 (stop 10 false) (signed false) (signed true)

def nextSeen (l : Literal) (seen : Clause) := if l∈seen then seen else l::seen
def nextEdges (l : Literal) (seen : Clause) (j e : ℕ) :=
  e+j+(seen.length+(if flip l∈seen then 0 else 1))

private theorem prepare_run (l : Literal) (tail : Word) (seen : Clause) (j e left : ℕ) :
    Exec (seq (pop (k:=10) 0) (StackParse.readUnary 0 2)) (.inl false) (idle (encodeLiteral l++tail) seen j e left)
      (2+(2*l.var+4)) (true,bank tail l.var 0 0 0 (fields seen) j e left) := by
  let s := idle (encodeLiteral l++tail) seen j e left
  let mid := idle (SAT.writeNat l.var++tail) seen j e left
  have pop := exec_pop (k:=10) 0 s
  have eq : set s 0 (s 0).tail=mid := by funext i; fin_cases i <;> rfl
  rw [eq] at pop
  have parse := StackParse.exec_readUnary_encoded (k:=10) 0 2 (by decide) l.var tail mid rfl
  change Exec _ _ mid (0+2*l.var+4) (true,set (set mid 0 tail) 2 (unary l.var)) at parse
  have done' : set (set mid 0 tail) 2 (unary l.var)=bank tail l.var 0 0 0 (fields seen) j e left := by
    funext i; fin_cases i <;> rfl
  rw [Nat.zero_add,done'] at parse
  exact exec_seq _ _ pop parse

private theorem probe_inj : Function.Injective probeSlot := by decide
private theorem update_inj (sign : Bool) : Function.Injective (updateSlot sign) := by
  cases sign <;> decide

private theorem probe_result (out old : Registers 10) (v n p s : ℕ) (w : Word)
    (post : StackFrame.pull probeSlot out=KleinOctantSATFirstTruePrefixMachine.bank [] v n p s w)
    (frame : ∀ a, (∀ i, a≠probeSlot i) → out a=old a) :
    out=![old 0,[],unary v,[],unary n,unary p,unary s,w,old 8,old 9,old 10] := by
  funext ⟨i,hi⟩
  match i with
  | 0 => exact frame 0 (by decide)
  | 1 => exact congrFun post 0
  | 2 => exact congrFun post 1
  | 3 => exact congrFun post 2
  | 4 => exact congrFun post 3
  | 5 => exact congrFun post 4
  | 6 => exact congrFun post 5
  | 7 => exact congrFun post 6
  | 8 => exact frame 8 (by decide)
  | 9 => exact frame 9 (by decide)
  | 10 => exact frame 10 (by decide)
  | n+11 => omega

private theorem update_result (sign : Bool) (out old : Registers 10) (j edges : ℕ) (w : Word)
    (post : StackFrame.pull (updateSlot sign) out=KleinOctantSATFirstTrueRowUpdate.bank 0 0 0 0 j edges w)
    (frame : ∀ a, (∀ i, a≠updateSlot sign i) → out a=old a) :
    out=![old 0,old 1,[],[],[],[],[],w,unary j,unary edges,old 10] := by
    cases sign
    · funext i; fin_cases i
      · exact frame _ (by decide)
      · exact frame _ (by decide)
      · exact congrFun post 0
      · exact congrFun post 7
      · exact congrFun post 1
      · exact congrFun post 2
      · exact congrFun post 3
      · exact congrFun post 6
      · exact congrFun post 4
      · exact congrFun post 5
      · exact frame _ (by decide)
    · funext i; fin_cases i
      · exact frame _ (by decide)
      · exact frame _ (by decide)
      · exact congrFun post 0
      · exact congrFun post 7
      · exact congrFun post 2
      · exact congrFun post 1
      · exact congrFun post 3
      · exact congrFun post 6
      · exact congrFun post 4
      · exact congrFun post 5
      · exact frame _ (by decide)

private theorem query_run (v : ℕ) (seen : Clause) (tail : Word) (j e left : ℕ) :
    ∃ t ≤ 10*(fields seen).length+8, Exec query query.start (bank tail v 0 0 0 (fields seen) j e left) t
      (true,bank tail v (seen.count ⟨v,false⟩) (seen.count ⟨v,true⟩) seen.length (fields seen) j e left) := by
  let r := bank tail v 0 0 0 (fields seen) j e left
  obtain ⟨t,ht,h⟩ := KleinOctantSATFirstTruePrefixMachine.program_run seen v
  have view : StackFrame.pull probeSlot r=KleinOctantSATFirstTruePrefixMachine.bank [] v 0 0 0 (fields seen) := by
    funext i; fin_cases i <;> rfl
  obtain ⟨out,run,post,frame⟩ := StackFrame.exec_lift probeSlot probe_inj _ h r view
  rw [probe_result out r _ _ _ _ _ post frame] at run
  exact ⟨t,ht,run⟩

private theorem update_run (l : Literal) (seen : Clause) (tail : Word) (j e left : ℕ) :
    ∃ t ≤ 6*l.var+5*j+4*seen.length+26, Exec (update l.positive) (update l.positive).start
      (bank tail l.var (seen.count ⟨l.var,false⟩) (seen.count ⟨l.var,true⟩) seen.length (fields seen) j e left) t
      (true,idle tail (nextSeen l seen) (j+1) (nextEdges l seen j e) left) := by
  let v := l.var
  let same := seen.count l
  let opp := seen.count (flip l)
  let r := bank tail v (seen.count ⟨v,false⟩) (seen.count ⟨v,true⟩) seen.length (fields seen) j e left
  have view : StackFrame.pull (updateSlot l.positive) r=KleinOctantSATFirstTrueRowUpdate.bank v same opp seen.length j e (fields seen) := by
    rcases l with ⟨v,b⟩; cases b <;> funext i <;> fin_cases i <;> rfl
  obtain ⟨t,ht,h⟩ := KleinOctantSATFirstTrueRowUpdate.program_run v same opp seen.length j e l.positive (fields seen)
  obtain ⟨out,run,post,frame⟩ := StackFrame.exec_lift _ (update_inj _) _ h r view
  have delta : (if opp=0 then 1 else 0)=(if flip l∈seen then 0 else 1) := by
    simp [opp,List.count_eq_zero,ite_not]
  have field : KleinOctantSATFirstTrueRowUpdate.updated v l.positive same (fields seen)=fields (nextSeen l seen) := by
    unfold KleinOctantSATFirstTrueRowUpdate.updated nextSeen
    by_cases mem : l∈seen <;> simp [same,mem,List.count_eq_zero,v,fields,SAT.writeValues]
  rw [delta,field] at post
  rw [update_result l.positive out r _ _ _ post frame] at run
  have hs : same ≤ seen.length := List.count_le_length
  have ho : opp ≤ seen.length := List.count_le_length
  refine ⟨t,?_,run⟩
  change t≤6*v+5*j+4*seen.length+26
  omega

theorem literal_run (l : Literal) (seen : Clause) (j e left : ℕ) (tail : Word) :
    ∃ t ≤ 8*l.var+5*j+4*seen.length+10*(fields seen).length+41, Exec program program.start
      (idle (encodeLiteral l++tail) seen j e left) t
      (true,idle tail (nextSeen l seen) (j+1) (nextEdges l seen j e) left) := by
  have a := prepare_run l tail seen j e left
  obtain ⟨t,ht,b⟩ := query_run l.var seen tail j e left
  obtain ⟨u,hu,c⟩ := update_run l seen tail j e left
  have h := exec_seq _ _ a (exec_seq _ _ b c)
  refine ⟨2+(2*l.var+4)+(t+u)+1,?_,?_⟩
  · omega
  · rcases l with ⟨v,sign⟩
    cases sign
    · exact exec_peekCase_zero _ _ _ _ rfl h
    · exact exec_peekCase_one _ _ _ _ rfl h

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueLiteralCounter
