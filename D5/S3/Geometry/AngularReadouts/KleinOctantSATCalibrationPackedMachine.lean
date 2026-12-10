/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCalibrationPackedMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCalibrationPackedMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compile one machine that replaces a leading two-literal metadata clause by the variable-width balancing clause and guards the remaining CNF. Bound stack and tape execution times in the bit length of every canonical packed input. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationClauseWriter
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationEmitterWidth
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelectorMachine

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationPackedMachine
open Complexity StackProgram
open SAT (CNF encode encodeClause writeValues writeNat)
open KleinOctantSATMajoritySelector (guardClause)
open KleinOctantSATMajoritySelectorLists (clauseCode)
open KleinOctantSATMajoritySelectorFields (bank)
open KleinOctantSATMajoritySelectorMachine (rowLoop rowTicks row_loop row_balance)
open KleinOctantSATCalibrationPrefixReader (metadata)
open KleinOctantSATMajorityCalibration (formula)
open StackMachine (set)
set_option autoImplicit false

def packed (f : CNF) (k h : ℕ) := encode (metadata k h::f)
def writer := seq KleinOctantSATCalibrationPrefixReader.reader
  (seq KleinOctantSATCalibrationClauseWriter.writer (seq rowLoop (StackWords.transfer (k:=8) 1 0)))
def encoding := KleinOctantSATCalibrationPrefixReader.encoding.sum
  (KleinOctantSATCalibrationClauseWriter.encoding.sum ((Encoding.bool.sum clauseCode).sum (Encoding.fin 3)))
def machine := compile writer encoding
def ticks (f : CNF) (k h : ℕ) := (7*f.length+2*k+2*h+37)+
  (KleinOctantSATCalibrationClauseWriter.ticks k h+(rowTicks f+(2*(encode (formula f k h)).length+2)))

theorem run (f : CNF) (k h : ℕ) : Exec writer writer.start (bank (packed f k h) [] 0 0 0)
    (ticks f k h) (true,bank (encode (formula f k h)) [] 0 0 0) := by
  let w := writeValues encodeClause f
  let o := (writeNat (f.length+1)).reverse
  let prefixWord := writeNat (f.length+1)++encodeClause (KleinOctantSATCalibrationClauseWriter.row k h)
  let dst := encode (formula f k h)
  have rd := KleinOctantSATCalibrationPrefixReader.run w k h f.length
  have cl := KleinOctantSATCalibrationClauseWriter.run w o k h f.length
  have rr := row_loop f [] prefixWord.reverse
  rw [List.append_nil] at rr
  have output : dst=prefixWord++writeValues encodeClause (f.map guardClause) := by
    simp only [dst,prefixWord,formula,KleinOctantSATCalibrationClauseWriter.row,encode,SAT.writeList,
      List.length_cons,List.length_map,writeValues,List.append_assoc]
  have rr' : Exec rowLoop rowLoop.start (bank w (prefixWord.reverse) 0 0 f.length) (rowTicks f)
      (true,bank [] dst.reverse 0 0 0) := by
    rw [show dst.reverse=(writeValues encodeClause (f.map guardClause)).reverse++prefixWord.reverse by
      rw [output,List.reverse_append (as:=prefixWord)]]
    exact rr
  have flip := StackWords.exec_transfer (k:=8) 1 0 (by decide) (bank [] dst.reverse 0 0 0)
  have eq : set (set (bank [] dst.reverse 0 0 0) 1 []) 0
      ((bank [] dst.reverse 0 0 0 1).reverse++bank [] dst.reverse 0 0 0 0)=bank dst [] 0 0 0 := by
    change set (set _ 1 []) 0 (dst.reverse.reverse++[])=_
    rw [List.reverse_reverse,List.append_nil]; funext i; fin_cases i <;> rfl
  rw [eq,show (bank [] dst.reverse 0 0 0 1).length=dst.length from List.length_reverse] at flip
  rw [show (encodeClause (KleinOctantSATCalibrationClauseWriter.row k h)).reverse++o=prefixWord.reverse
    by simp [prefixWord,o]] at cl
  exact exec_seq _ _ rd (exec_seq _ _ cl (exec_seq _ _ rr' flip))

theorem packed_bits (f : CNF) (k h : ℕ) :
    (packed f k h).length=(encode f).length+k+h+8 := by
  simp only [packed,metadata,SATBounds.encode_cons_length,SATBounds.encodeClause_cons_length,SATBounds.encodeClause_nil_length]
  omega

theorem time_bound (f : CNF) (k h : ℕ) : ticks f k h≤100*((packed f k h).length+1)^2 := by
  let n := (packed f k h).length
  have size := packed_bits f k h
  change n=_ at size
  have cnt := KleinOctantSATClauseQuotaReduction.counts f
  rw [KleinOctantSATFirstTrueVertexNumbers.flatten_count] at cnt
  have hk : k≤n := by omega
  have hh : h≤n := by omega
  have kh : k+h≤n := by omega
  have sub := KleinOctantSATCalibrationSuffixWriter.time_bound k h
  have sub' : KleinOctantSATCalibrationSuffixWriter.ticks k h≤n*(5*n+16)+2 := by
    exact sub.trans (by gcongr)
  have bits := KleinOctantSATCalibrationEmitterWidth.calibration_bits f k h
  rw [KleinOctantSATMajorityWordReduction.selector_bits] at bits
  have extra : h*(2*k+10+h)≤n*(2*n+10+n) := by gcongr
  have rows := row_balance f
  unfold ticks KleinOctantSATCalibrationClauseWriter.ticks
  change _≤100*(n+1)^2
  ring_nf at bits extra sub' ⊢
  omega

theorem tape_run (f : CNF) (k h : ℕ) : ∃ t tape,t≤500000*(1+(packed f k h).length)^4 ∧
    runInput (StackCompile.compile machine) t (packed f k h)=some (true,tape) ∧
    tape.output=encode (formula f k h) := by
  let w := packed f k h
  let u := ticks f k h
  have ex : StackMachine.runInput machine u w=some (true,bank (encode (formula f k h)) [] 0 0 0) :=
    by
      have eq : (StackMachine.initial machine w).registers=bank w [] 0 0 0 := by funext i; fin_cases i <;> rfl
      unfold StackMachine.runInput
      rw [show StackMachine.initial machine w=⟨encoding.encode writer.start,bank w [] 0 0 0⟩ by
        exact congrArg (fun regs => StackMachine.Config.mk (M:=machine) (encoding.encode writer.start) regs) eq]
      exact compile_exec encoding (run f k h)
  obtain ⟨t,tape,ht,ok,out⟩ := StackCompile.simulate machine u w _ ex
  let n := w.length
  have hu : u≤100*(n+1)^2 := time_bound f k h
  change t≤2*n+16+9+u*(4*(9*(n+u+1)+1)+13) at ht
  refine ⟨t,tape,ht.trans ?_,ok,out⟩
  change _≤500000*(1+n)^4
  calc
    _≤2*n+16+9+(100*(n+1)^2)*(4*(9*(n+(100*(n+1)^2)+1)+1)+13) := by gcongr
    _≤_ := by ring_nf; omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationPackedMachine
