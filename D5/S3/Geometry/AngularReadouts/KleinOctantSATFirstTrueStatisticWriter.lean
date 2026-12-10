/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueStatisticWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueStatisticWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute and join the projection stages on a single physical input consisting of occurrence, clause, and row counts followed by the existing name directory. Reuse its own name-count header, and return the complete directory in forward order. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueCountFields

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueStatisticWriter
open Complexity StackProgram StackTableauArithmetic
open StackMachine (Registers set)
open KleinOctantSATFirstTrueConstantWriter (unary counts)
open KleinOctantSATFirstTrueProjectionLength (bits block_length)
open KleinOctantSATFirstTrueProjectionBlocks (blocks)
open KleinOctantSATFirstTrueRowCounter (countRow)
open KleinOctantSATFirstTrueVertexNumbers (nameList)
open KleinOctantSATFirstTrueProjectionDirectory (directory)
set_option autoImplicit false

/-- The header of the stored name list supplies the fourth statistic, the distinct-variable count. -/
def input (ns : List ℕ) (m c b : ℕ) := bits [m,c,b]++SAT.writeList SAT.writeNat ns
def statistics (f : SAT.CNF) := input (nameList f) f.flatten.length f.length (f.map (fun c => (countRow c).1)).sum
private def mem (w : Word) (d m c b p : ℕ) (saved : Word) : Registers 8 :=
  ![w,unary d,unary m,unary c,unary b,unary p,[],saved,[]]
private def readN (j : Fin 9) := StackParse.readUnary (k:=8) 0 j
private def header := seq (readN 2) (seq (readN 3) (seq (readN 4) (readN 1)))
private def sourceSlot (i : Fin 7) : Fin 9 := ⟨i.val,by omega⟩
private def gen := StackFrame.lift sourceSlot KleinOctantSATFirstTrueCountFields.program
private def pack := seq (StackWords.transfer (k:=8) 0 7) (seq gen (seq (StackWords.transfer 7 0) (prependNat 1 0 6)))
private def prep := seq header pack
private def targetSlot : Fin 4 → Fin 9 := ![0,6,7,8]
private def writer := StackFrame.lift targetSlot KleinOctantSATFirstTrueProjectionWriter.program
def program := seq prep writer
private def readEnc := StackParse.readUnaryEncoding
private def prepEnc := (readEnc.sum (readEnc.sum (readEnc.sum readEnc))).sum ((Encoding.fin 3).sum
  (KleinOctantSATFirstTrueCountFields.encoding.sum ((Encoding.fin 3).sum prependNatEncoding)))
private def writerEnc := KleinOctantSATFirstTrueChoiceWriter.encoding.sum (KleinOctantSATFirstTrueConstantWriter.encoding.sum (Encoding.fin 3))
def programEncoding := prepEnc.sum writerEnc
def machine := compile program programEncoding
def initial (w : Word) : Registers 8 := fun j => if j=0 then w else []

private theorem header_run (ns : List ℕ) (m c b : ℕ) : Exec header header.start (initial (input ns m c b))
    (2*(m+c+b+ns.length)+16) (true,mem (bits ns) ns.length m c b 0 []) := by
  let names := SAT.writeList SAT.writeNat ns
  let w3 := SAT.writeNat b++names
  let w2 := SAT.writeNat c++w3
  have one (j : Fin 9) (hj : j≠0) (n : ℕ) (r : Registers 8) (w : Word) (h : r 0=SAT.writeNat n++w)
      (z : r j=[]) := StackParse.exec_readUnary_encoded (k:=8) 0 j (Ne.symm hj) n w r h
  have h1 := one 2 (by decide) m (initial (input ns m c b)) w2 (by simp [input,bits,SAT.writeValues,w2,w3,names,initial,List.append_assoc]) rfl
  have h2 := one 3 (by decide) c (mem w2 0 m 0 0 0 []) w3 rfl rfl
  have h3 := one 4 (by decide) b (mem w3 0 m c 0 0 []) names rfl rfl
  have h4 := one 1 (by decide) ns.length (mem names 0 m c b 0 []) (bits ns) rfl rfl
  have eq1 : set (set (initial (input ns m c b)) 0 w2) 2 (unary m)=mem w2 0 m 0 0 0 [] := by funext i; fin_cases i <;> rfl
  have eq2 : set (set (mem w2 0 m 0 0 0 []) 0 w3) 3 (unary c)=mem w3 0 m c 0 0 [] := by funext i; fin_cases i <;> rfl
  have eq3 : set (set (mem w3 0 m c 0 0 []) 0 names) 4 (unary b)=mem names 0 m c b 0 [] := by funext i; fin_cases i <;> rfl
  have eq4 : set (set (mem names 0 m c b 0 []) 0 (bits ns)) 1 (unary ns.length)=mem (bits ns) ns.length m c b 0 [] := by funext i; fin_cases i <;> rfl
  rw [eq1] at h1
  rw [eq2] at h2
  rw [eq3] at h3
  rw [eq4] at h4
  rw [show 2*(m+c+b+ns.length)+16=0+2*m+4+(0+2*c+4+(0+2*b+4+(0+2*ns.length+4))) by omega]
  exact exec_seq _ _ h1 (exec_seq _ _ h2 (exec_seq _ _ h3 h4))

def prepTime (ns : List ℕ) (m c b : ℕ) := 2*(m+c+b+ns.length)+16+(2*(bits ns).length+2+
  (KleinOctantSATFirstTrueCountFields.cost ns.length m c b+(2*(bits ns).length+2+(5*ns.length+6))))

private theorem prep_run (ns : List ℕ) (m c b : ℕ) : let d := ns.length; let p := 9*d+3*m+2*c+b
    Exec prep prep.start (initial (input ns m c b)) (prepTime ns m c b)
      (true,mem (KleinOctantSATFirstTrueProjectionWriter.file ns m (d+c) (3*d+m+b)) d m c b p []) := by
  let d := ns.length
  let p := 9*d+3*m+2*c+b
  let tail := counts m (d+c) (3*d+m+c) p
  let names := bits ns
  have h := header_run ns m c b
  let r := mem names d m c b 0 []
  have save := StackWords.exec_transfer (k:=8) 0 7 (by decide) r
  change Exec _ _ r (2*names.length+2) (true,set (set r 0 []) 7 (names.reverse++[])) at save
  have eq1 : set (set r 0 []) 7 names.reverse = mem [] d m c b 0 names.reverse := by funext i; fin_cases i <;> rfl
  rw [List.append_nil,eq1] at save
  let mid := mem [] d m c b 0 names.reverse
  have cn := KleinOctantSATFirstTrueCountFields.program_run d m c b []
  dsimp only at cn
  rw [List.append_nil] at cn
  have view : StackFrame.pull sourceSlot mid=KleinOctantSATFirstTrueCountFields.bank d m c b 0 [] := by funext i; fin_cases i <;> rfl
  obtain ⟨endReg,run,post,frame⟩ := StackFrame.exec_lift sourceSlot (by decide +revert) _ cn mid view
  have eq2 : endReg=mem tail d m c b p names.reverse := by
    funext i; fin_cases i
    · exact congrFun post 0
    · exact congrFun post 1
    · exact congrFun post 2
    · exact congrFun post 3
    · exact congrFun post 4
    · exact congrFun post 5
    · exact congrFun post 6
    all_goals exact frame _ (by decide)
  rw [eq2] at run
  let rm := mem tail d m c b p names.reverse
  have back := StackWords.exec_transfer (k:=8) 7 0 (by decide) rm
  change Exec _ _ rm (2*names.reverse.length+2) (true,set (set rm 7 []) 0 (names.reverse.reverse++tail)) at back
  have eq3 : set (set rm 7 []) 0 (names++tail)=mem (names++tail) d m c b p [] := by funext i; fin_cases i <;> rfl
  rw [List.length_reverse,List.reverse_reverse,eq3] at back
  let rr := mem (names++tail) d m c b p []
  have push := exec_prependNat (k:=8) 1 0 6 (by decide) (by decide) (by decide) rr rfl
  change Exec _ _ rr (5*(unary d).length+6) (true,set rr 0 (SAT.writeNat (unary d).length++(names++tail))) at push
  rw [List.length_replicate] at push
  have form : SAT.writeNat d++(names++tail)=KleinOctantSATFirstTrueProjectionWriter.file ns m (d+c) (3*d+m+b) := by
    simp only [KleinOctantSATFirstTrueProjectionWriter.file,SAT.writeList,List.append_assoc]
    change _=SAT.writeNat d++(names++counts m (d+c) (2*d+m+(d+c)) (3*d+m+b+2*(2*d+m+(d+c))))
    rw [show 2*d+m+(d+c)=3*d+m+c by omega,show 3*d+m+b+2*(3*d+m+c)=p by dsimp [p]; omega]
  have eq4 (w : Word) : set rr 0 w=mem w d m c b p [] := by funext i; fin_cases i <;> rfl
  rw [eq4,form] at push
  exact exec_seq _ _ h (exec_seq _ _ save (exec_seq _ _ run (exec_seq _ _ back push)))

def ticks (ns : List ℕ) (m c b : ℕ) := prepTime ns m c b+
  KleinOctantSATFirstTrueProjectionWriter.ticks ns m (ns.length+c) (3*ns.length+m+b)

theorem render (ns : List ℕ) (m c b : ℕ) : let d := ns.length; let out := bits (blocks ns m (d+c) (3*d+m+b))
    ∃ r, Exec program program.start (initial (input ns m c b)) (ticks ns m c b) (true,r) ∧ r 0=out := by
  let d := ns.length
  let w := KleinOctantSATFirstTrueProjectionWriter.file ns m (d+c) (3*d+m+b)
  have h := prep_run ns m c b
  let mid := mem w d m c b (9*d+3*m+2*c+b) []
  have view : StackFrame.pull targetSlot mid=KleinOctantSATFirstTrueProjectionWriter.initial w := by
    funext i; fin_cases i <;> rfl
  have raw := KleinOctantSATFirstTrueProjectionWriter.render ns m (d+c) (3*d+m+b)
  obtain ⟨r,run,post,_⟩ := StackFrame.exec_lift targetSlot (by decide +revert) _ raw mid view
  exact ⟨r,exec_seq _ _ h run,congrFun post 0⟩

private theorem names_bounds (ns : List ℕ) : let F := (ns.map (fun x => 15+4*x)).sum
    4*((bits ns).length+ns.length) ≤ F ∧ F ≤ 15*((bits ns).length+ns.length) := by
  induction ns with
  | nil => decide
  | cons x ns ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,bits,SAT.writeValues,List.length_append,SATBounds.writeNat_length] at ih ⊢
    omega

/-- The whole summary is charged, including the unary representation of the row counter sum. -/
theorem bounds (ns : List ℕ) (m c b : ℕ) : let d := ns.length
    let D := (bits (blocks ns m (d+c) (3*d+m+b))).length; let Q := (input ns m c b).length
    ticks ns m c b ≤ 11*D+8 ∧ Q≤D ∧ D≤1800*(Q+1) := by
  let d := ns.length
  let names := (ns.map fun x => 15+4*x).sum
  let D := (bits (blocks ns m (d+c) (3*d+m+b))).length
  let Q := (input ns m c b).length
  have a := names_bounds ns
  change 4*((bits ns).length+d)≤names ∧ names≤15*((bits ns).length+d) at a
  have dl : D=names+5*m+6*(d+c)+5*(2*d+m+(d+c))+192*(3*d+m+b+2*(2*d+m+(d+c)))+120 := block_length ..
  have ql : Q=m+c+b+d+(bits ns).length+4 := by
    simp only [Q,input,SAT.writeList,bits,SAT.writeValues,List.length_append,SATBounds.writeNat_length,List.length_nil,d]
    omega
  have h := KleinOctantSATFirstTrueProjectionWriter.stack_bound ns m (d+c) (3*d+m+b)
  change _≤8*D+8 at h
  have pre : prepTime ns m c b≤3*D := by
    dsimp [prepTime,KleinOctantSATFirstTrueCountFields.cost]
    change 2*(m+c+b+d)+16+(2*(bits ns).length+2+(_+(2*(bits ns).length+2+(5*d+6)))) ≤ 3*D
    omega
  change prepTime ns m c b+KleinOctantSATFirstTrueProjectionWriter.ticks ns m (d+c) (3*d+m+b)≤11*D+8 ∧ Q≤D ∧ D≤1800*(Q+1)
  omega

theorem single_tape (ns : List ℕ) (m c b : ℕ) : let d := ns.length
    let out := bits (blocks ns m (d+c) (3*d+m+b))
    ∃ t tape, t≤5500*(out.length+1)^2 ∧ Complexity.runInput (StackCompile.compile machine) t (input ns m c b)=some (true,tape) ∧
      tape.output=out := by
  let D := (bits (blocks ns m (ns.length+c) (3*ns.length+m+b))).length
  let Q := (input ns m c b).length
  let u := ticks ns m c b
  obtain ⟨r,h,hr⟩ := render ns m c b
  have compiled := compile_exec programEncoding h
  have stack : StackMachine.runInput machine u (input ns m c b)=some (true,r) := compiled
  obtain ⟨t,tape,ht,run,ho⟩ := StackCompile.simulate machine u _ _ stack
  have hu : u≤11*D+8 := (bounds ns m c b).1
  have hq : Q≤D := (bounds ns m c b).2.1
  refine ⟨t,tape,ht.trans ?_,run,ho.trans hr⟩
  change 2*Q+2*8+9+u*(4*((8+1)*(Q+u+1)+1)+13)≤5500*(D+1)^2
  calc
    _ ≤ 2*D+2*8+9+(11*D+8)*(4*(9*(D+(11*D+8)+1)+1)+13) := by gcongr
    _ ≤ _ := by ring_nf; omega

theorem directory_tape (f : SAT.CNF) : ∃ t tape, t≤5500*((directory f).length+1)^2 ∧
    Complexity.runInput (StackCompile.compile machine) t (statistics f)=some (true,tape) ∧ tape.output=directory f := by
  let ns := nameList f
  let m := f.flatten.length
  let b := (f.map (fun c => (countRow c).1)).sum
  have eq : bits (blocks ns m (ns.length+f.length) (3*ns.length+m+b))=directory f := by
    have orig := KleinOctantSATFirstTrueProjectionBlocks.directory_eq f
    change bits (blocks ns m (ns.length+f.length) (ns.length+b+(2*ns.length+m)))=_ at orig
    rwa [show 3*ns.length+m+b=ns.length+b+(2*ns.length+m) by omega]
  have h := single_tape ns m f.length b
  dsimp only at h
  rw [eq] at h
  exact h

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueStatisticWriter
