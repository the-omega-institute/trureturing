/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantScheduleInit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantScheduleInit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Counts from the two source dimensions initialize the three traversal limits. The prefix is converted to cursor literal commands by the same unary counting operations, including both header terminators. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPermissionWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantScheduleInit
set_option autoImplicit false
open Complexity StackProgram KleinOctantLinearCounters KleinOctantCursorStack KleinOctantAddressStack
open KleinOctantQueryCellStack KleinOctantClauseLayout KleinOctantPrefixStack

abbrev idle (c n u v w a : ℕ) (out : Word) := state c n 0 u 0 v 0 w a out
def pos (c n u v w : ℕ) : Position := ⟨c,n,0,u,0,v,0,w⟩

private theorem mem (c n u v w a : ℕ) (out : Word) : memory (pos c n u v w) out a 0 0 =idle c n u v w a out := by
  funext j; fin_cases j <;> rfl
private theorem setCount (c n u v w a k : ℕ) (out : Word) :
    StackMachine.set (idle c n u v w a out) 8 (unary k)=idle c n u v w k out := by funext j; fin_cases j <;> rfl
private theorem setOutput (c n u v w a : ℕ) (out bs : Word) :
    StackMachine.set (idle c n u v w a out) 6 bs=idle c n u v w a bs := by funext j; fin_cases j <;> rfl

private abbrev cTerm := Term.source Field.rows
private abbrev nTerm := Term.source Field.vars
def rows := [cTerm,nTerm,nTerm]
def top := [cTerm,cTerm,nTerm,nTerm,nTerm,nTerm,nTerm,nTerm,Term.literal 6]
def widthTerms := top++[Term.literal 2]
private def rowTerms := rows++[Term.literal 1]

private def count (ts : List Term) := accumulate false ts
private theorem count_run (ts : List Term) (c n u v w : ℕ) (out : Word) :
    let s := pos c n u v w
    ∃ t, t≤7*total s ts+8*ts.length+1 ∧ Exec (count ts).prog (count ts).prog.start
      (idle c n u v w 0 out) t (true,idle c n u v w (total s ts) out) := by
  obtain ⟨t,lim,run⟩ := sum_exec (pos c n u v w) out false ts 0 0
  simp only [Bool.false_eq_true,ite_false,Nat.add_zero,mem] at run
  exact ⟨t,lim,run⟩

private def give (j : Fin 13) : Code := ⟨_,StackWords.transfer 8 j,Encoding.fin 3⟩
private def fixed (j : Fin 13) (bits : Word) : Code := ⟨_,StackControl.write j bits,StackControl.writeEncoding _⟩

def seed := (count rowTerms).thenDo <| (give 1).thenDo <| (fixed 3 (unary 107)).thenDo <|
  (count widthTerms).thenDo (give 5)

private theorem rowCount (c n u v w : ℕ) : total (pos c n u v w) rowTerms=c+n*2+1 := by
  simp [total,pos,rowTerms,rows,Term.value,Field.value]; omega
private theorem widthCount (c n u v w : ℕ) : total (pos c n u v w) widthTerms=width (c+n*2) (n*2+1) := by
  simp [total,pos,widthTerms,top,Term.value,Field.value,width]; omega

set_option maxRecDepth 4096 in
theorem seed_run (c n : ℕ) (out : Word) :
    let R := c+n*2+1
    let W := width (c+n*2) (n*2+1)
    ∃ t, t≤900*(c+n+2) ∧ Exec seed.prog seed.prog.start (idle c n 0 0 0 0 out) t (true,idle c n R 107 W 0 out) := by
  let R := c+n*2+1
  let W := width (c+n*2) (n*2+1)
  obtain ⟨t,lim,a⟩ := count_run rowTerms c n 0 0 0 out
  rw [rowCount] at a lim
  have b := StackWords.exec_transfer (k:=12) 8 1 (by decide) (idle c n 0 0 0 R out)
  change Exec _ _ _ (2*(unary R).length+2) (true,StackMachine.set (StackMachine.set _ 8 (unary 0)) 1 ((unary R).reverse++[])) at b
  rw [setCount,List.reverse_replicate,List.append_nil,List.length_replicate] at b
  have eb : StackMachine.set (idle c n 0 0 0 0 out) 1 (unary R)=idle c n R 0 0 0 out := by funext j; fin_cases j <;> rfl
  rw [eb] at b
  have d := StackControl.exec_write (k:=12) 3 (unary 107) (idle c n R 0 0 0 out)
  change Exec _ _ _ 215 (true,StackMachine.set _ 3 (unary 107++[])) at d
  have ed : StackMachine.set (idle c n R 0 0 0 out) 3 (unary 107)=idle c n R 107 0 0 out := by funext j; fin_cases j <;> rfl
  rw [List.append_nil,ed] at d
  obtain ⟨s,lim',e⟩ := count_run widthTerms c n R 107 0 out
  rw [widthCount] at e lim'
  have f := StackWords.exec_transfer (k:=12) 8 5 (by decide) (idle c n R 107 0 W out)
  change Exec _ _ _ (2*(unary W).length+2) (true,StackMachine.set (StackMachine.set _ 8 (unary 0)) 5 ((unary W).reverse++[])) at f
  have ef : StackMachine.set (idle c n R 107 0 0 out) 5 (unary W)=idle c n R 107 W 0 out := by funext j; fin_cases j <;> rfl
  rw [setCount,List.reverse_replicate,List.append_nil,List.length_replicate,ef] at f
  have he := exec_seq _ _ a (exec_seq _ _ b (exec_seq _ _ d (exec_seq _ _ e f)))
  refine ⟨_,?_,he⟩
  change t≤7*(c+n*2+1)+8*4+1 at lim
  change s≤7*width (c+n*2) (n*2+1)+8*10+1 at lim'
  dsimp only [R,W,width] at lim' ⊢
  omega

def literals (xs : Word) := script (xs.map OpCode.emit)
private theorem literals_append (xs ys : Word) : literals (xs++ys)=literals xs++literals ys := by simp [literals,script]

private def block (bs : Word) : Code := fixed 6 (literals bs).reverse
private theorem block_run (bs : Word) (c n u v w a : ℕ) (out : Word) :
    Exec (block bs).prog (block bs).prog.start (idle c n u v w a out) (2*(literals bs).length+1)
      (true,idle c n u v w a ((literals bs).reverse++out)) := by
  have e := StackControl.exec_write (k:=12) 6 (literals bs).reverse (idle c n u v w a out)
  rw [List.length_reverse] at e
  change Exec _ _ _ _ (true,StackMachine.set _ 6 ((literals bs).reverse++out)) at e
  rw [setOutput] at e
  exact e

private def repeatBlock (v : Bool) : Code :=
  ⟨_,whileCounter (k:=12) 8 (block [v]).prog,Encoding.bool.sum (block [v]).enc⟩
private theorem repeat_run (v : Bool) (c n u k w a : ℕ) (out : Word) :
    Exec (repeatBlock v).prog (repeatBlock v).prog.start (idle c n u k w a out) (8*a+2)
      (true,idle c n u k w 0 ((literals (List.replicate a v)).reverse++out)) := by
  induction a generalizing out with
  | zero =>
    exact exec_whileCounter_done (k:=12) 8 (block [v]).prog (idle c n u k w 0 out) rfl
  | succ a ih =>
    have b := block_run [v] c n u k w a out
    have e := exec_whileCounter_next (k:=12) 8 (block [v]).prog (r:=idle c n u k w (a+1) out) (b:=true) (tail:=unary a)
      (by change unary (a+1)=_; exact List.replicate_succ) (by rw [setCount]; exact b) (ih _)
    have eq : literals (List.replicate (a+1) v)=literals [v]++literals (List.replicate a v) := by
      rw [←literals_append,List.replicate_succ]; rfl
    rw [eq,List.reverse_append,List.append_assoc]
    change Exec _ _ _ (7+(8*a+2)+1) _ at e
    rw [show 8*(a+1)+2=7+(8*a+2)+1 by omega]
    exact e

private def copies (ts : List Term) (v : Bool) := (count ts).thenDo (repeatBlock v)
private theorem copies_run (ts : List Term) (bit : Bool) (c n u v w : ℕ) (out : Word) :
    let N := total (pos c n u v w) ts
    ∃ t, t≤15*N+8*ts.length+3 ∧ Exec (copies ts bit).prog (copies ts bit).prog.start
      (idle c n u v w 0 out) t (true,idle c n u v w 0 ((literals (List.replicate N bit)).reverse++out)) := by
  obtain ⟨t,lim,p⟩ := count_run ts c n u v w out
  exact ⟨_,by omega,exec_seq _ _ p (repeat_run bit c n u v w _ out)⟩

def prefixCode := (copies rows true).thenDo <| (block [false]).thenDo <| (copies widthTerms true).thenDo <|
  (block [false]).thenDo <| (copies top false).thenDo (block [true,true])

theorem prefix_run (c n u v w : ℕ) (out : Word) :
    ∃ t, t≤1500*(c+n+2) ∧ Exec prefixCode.prog prefixCode.prog.start (idle c n u v w 0 out) t
      (true,idle c n u v w 0 ((literals (filePrefix c n)).reverse++out)) := by
  let s := pos c n u v w
  have a : total s rows=c+2*n := by simp [s,pos,rows,total,Term.value,Field.value]; omega
  have b : total s widthTerms=2*c+6*n+8 := by simp [s,pos,widthTerms,top,total,Term.value,Field.value]; omega
  have d : total s top=2*c+6*n+6 := by simp [s,pos,top,total,Term.value,Field.value]; omega
  obtain ⟨t,lt',p⟩ := copies_run rows true c n u v w out
  rw [a] at lt' p
  let out1 := (literals (List.replicate (c+2*n) true)).reverse++out
  let out2 := (literals [false]).reverse++out1
  let out3 := (literals (List.replicate (2*c+6*n+8) true)).reverse++out2
  let out4 := (literals [false]).reverse++out3
  let out5 := (literals (List.replicate (2*c+6*n+6) false)).reverse++out4
  have q := block_run [false] c n u v w 0 out1
  obtain ⟨k,lk,next⟩ := copies_run widthTerms true c n u v w out2
  rw [b] at lk next
  have stop := block_run [false] c n u v w 0 out3
  obtain ⟨z,lz,last⟩ := copies_run top false c n u v w out4
  rw [d] at lz last
  have endBits := block_run [true,true] c n u v w 0 out5
  have e := exec_seq _ _ p (exec_seq _ _ q (exec_seq _ _ next (exec_seq _ _ stop (exec_seq _ _ last endBits))))
  refine ⟨t+(7+(k+(7+(z+13)))),?_,?_⟩
  · change t≤15*(c+2*n)+8*3+3 at lt'
    change k≤15*(2*c+6*n+8)+8*10+3 at lk
    change z≤15*(2*c+6*n+6)+8*9+3 at lz
    omega
  · have eq : (literals (filePrefix c n)).reverse++out=(literals [true,true]).reverse++out5 := by
      simp only [filePrefix,StackParse.writeNat_eq,literals_append,List.reverse_append,List.append_assoc,out5,out4,out3,out2,out1]
    rw [eq]
    exact e


end D5.S3.Geometry.AngularReadouts.KleinOctantScheduleInit
