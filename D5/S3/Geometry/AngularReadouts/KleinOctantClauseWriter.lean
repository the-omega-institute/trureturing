/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantClauseWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantClauseWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The eight-stack clause program initializes two bits per variable, consumes all signed literals, and appends the reversed physical row to the output. The running time charges repeated literals to the source encoding. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantLiteralRows

namespace D5.S3.Geometry.AngularReadouts.KleinOctantClauseWriter
set_option autoImplicit false
open Complexity StackProgram KleinOctantLiteralRows KleinOctantLiteralMark
open StackMachine (Registers set)

abbrev unary (a : ℕ) := List.replicate a true

def state (xs row : Word) (m r n : ℕ) (out : Word) : Registers 7 := fun i =>
  match i.val with
  | 0 => xs | 1 => row | 4 => unary m | 5 => unary r | 6 => unary n | 7 => out | _ => []
theorem set0 (xs row : Word) (m r n : ℕ) (out : Word) (w : Word) :
    set (state xs row m r n out) 0 w=state w row m r n out := by
  funext k; fin_cases k <;> rfl

theorem set1 (xs row : Word) (m r n : ℕ) (out : Word) (w : Word) :
    set (state xs row m r n out) 1 w=state xs w m r n out := by
  funext k; fin_cases k <;> rfl

theorem set4 (xs row : Word) (m r n : ℕ) (out : Word) (v : ℕ) :
    set (state xs row m r n out) 4 (unary v)=state xs row v r n out := by
  funext k; fin_cases k <;> rfl

theorem set5 (xs row : Word) (m r n : ℕ) (out : Word) (v : ℕ) :
    set (state xs row m r n out) 5 (unary v)=state xs row m v n out := by
  funext k; fin_cases k <;> rfl

theorem set6 (xs row : Word) (m r n : ℕ) (out : Word) (v : ℕ) :
    set (state xs row m r n out) 6 (unary v)=state xs row m r v out := by
  funext k; fin_cases k <;> rfl

theorem set7 (xs row : Word) (m r n : ℕ) (out : Word) (w : Word) :
    set (state xs row m r n out) 7 w=state xs row m r n w := by
  funext k; fin_cases k <;> rfl

private def slots (i : Fin 4) : Fin 8 := ⟨i.val,by omega⟩
private def update := StackFrame.lift slots marker
private def iterate := whileCounter (k:=7) 4 update

private theorem update_run (xs : Word) (seen : SAT.Clause) (l : SAT.Literal) (m r n : ℕ) (out : Word)
    (valid : l.var<n) : Exec update update.start (state (SAT.encodeLiteral l++xs) (cells seen n 0) m r n out)
      (steps l.var l.positive) (true,state xs (cells (l::seen) n 0) m r n out) := by
  apply KleinOctantQueryCellStack.exec_frame slots (by decide +revert)
  · have a (w row : Word) : StackFrame.pull slots (state w row m r n out)=buffers w row [] 0 := by
      funext j; fin_cases j <;> rfl
    rw [a,a]
    exact exec_mark xs seen l n valid
  · intro z hz; fin_cases z <;> first | rfl | exact (hz 0 rfl).elim | exact (hz 1 rfl).elim

private theorem iterates (c seen : SAT.Clause) (xs : Word) (r n : ℕ) (out : Word)
    (valid : ∀ l∈c, l.var<n) :
    ∃ t, t≤20*(SAT.writeValues SAT.encodeLiteral c).length+2 ∧
      Exec iterate iterate.start (state (SAT.writeValues SAT.encodeLiteral c++xs) (cells seen n 0) c.length r n out) t
        (true,state xs (cells (c++seen) n 0) 0 r n out) := by
  induction c generalizing seen with
  | nil => exact ⟨2,by decide,exec_whileCounter_done 4 update _ rfl⟩
  | cons l c ih =>
    let tail := SAT.writeValues SAT.encodeLiteral c++xs
    have mark := update_run tail seen l c.length r n out (valid l (by simp))
    obtain ⟨t,lim,run⟩ := ih (l::seen) (fun a h => valid a (by simp [h]))
    have eq := cells_congr (c:=c++l::seen) (d:=(l::c)++seen) (by intro a; simp; tauto) n 0
    rw [eq] at run
    have e := exec_whileCounter_next (k:=7) 4 update
      (r:=state (SAT.encodeLiteral l++tail) (cells seen n 0) (c.length+1) r n out)
      (b:=true) (tail:=unary c.length) (by apply List.replicate_succ) (by rw [set4]; exact mark) run
    rw [SAT.writeValues,List.append_assoc]
    refine ⟨_,?_,e⟩
    simp only [List.length_append,SAT.encodeLiteral,List.length_cons,SATBounds.writeNat_length,steps]
    cases l.positive <;> simp <;> omega

private def zeros := seq (push (k:=7) 1 false) (push 1 false)
private def blanks := seq (StackWords.copy (k:=7) 6 4 2) (whileCounter 4 zeros)
private theorem fill (xs : Word) (row : Word) (m r n : ℕ) (out : Word) :
    Exec (whileCounter (k:=7) 4 zeros) (.inl false) (state xs row m r n out) (5*m+2)
      (true,state xs (List.replicate (2*m) false++row) 0 r n out) := by
  induction m generalizing row with
  | zero => exact exec_whileCounter_done 4 zeros _ rfl
  | succ m ih =>
    have ins (w : Word) := exec_push (k:=7) 1 false (state xs w m r n out)
    have add (w : Word) : Exec (push (k:=7) 1 false) false (state xs w m r n out) 2
        (true,state xs (false::w) m r n out) := by rw [←set1 xs w m r n out (false::w)]; exact ins w
    have two := exec_seq _ _ (add row) (add (false::row))
    have tick := exec_whileCounter_next (k:=7) 4 zeros (r:=state xs row (m+1) r n out)
      (b:=true) (tail:=unary m) (by apply List.replicate_succ) (by rw [set4]; exact two) (ih (false::false::row))
    rw [show 5*(m+1)+2=4+(5*m+2)+1 by omega,show 2*(m+1)=2*m+2 by omega,List.replicate_add,List.append_assoc]
    exact tick

private theorem blank_run (xs : Word) (r n : ℕ) (out : Word) :
    Exec blanks blanks.start (state xs [] 0 r n out) (10*n+8) (true,state xs (cells [] n 0) 0 r n out) := by
  have cp := StackWords.exec_copy (k:=7) 6 4 2 (by decide) (by decide) (by decide) (state xs [] 0 r n out) rfl
  change Exec _ _ _ (0+5*(unary n).length+6) (true,set _ 4 (unary n)) at cp
  rw [set4,List.length_replicate] at cp
  have e := exec_seq _ _ cp (fill xs [] n r n out)
  rw [List.append_nil] at e
  rw [empty_cells,show 10*n+8=(0+5*n+6)+(5*n+2) by omega]
  exact e

def clause := seq blanks (seq (StackParse.readUnary (k:=7) 0 4) (seq iterate (StackWords.transfer 1 7)))
def encoding := (StackWords.copyMapEncoding.sum (Encoding.bool.sum (Encoding.bool.sum Encoding.bool))).sum
  (StackParse.readUnaryEncoding.sum ((Encoding.bool.sum KleinOctantLiteralMark.encoding).sum (Encoding.fin 3)))

theorem exec_clause (c : SAT.Clause) (xs : Word) (r n : ℕ) (out : Word) (valid : ∀ l∈c, l.var<n) :
    ∃ t, t≤20*(SAT.encodeClause c).length+14*n+16 ∧
      Exec clause clause.start (state (SAT.encodeClause c++xs) [] 0 r n out) t
        (true,state xs [] 0 r n ((cells c n 0).reverse++out)) := by
  let ys := SAT.writeValues SAT.encodeLiteral c++xs
  let input := SAT.encodeClause c++xs
  let row := cells [] n 0
  have blank := blank_run input r n out
  have read := StackParse.exec_readUnary_encoded (k:=7) 0 4 (by decide) c.length ys
    (state input row 0 r n out) (by change (_++_)++xs=_; rw [List.append_assoc])
  rw [set0,set4] at read
  obtain ⟨t,lim,marked⟩ := iterates c [] xs r n out valid
  rw [List.append_nil] at marked
  have fetch := StackWords.exec_transfer (k:=7) 1 7 (by decide) (state xs (cells c n 0) 0 r n out)
  change Exec _ _ _ (2*(cells c n 0).length+2) (true,set (set _ 1 []) 7 ((cells c n 0).reverse++out)) at fetch
  rw [set1,set7,length_cells] at fetch
  have e := exec_seq _ _ blank (exec_seq _ _ read (exec_seq _ _ marked fetch))
  refine ⟨_,?_,e⟩
  change 10*n+8+(0+2*c.length+4+(t+(2*(2*n)+2)))≤_
  simp only [SAT.encodeClause,SAT.writeList,List.length_append,SATBounds.writeNat_length]
  omega


end D5.S3.Geometry.AngularReadouts.KleinOctantClauseWriter
