/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPermissionWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPermissionWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed thirteen-stack program selects and writes both digit commands at each physical position. Applied to the counted grid traversal it writes the entire permission script in polynomial time from initialized unary dimensions and counters. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantCellTests

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPermissionWriter
set_option autoImplicit false
open Complexity StackProgram KleinOctantAddressStack KleinOctantQueryCellStack KleinOctantLinearCounters
open KleinOctantCellTests KleinOctantPositionTests KleinOctantGridTraversal KleinOctantCursorStack
open KleinOctantScheduleCell KleinOctantClauseLayout KleinOctantIndexedPins KleinOctantScheduleLoops

private def labels : List KleinOctantRouteEmitter.Label :=
  let pieces : List KleinOctantRouteEmitter.Piece := [.literal false,.literal true,.move false,.move true,.read]
  [.count false,.count true,.save false false,.save false true,.save true false,.save true true,.done] ++
    pieces.map .first ++ pieces.map .second ++ pieces.map .third

private def cursorEncoding : Encoding KleinOctantRouteEmitter.Label where
  states := 21
  encode q := ⟨labels.idxOf q,by decide +revert⟩
  decode k := labels[k.val]?.getD .done
  decode_encode := by decide

private def arithmeticEncoding := StackWords.copyMapEncoding.sum (StackPower.multiplyEncoding.sum
  ((StackWords.copyMapEncoding.sum (Encoding.fin 3)).sum (StackWords.copyMapEncoding.sum (StackWords.copyMapEncoding.sum
    ((Encoding.bool.sum (Encoding.bool.sum Encoding.bool)).sum (Encoding.fin 3))))))

def queryCode (inv : Bool) : Code := ⟨_,query inv,(StackControl.writeEncoding _).sum
  (arithmeticEncoding.sum (cursorEncoding.sum Encoding.bool))⟩

private def literal (b : Bool) : Code := ⟨_,StackControl.write (k:=12) 6 (bits (.emit b)).reverse,StackControl.writeEncoding _⟩
private def one (v : Bool) := (constantBit v).code.branch (literal true) (literal false)
private def copied := (coordinate 70).code.branch (queryCode true) (queryCode false)
def body := dynamic.code.branch copied ((one false).thenDo (one true))

private abbrev atPos (s : Position) (out : Word) := state s.c s.n s.r s.u s.x s.v s.h s.w 0 out
private def Writes (prog : Code) (s : Position) (out bs : Word) (bound : ℕ) :=
  ∃ t, t≤bound ∧ Exec prog.prog prog.prog.start (atPos s out) t (true,atPos s (bs.reverse++out))

private theorem selectWrite (p : Test) (a b : Code) (s : Position) (out bs : Word) (K : ℕ)
    (selected : Writes (if p.eval s then a else b) s out bs K) :
    Writes (p.code.branch a b) s out bs (p.bound s+K) := by
  obtain ⟨t,lim,test⟩ := eval_exec s out p
  rw [memory_zero] at test
  obtain ⟨u,lim',run⟩ := selected
  exact ⟨_,Nat.add_le_add lim lim',branch_exec _ _ _ test run⟩

private theorem litWrite (s : Position) (out : Word) (b : Bool) : Writes (literal b) s out (bits (.emit b)) 7 := by
  have h := StackControl.exec_write (k:=12) 6 (bits (.emit b)).reverse (atPos s out)
  refine ⟨7,by decide,?_⟩
  change Exec _ _ _ 7 (true,StackMachine.set _ 6 ((bits (.emit b)).reverse++out)) at h
  have eq : StackMachine.set (atPos s out) 6 ((bits (.emit b)).reverse++out)=atPos s ((bits (.emit b)).reverse++out) := by
    funext j; fin_cases j <;> rfl
  rw [eq] at h
  exact h

private theorem oneWrite (s : Position) (out : Word) (v : Bool) :
    Writes (one v) s out (bits (.emit ((constantBit v).eval s))) ((constantBit v).bound s+7) := by
  apply selectWrite
  cases h : (constantBit v).eval s <;> exact litWrite s out _

private def bodyCost (s : Position) := dynamic.bound s + max
  ((coordinate 70).bound s+100*(s.c+s.n+2)^2) ((constantBit false).bound s+7+((constantBit true).bound s+7))

theorem exec_position (s : Position) (out : Word) :
    ∃ t, t≤bodyCost s ∧ Exec body.prog body.prog.start (atPos s out) t
      (true,atPos s ((pairCode s.c s.n s.r s.x s.h).reverse++out)) := by
  apply selectWrite
  by_cases yes : active s.c s.n s.r s.x s.h true
  · rw [dynamic_ok,decide_eq_true yes]
    have emits : Writes copied s out (pairCode s.c s.n s.r s.x s.h) ((coordinate 70).bound s+100*(s.c+s.n+2)^2) := by
      apply selectWrite
      rw [coordinate_ok]
      have run := exec_active (u:=s.u) (v:=s.v) (w:=s.w) yes out
      have lim := active_bound yes
      cases e : decide (s.x=70) <;> rw [e] at run <;> exact ⟨_,lim,run⟩
    obtain ⟨t,lim,h⟩ := emits
    exact ⟨t,lim.trans (le_max_left ..),h⟩
  · rw [dynamic_ok,decide_eq_false yes]
    let a := bits (.emit ((constantBit false).eval s))
    let b := bits (.emit ((constantBit true).eval s))
    obtain ⟨t,lim,p⟩ := oneWrite s out false
    obtain ⟨u,lim',q⟩ := oneWrite s (a.reverse++out) true
    have run := exec_seq _ _ p q
    have code : pairCode s.c s.n s.r s.x s.h=a++b := by
      have no : ¬active s.c s.n s.r s.x s.h false := by simp [active]
      simp [pairCode,cell,yes,no,script,a,b,constant_ok]
    rw [code]
    unfold Writes
    rw [List.reverse_append,List.append_assoc]
    exact ⟨_,(Nat.add_le_add lim lim').trans (le_max_right ..),run⟩

def work (c n : ℕ) :=
  let B := 110*(c+n+2)
  scale dynamic*B+max (scale (coordinate 70)*B+100*(c+n+2)^2)
    (scale (constantBit false)*B+7+(scale (constantBit true)*B+7))

theorem exec_payload (c n : ℕ) (out : Word) :
    let R := c+n*2+1
    let W := width (c+n*2) (n*2+1)
    let program := gridProgram (extra:=6) body.prog
    ∃ t, t≤3000*(c+n+2)^2*(work c n+10) ∧ Exec program program.start
      (state c n 0 R 0 107 0 W 0 out) t
      (true,state c n 0 R 0 107 0 W 0 ((script (positions c n)).reverse++out)) := by
  have each (r u x v h w : ℕ) (acc : Word) (hr : r+u+1=c+n*2+1) (hx : x+v+1=107) (hh : h+w+1=width (c+n*2) (n*2+1)) :
      let s : Position := ⟨c,n,r,u,x,v,h,w⟩
      ∃ t, t≤work c n ∧ Exec body.prog body.prog.start (atPos s acc) t
        (true,atPos s ((pairCode c n r x h).reverse++acc)) := by
    let s : Position := ⟨c,n,r,u,x,v,h,w⟩
    obtain ⟨t,lim,run⟩ := exec_position s acc
    refine ⟨t,lim.trans ?_,run⟩
    have inputs (f : Field) : f.value s≤110*(c+n+2) := by
      unfold width at hh
      cases f <;> dsimp [Field.value,s] <;> omega
    have bound (p : Test) := bound_le s (110*(c+n+2)) (by omega) inputs p
    unfold bodyCost work
    exact Nat.add_le_add (bound _) (max_le_max (Nat.add_le_add_right (bound _) _)
      (Nat.add_le_add (Nat.add_le_add_right (bound _) _) (Nat.add_le_add_right (bound _) _)))
  obtain ⟨t,lim,run⟩ := exec_grid (e:=6) body.prog (fun o => base c n 0 o) c n (work c n) each out
  exact ⟨t,lim.trans (charge_bound ..),run⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantPermissionWriter
