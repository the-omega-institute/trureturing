/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantCursorRouting
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantCursorRouting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A dimension-dependent binary command stream sends the source bits to the geometric grid transducer. Each indexed read restores the entire source and head position. The stream has polynomial length. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantCursorTransducer
import D5.S3.Geometry.AngularReadouts.KleinOctantPermissionWires
import D5.S3.Geometry.AngularReadouts.KleinOctantIndexedPins

namespace D5.S3.Geometry.AngularReadouts.KleinOctantCursorRouting
set_option autoImplicit false
open Complexity KleinOctantBinaryFrame KleinOctantBinaryCNF KleinOctantPermissionPayload
open KleinOctantPrefixStack KleinOctantPermissionWires KleinOctantCursorStack

private theorem forward (front suffix left out : List Bool) :
    (List.replicate front.length (OpCode.move false)).foldl Cursor.step ⟨left,front++suffix,out⟩ =
      ⟨front.reverse++left,suffix,out⟩ := by
  induction front generalizing left with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.replicate_succ,List.foldl_cons]
    change (List.replicate xs.length _).foldl Cursor.step ⟨x::left,xs++suffix,out⟩=_
    rw [ih]
    simp

private theorem backward (front suffix left out : List Bool) :
    (List.replicate front.length (OpCode.move true)).foldl Cursor.step ⟨front++left,suffix,out⟩ =
      ⟨left,front.reverse++suffix,out⟩ := by
  induction front generalizing suffix with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.replicate_succ,List.foldl_cons]
    change (List.replicate xs.length _).foldl Cursor.step ⟨xs++left,x::suffix,out⟩=_
    rw [ih]
    simp

def seek (z : ℕ) (invert : Bool) :=
  List.replicate z (OpCode.move false) ++ (.read invert :: List.replicate z (.move true))

theorem seek_read {N : ℕ} (data : Fin N → Bool) (z : Fin N) (invert : Bool) (out : List Bool) :
    (seek z.val invert).foldl Cursor.step ⟨[],List.ofFn data,out⟩ =
      ⟨[],List.ofFn data,(data z != invert)::out⟩ := by
  let xs := List.ofFn data
  let pre := xs.take z.val
  let rest := xs.drop z.val
  have len : pre.length=z.val := by simp [pre,xs]
  have parts : pre++rest=xs := List.take_append_drop ..
  have read : rest.headD false=data z := by simp [rest,xs,z.isLt]
  rw [seek,List.foldl_append]
  have f := forward pre rest [] out
  rw [parts,len,List.append_nil] at f
  rw [f,List.foldl_cons]
  have b := backward pre.reverse rest [] ((data z != invert)::out)
  simp only [List.length_reverse,len,List.append_nil,List.reverse_reverse,parts] at b
  simpa only [Cursor.step,read] using b

def route {c n : ℕ} (w : Wire c n) : List OpCode :=
  if w.low=w.high then [.emit w.low] else
    match w.address with
    | none => [.emit w.low]
    | some a => seek (index a).val w.low

theorem route_read (a : Source) (w : Wire a.first a.second) (out : List Bool) :
    (route w).foldl Cursor.step ⟨[],List.ofFn a.data,out⟩ =
      ⟨[],List.ofFn a.data,w.eval (matrix a)::out⟩ := by
  obtain ⟨addr,lo,hi⟩ := w
  cases addr with
  | none => simp [route,Wire.eval,Cursor.step]
  | some q =>
    cases lo <;> cases hi <;>
      simp [route,Wire.eval,Cursor.step,seek_read,matrix]

private theorem table_read (a : Source) (ws : List (Wire a.first a.second)) (out : List Bool) :
    (ws.flatMap route).foldl Cursor.step ⟨[],List.ofFn a.data,out⟩ =
      ⟨[],List.ofFn a.data,(ws.map (fun w => w.eval (matrix a))).reverse++out⟩ := by
  induction ws generalizing out with
  | nil => rfl
  | cons w ws ih => simp [List.foldl_append,route_read,ih]

private theorem emit_read (xs : List Bool) (s : Cursor) :
    (xs.map OpCode.emit).foldl Cursor.step s={s with output:=xs.reverse++s.output} := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [ih,Cursor.step]

/-- Compute both possible output values by the physical index rules on constant inputs. -/
def indexedTable (c n : ℕ) := List.ofFn fun k =>
  let a : KleinOctantBinaryGrid.Addr (c+n*2) (KleinOctantClauseLayout.width (c+n*2) (n*2+1)) :=
    KleinOctantBinaryGrid.permIndex.symm k
  let r := a.1.1.1
  let h := a.1.2
  let value (b : Bool) := KleinOctantIndexedPins.bit c n (fun _ => b) r.val a.1.1.2.val h.val (decide (a.2.val=1))
  (⟨origin r h.val,value false,value true⟩ : Wire c n)

theorem indexedTable_eq (c n : ℕ) : indexedTable c n=table c n := by
  unfold indexedTable table
  apply congrArg List.ofFn
  funext k
  dsimp only
  unfold wire
  congr 1 <;> apply KleinOctantIndexedPins.bit_spec <;> intros <;> rfl

/-- Only the two dimensions are needed to specify all moves, reads and constant writes. -/
def schedule (c n : ℕ) := script ((filePrefix c n).map OpCode.emit ++ (indexedTable c n).flatMap route)

private theorem target_parts (a : Source) :
    filePrefix a.first a.second++payload (matrix a)=pack (target (matrix a)) := by
  simpa only [replacePrefix,SAT.readNat_writeNat,Id.run,pure] using emit_target (matrix a)

theorem eval_target (a : Source) :
    KleinOctantCursorTransducer.eval (pairWords (List.ofFn a.data) (schedule a.first a.second))=
      pack (target (matrix a)) := by
  simp only [KleinOctantCursorTransducer.eval,StackPair.decodePair_pairWords,schedule]
  rw [←List.append_nil (script _),execute_script]
  simp [List.foldl_append,emit_read,table_read,indexedTable_eq,table_eq,execute,target_parts]

def prepare (xs : List Bool) : List Bool :=
  match parse (fun c n => c*n*2) xs with
  | none => []
  | some a => if KleinOctantSourceGuard.guard xs then
      pairWords (List.ofFn a.data) (schedule a.first a.second) else []

theorem factor (xs : List Bool) :
    KleinOctantCursorTransducer.eval (prepare xs)=KleinOctantBinaryCNF.compile xs := by
  cases hp : parse (fun c n => c*n*2) xs with
  | none => simp only [prepare,KleinOctantBinaryCNF.compile,hp]; rfl
  | some a =>
    simp only [prepare,KleinOctantBinaryCNF.compile,hp]
    have ok := KleinOctantCompilerGuard.pack_guard a
    rw [←canonical hp] at ok
    by_cases h : KleinOctantSourceGuard.guard xs=true
    · simp only [h,ite_true,eval_target,compileMatrix,ite_eq_left (ok.1 h)]
    · simp only [ite_eq_right h,compileMatrix,ite_eq_right (fun e => h (ok.2 e))]
      rfl

private theorem script_length (ops : List OpCode) : (script ops).length=3*ops.length := by
  induction ops with
  | nil => rfl
  | cons op ops ih => cases op <;> simp_all [script,bits] <;> omega

private theorem routes_length {c n : ℕ} (ws : List (Wire c n)) :
    (ws.flatMap route).length ≤ ws.length*(2*(c*n*2)+1) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have one : (route w).length ≤ 2*(c*n*2)+1 := by
      unfold route
      split
      · simp
      · cases w.address with
        | none => simp
        | some addr =>
          have hz := (index addr).isLt
          simp [seek]
          omega
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    rw [Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih one

theorem schedule_length (a : Source) :
    (schedule a.first a.second).length≤3*((pack (target (matrix a))).length*(2*(a.first*a.second*2)+1)) := by
  have hp := congrArg List.length (target_parts a)
  have ht := congrArg List.length (table_eq (matrix a))
  simp only [List.length_map] at ht
  simp only [List.length_append,←ht] at hp
  rw [←hp,schedule,indexedTable_eq,script_length,List.length_append,List.length_map,Nat.add_mul]
  have h := routes_length (table a.first a.second)
  have small (x y : ℕ) : x≤x*(2*y+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have := small (filePrefix a.first a.second).length (a.first*a.second*2)
  omega

/-- Bound in the original source file length, including both unary headers. -/
theorem prepare_length (xs : List Bool) : (prepare xs).length≤54003*(xs.length+1)^3 := by
  cases hp : parse (fun c n => c*n*2) xs with
  | none => simp [prepare,hp]
  | some a =>
    by_cases yes : KleinOctantSourceGuard.guard xs=true
    · have canonicalLength := congrArg List.length (canonical hp)
      rw [length_pack] at canonicalLength
      have sourceBound : a.first*a.second*2≤xs.length := by omega
      have good := (KleinOctantCompilerGuard.pack_guard a).1
      rw [←canonical hp] at good
      have targetBound := output_bound xs
      simp only [KleinOctantBinaryCNF.compile,hp,compileMatrix,ite_eq_left (good yes)] at targetBound
      simp only [prepare,hp,yes,ite_true,pairWords,List.length_append,List.length_replicate,
        List.length_cons,List.length_ofFn]
      have sch := schedule_length a
      calc
        _ ≤ xs.length+(xs.length+3*(9000*(xs.length+1)^2*(2*xs.length+1))+1) := by
          gcongr
          exact sch.trans (by gcongr)
        _ ≤ _ := by ring_nf; omega
    · simp [prepare,hp,yes]

/-- Evaluation time in terms of the original file length, once the command word is supplied. -/
theorem run_prepared (xs : List Bool) : ∃ t tape, t≤10000*(54003*(xs.length+1)^3+1)^2 ∧
    Complexity.runInput (StackCompile.compile KleinOctantCursorTransducer.machine) t (prepare xs)=some (true,tape) ∧
    tape.output=KleinOctantBinaryCNF.compile xs := by
  obtain ⟨t,tape,lim,run,out⟩ := KleinOctantCursorTransducer.run_tape (prepare xs)
  exact ⟨t,tape,lim.trans (by gcongr; exact prepare_length xs),run,out.trans (factor xs)⟩

theorem reduction_of_prepare (build : PolyTime prepare) :
    PolyRed sourceLanguage KleinOctantBinaryGrid.language := by
  refine ⟨KleinOctantBinaryCNF.compile,?_,KleinOctantBinaryCNF.correct⟩
  simpa only [factor] using polyTime_comp KleinOctantCursorTransducer.polytime build


end D5.S3.Geometry.AngularReadouts.KleinOctantCursorRouting
