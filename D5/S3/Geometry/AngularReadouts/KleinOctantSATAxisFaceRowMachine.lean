/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisFaceRowMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisFaceRowMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three physical address lookups and a six-bit finite controller verify one face on raw data, charging linear stack time and returning the unread suffix. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisWordLookup

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFaceRowMachine
open Complexity StackProgram KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords KleinOctantSATAxisWordLookup
open StackMachine (Registers set)
set_option autoImplicit false

/-- A leading one followed by six bits indexes a leaf of this fixed binary tree. -/
def gate : Program 6 (Fin 128) where
  start := 1
  code q := if q=0 then .halt false else if h : q.val<64 then
    .pop 3 0 ⟨2*q.val,by omega⟩ ⟨2*q.val+1,by omega⟩
    else .halt (decide (q.val/16%4 ≠ q.val/4%4 ∧ q.val/4%4 ≠ q.val%4 ∧ q.val%4 ≠ q.val/16%4))

private theorem pop_out (x c s o : Word) (r : Registers 6) (bits : Word) :
    set (bank x c s o r) 3 bits=bank x c s bits r := by funext i; fin_cases i <;> rfl

private theorem out_at (x c s o : Word) (r : Registers 6) : bank x c s o r 3=o := rfl

private theorem gate_run (x y z : Axis) (xs cs tail : Word) (r : Registers 6) :
    Exec gate gate.start (bank xs cs [] (axisBits z++axisBits y++axisBits x++tail) r) 7
      (decide (x≠y ∧ y≠z ∧ z≠x),bank xs cs [] tail r) := by
  fin_cases x <;> fin_cases y <;> fin_cases z
  all_goals
    iterate 6 (apply Exec.next; · norm_num [StackProgram.step,gate,axisBits,StackMachine.branch,out_at,pop_out]; exact ⟨rfl,rfl⟩)
    exact .halt rfl

def row := seq program (seq program (seq program gate))

def readRow (xs cs : Word) : Option Word := do
  let (x,s) ← lookup xs cs
  let (y,t) ← lookup s cs
  let (z,u) ← lookup t cs
  if x≠y ∧ y≠z ∧ z≠x then some u else none

def remaining (s : Option Word) := (s.map List.length).getD 0

def agreesRow (s : Option Word) (cs out : Word) (r : Registers 6) (res : Bool × Registers 6) :=
  match s with
  | none => res.1=false
  | some tail => res=(true,bank tail cs [] out r)

theorem row_run (xs cs out : Word) (r : Registers 6) : ∃ t res,
    t+9*remaining (readRow xs cs) ≤ 9*xs.length+13 ∧
    Exec row row.start (bank xs cs [] out r) t res ∧ agreesRow (readRow xs cs) cs out r res := by
  obtain ⟨j,⟨b,R⟩,jt,jr,jo⟩ := lookup_run xs cs out r
  cases hx : lookup xs cs with
  | none =>
    rw [hx] at jt jo
    change b=false at jo
    subst b
    exact ⟨_,_,by simp [readRow,hx,remaining,leftOver] at *; omega,exec_seq_failure _ _ jr,by simp [agreesRow,readRow,hx]⟩
  | some p =>
    obtain ⟨x,s⟩ := p
    rw [hx] at jo jt
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj jo
    obtain ⟨k,⟨b,R⟩,kt,kr,ko⟩ := lookup_run s cs (axisBits x++out) r
    cases hy : lookup s cs with
    | none =>
      rw [hy] at kt ko
      change b=false at ko
      subst b
      refine ⟨_,_,?_,exec_seq _ _ jr (exec_seq_failure _ _ kr),?_⟩
      · simp [readRow,hx,hy,remaining,leftOver] at *; omega
      · simp [agreesRow,readRow,hx,hy]
    | some p =>
      obtain ⟨y,t⟩ := p
      rw [hy] at kt ko
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ko
      obtain ⟨l,⟨b,R⟩,lt,lr,lo⟩ := lookup_run t cs (axisBits y++(axisBits x++out)) r
      cases hz : lookup t cs with
      | none =>
        rw [hz] at lt lo
        change b=false at lo
        subst b
        refine ⟨_,_,?_,exec_seq _ _ jr (exec_seq _ _ kr (exec_seq_failure _ _ lr)),?_⟩
        · simp [readRow,hx,hy,hz,remaining,leftOver] at *; omega
        · simp [agreesRow,readRow,hx,hy,hz]
      | some p =>
        obtain ⟨z,u⟩ := p
        rw [hz] at lt lo
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj lo
        have test := gate_run x y z u cs out r
        simp only [List.append_assoc] at test
        refine ⟨_,_,?_,exec_seq _ _ jr (exec_seq _ _ kr (exec_seq _ _ lr test)),?_⟩
        · by_cases ok : x≠y ∧ y≠z ∧ z≠x <;> simp [readRow,hx,hy,hz,ok,remaining,leftOver] at * <;> omega
        · by_cases ok : x≠y ∧ y≠z ∧ z≠x <;> simp [agreesRow,readRow,hx,hy,hz,ok]

theorem lookup_some {v : ℕ} (a : Fin v → Axis) (xs ys : Word) (x : Axis) :
    lookup xs (emit axisBits a)=some (x,ys) ↔ ∃ i : Fin v, xs=SAT.writeNat i.val++ys ∧ a i=x := by
  constructor
  · intro ok
    have read := lookup_eq xs (emit axisBits a)
    cases h : SAT.readNat xs with
    | none => simp [h,ok] at read
    | some p =>
      obtain ⟨i,t⟩ := p
      by_cases lt : i<v
      · have hi := lookup_encoded a ⟨i,lt⟩ t
        rw [SAT.readNat_eq_some h,hi] at ok
        obtain ⟨rfl,rfl⟩ := Option.some.inj ok
        exact ⟨⟨i,lt⟩,SAT.readNat_eq_some h,rfl⟩
      · have short : (emit axisBits a).length ≤ 2*i := by rw [certificate_length]; omega
        simp [h,List.drop_eq_nil_of_le short,readAxis,ok] at read
  · rintro ⟨i,rfl,rfl⟩
    exact lookup_encoded a i ys

theorem row_some {v : ℕ} (a : Fin v → Axis) (xs ys : Word) :
    readRow xs (emit axisBits a)=some ys ↔ ∃ f : Face (Fin v),
      xs=emit (fun i => SAT.writeNat i.val) f++ys ∧ Legal f a := by
  have code (f : Face (Fin v)) : emit (fun i => SAT.writeNat i.val) f =
      SAT.writeNat (f 0)++(SAT.writeNat (f 1)++SAT.writeNat (f 2)) := by
    simp [emit,List.ofFn_succ]
  constructor
  · intro h
    unfold readRow at h
    generalize eq : emit axisBits a=cs at h
    cases p : lookup xs cs with
    | none => simp [p] at h
    | some pair =>
      obtain ⟨x,s⟩ := pair
      cases q : lookup s cs with
      | none => simp [p,q] at h
      | some pair =>
        obtain ⟨y,t⟩ := pair
        cases u : lookup t cs with
        | none => simp [p,q,u] at h
        | some pair =>
          obtain ⟨z,tail⟩ := pair
          by_cases ok : x≠y ∧ y≠z ∧ z≠x
          · simp [p,q,u,ok] at h
            subst ys; subst cs
            obtain ⟨i,rfl,rfl⟩ := (lookup_some ..).mp p
            obtain ⟨j,rfl,rfl⟩ := (lookup_some ..).mp q
            obtain ⟨k,rfl,rfl⟩ := (lookup_some ..).mp u
            refine ⟨![i,j,k],by simp [code,List.append_assoc],?_⟩
            exact (distinct_iff (a ∘ ![i,j,k])).mp ok
          · simp [p,q,u,ok] at h
  · rintro ⟨f,rfl,h⟩
    have ok := (distinct_iff (a ∘ f)).mpr h
    simp only [Function.comp_apply] at ok
    simp [readRow,code,List.append_assoc,lookup_encoded,ok]

def encoding := KleinOctantSATAxisWordLookup.encoding.sum (KleinOctantSATAxisWordLookup.encoding.sum
  (KleinOctantSATAxisWordLookup.encoding.sum (Encoding.fin 127)))

theorem compiled_row (xs cs out : Word) (r : Registers 6) : ∃ res,
    StackMachine.run (compile row encoding) (9*xs.length+13) ⟨(compile row encoding).start,bank xs cs [] out r⟩=some res ∧
      agreesRow (readRow xs cs) cs out r res := by
  obtain ⟨t,res,lim,run,ok⟩ := row_run xs cs out r
  refine ⟨res,?_,ok⟩
  apply StackMachine.run_mono _ (by omega : t≤9*xs.length+13)
  exact compile_exec encoding run

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFaceRowMachine
