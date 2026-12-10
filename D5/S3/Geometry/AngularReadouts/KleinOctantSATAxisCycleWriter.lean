/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisCycleWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisCycleWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The graph reducer writes its three faces per vertex with actual finite-stack instructions, using ascending unary counters and a reverse output buffer. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisGraphWriter
import D5.S0.Computability.BinaryMachine.StackParse

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisCycleWriter
open Complexity StackProgram KleinOctantSATAxisGraphWriter
open StackMachine (Registers set)
set_option autoImplicit false
abbrev Nums := Fin 3 → ℕ
def unary (n : ℕ) := List.replicate n true
def reg : Fin 3 → Fin 9 := ![3,4,5]
def bank (c : Nums) (left : ℕ) (out : Word) (r : Registers 8) : Registers 8 :=
  ![r 0,out,[],unary (c 0),unary (c 1),unary (c 2),unary left,r 7,r 8]

/-- Append a unary field to the reversed output in register 1; register 2 is scratch. -/
def field (j : Fin 9) := seq (StackWords.transfer (k:=8) j 2)
  (seq (StackWords.scatter 2 j 1 false true) (push 1 false))

def fieldEncoding := (Encoding.fin 3).sum ((Encoding.fin 5).sum Encoding.bool)

theorem field_run (j : Fin 9) (r : Registers 8) (n : ℕ) (hj : j≠2) (ho : j≠1)
    (src : r j=unary n) (clean : r 2=[]) :
    Exec (field j) (field j).start r (5*n+6) (true,set r 1 ((SAT.writeNat n).reverse++r 1)) := by
  let a := set (set r j []) 2 (unary n)
  have transfer := StackWords.exec_transfer j 2 hj r
  have h₁ : Exec (StackWords.transfer j 2) 0 r (2*n+2) (true,a) := by
    simpa only [a,src,clean,unary,List.length_replicate,List.reverse_replicate,List.append_nil] using transfer
  have h₂ := StackWords.exec_scatter 2 j 1 hj.symm (by decide) ho false true a
  have a2 : a 2=unary n := by simp [a]
  have aj : a j=[] := by simp [a,hj]
  have a1 : a 1=r 1 := by simp [a,ho.symm]
  have rest : set (set (set a 2 []) j (unary n)) 1 (unary n++r 1)=set r 1 (unary n++r 1) := by
    funext q
    by_cases u : q=1
    · simp [u]
    by_cases v : q=j
    · subst q; simp [ho,src]
    by_cases t : q=2
    · subst q; simp [hj.symm,clean]
    · simp [a,StackMachine.set,u,v,t]
  have rev : (unary n).reverse=unary n := List.reverse_replicate ..
  rw [a2,aj,a1,rev,List.append_nil,StackWords.map_identity,rest] at h₂
  have last := exec_push (k:=8) 1 false (set r 1 (unary n++r 1))
  have all := exec_seq _ _ h₁ (exec_seq _ _ h₂ last)
  have final : set (set r 1 (unary n++r 1)) 1 (false::(unary n++r 1))=set r 1 ((SAT.writeNat n).reverse++r 1) := by
    funext q; by_cases eq : q=1 <;> simp [StackMachine.set,eq,StackParse.writeNat_eq,unary]
  simp only [StackMachine.set_same] at all
  rw [final] at all
  change Exec (field j) (.inl 0) _ _ _
  simpa only [field,unary,List.length_replicate,
    show 2*n+2+(3*n+2+2)=5*n+6 by omega] using all

inductive Op where
  | write (j : Fin 3)
  | bump (j : Fin 3)

private def act : Op → Nums × Word → Nums × Word
  | .write j,(c,out) => (c,(SAT.writeNat (c j)).reverse++out)
  | .bump j,(c,out) => (Function.update c j (c j+1),out)
private def cost : Op → Nums → ℕ
  | .write j,c => 5*c j+6
  | .bump _,_ => 2
private def labels : Op → Type
  | .write _ => Fin 4 ⊕ (Fin 6 ⊕ Bool)
  | .bump _ => Bool
private def inst (a : Op) : Program 8 (labels a) := match a with
  | .write j => field (reg j)
  | .bump j => push (reg j) true

private theorem act_run (a : Op) (c : Nums) (left : ℕ) (out : Word) (r : Registers 8) :
    Exec (inst a) (inst a).start (bank c left out r) (cost a c)
      (true,bank (act a (c,out)).1 left (act a (c,out)).2 r) := by
  cases a with
  | write j =>
    have e := field_run (reg j) (bank c left out r) (c j) (by fin_cases j <;> decide)
      (by fin_cases j <;> decide) (by fin_cases j <;> rfl) rfl
    have h : set (bank c left out r) 1 ((SAT.writeNat (c j)).reverse++out) =
        bank c left ((SAT.writeNat (c j)).reverse++out) r := by
      funext q; fin_cases q <;> rfl
    change Exec _ _ _ _ (true,set (bank c left out r) 1 ((SAT.writeNat (c j)).reverse++out)) at e
    rw [h] at e
    exact e
  | bump j =>
    have e := exec_push (reg j) true (bank c left out r)
    have h : set (bank c left out r) (reg j) (true::bank c left out r (reg j)) =
        bank (Function.update c j (c j+1)) left out r := by
      funext q; fin_cases j <;> fin_cases q <;> rfl
    rw [h] at e
    exact e

private def Labels : List Op → Type
  | [] => Unit
  | a::xs => labels a ⊕ Labels xs
private def chain : (ops : List Op) → Program 8 (Labels ops)
  | [] => ⟨(),fun _ => .halt true⟩
  | a::xs => seq (inst a) (chain xs)
private def chainEncoding : (ops : List Op) → Encoding (Labels ops)
  | [] => Encoding.unit
  | .write _::xs => fieldEncoding.sum (chainEncoding xs)
  | .bump _::xs => Encoding.bool.sum (chainEncoding xs)

private def execCost : List Op → Nums × Word → ℕ
  | [],_ => 1
  | cmd::rest,s => cost cmd s.1+execCost rest (act cmd s)
private theorem chain_run (ops : List Op) (s : Nums × Word) (n : ℕ) (r : Registers 8) :
    Exec (chain ops) (chain ops).start (bank s.1 n s.2 r) (execCost ops s)
      (true,bank (ops.foldl (fun v cmd => act cmd v) s).1 n (ops.foldl (fun v cmd => act cmd v) s).2 r) := by
  induction ops generalizing s with
  | nil => exact .halt rfl
  | cons cmd rest ih => exact exec_seq _ _ (act_run cmd s.1 n s.2 r) (ih (act cmd s))

private def cycleOps : List Op :=
  [.write 0,.write 1,.write 2,.bump 2,.write 1,.bump 1,.write 1,.write 2,.bump 2,
   .write 1,.write 0,.write 2,.bump 2,.bump 0,.bump 1]

def counters (v m i : ℕ) : Nums := ![i,v+2*i,3*v+m+3*i]

private theorem iteration (v m i left : ℕ) (out : Word) (r : Registers 8) :
    Exec (chain cycleOps) (chain cycleOps).start (bank (counters v m i) left out r)
      (95*i+65*v+15*m+92) (true,bank (counters v m (i+1)) left ((cycle v m i).reverse++out) r) := by
  have h := chain_run cycleOps (counters v m i,out) left r
  have time : execCost cycleOps (counters v m i,out)=95*i+65*v+15*m+92 := by
    simp [execCost,cycleOps,cost,act,counters,Function.update]; omega
  let finalState := cycleOps.foldl (fun s cmd => act cmd s) (counters v m i,out)
  have nums : finalState.1=counters v m (i+1) := by
    funext j; fin_cases j <;> simp [finalState,cycleOps,act,counters,Function.update] <;> omega
  have bits : finalState.2=(cycle v m i).reverse++out := by
    simp [finalState,cycleOps,act,cycle,triple,counters,Function.update,List.reverse_append,List.append_assoc]
  change Exec _ _ _ _ (true,bank finalState.1 left finalState.2 r) at h
  rwa [time,nums,bits] at h

/-- The counter in register 6 supplies one iteration for each remaining vertex. -/
def writer := whileCounter (k:=8) 6 (chain cycleOps)
def encoding := Encoding.bool.sum (chainEncoding cycleOps)

private def segment (v m i n : ℕ) := (List.ofFn (fun j : Fin n => cycle v m (i+j.val))).flatten

private theorem segment_succ (v m i n : ℕ) :
    segment v m i (n+1)=cycle v m i++segment v m (i+1) n := by
  simp only [segment,List.ofFn_succ,List.flatten_cons,Fin.val_zero,Nat.add_zero,Fin.val_succ]
  have idx (j : Fin n) : i+(j.val+1)=i+1+j.val := by omega
  simp only [idx]

theorem cycle_length (v m i : ℕ) : (cycle v m i).length=19*i+13*v+3*m+14 := by
  simp only [cycle,triple,List.length_append,SATBounds.writeNat_length]
  omega

private theorem segment_run (v m n i : ℕ) (out : Word) (r : Registers 8) :
    Exec writer writer.start (bank (counters v m i) n out r)
      (5*(segment v m i n).length+23*n+2)
      (true,bank (counters v m (i+n)) 0 ((segment v m i n).reverse++out) r) := by
  change Exec (whileCounter 6 (chain cycleOps)) (.inl false) _ _ _
  induction n generalizing i out with
  | zero =>
    simpa [segment] using exec_whileCounter_done 6 (chain cycleOps) (bank (counters v m i) 0 out r) rfl
  | succ n ih =>
    have count : bank (counters v m i) (n+1) out r 6=true::unary n := List.replicate_succ ..
    have pop : set (bank (counters v m i) (n+1) out r) 6 (unary n) =
        bank (counters v m i) n out r := by
      funext q; fin_cases q <;> rfl
    have body := iteration v m i n out r
    rw [← pop] at body
    have h := exec_whileCounter_next 6 (chain cycleOps) count body
      (ih (i+1) ((cycle v m i).reverse++out))
    rw [segment_succ,List.length_append,cycle_length,List.reverse_append,List.append_assoc]
    simpa only [show i+1+n=i+(n+1) by omega,
      show 95*i+65*v+15*m+92+(5*(segment v m (i+1) n).length+23*n+2)+1 =
        5*(19*i+13*v+3*m+14+(segment v m (i+1) n).length)+23*(n+1)+2 by omega] using h

private theorem segment_length (v m n i : ℕ) :
    2*(segment v m i n).length=n*(38*i+26*v+6*m+9+19*n) := by
  induction n generalizing i with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment_succ,List.length_append,cycle_length]
    nlinarith only [ih (i+1)]

private theorem full_segment (v m : ℕ) : segment v m 0 v=suffix v m := by simp [segment,suffix]

theorem suffix_length (v m : ℕ) : 2*(suffix v m).length=v*(45*v+6*m+9) := by
  have h := segment_length v m v 0
  rw [full_segment] at h
  nlinarith only [h]

def steps (v m : ℕ) := 5*(suffix v m).length+23*v+2

theorem steps_formula (v m : ℕ) : 2*steps v m=5*v*(45*v+6*m+9)+46*v+4 := by
  unfold steps
  nlinarith only [suffix_length v m]

theorem suffix_run (v m : ℕ) (out : Word) (r : Registers 8) :
    Exec writer writer.start (bank (counters v m 0) v out r) (steps v m)
      (true,bank (counters v m v) 0 ((suffix v m).reverse++out) r) := by
  simpa only [full_segment,Nat.zero_add,steps] using segment_run v m v 0 out r

/-- The initialized nine-stack machine emits the complete suffix onto any reverse buffer. -/
theorem compiled_suffix (v m : ℕ) (out : Word) (r : Registers 8) :
    StackMachine.run (compile writer encoding) (steps v m)
      ⟨encoding.encode writer.start,bank (counters v m 0) v out r⟩ =
        some (true,bank (counters v m v) 0 ((suffix v m).reverse++out) r) := by
  exact compile_exec encoding (suffix_run v m out r)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisCycleWriter
