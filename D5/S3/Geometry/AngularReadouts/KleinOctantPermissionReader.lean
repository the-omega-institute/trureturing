/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPermissionReader
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPermissionReader
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite two-stack reader consumes the physical grid permissions in pairs and selects each pair by its certificate bit. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPermissionPayload

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPermissionReader
set_option autoImplicit false

open Complexity.StackProgram
open Complexity.StackMachine (Registers set)
open KleinOctantBinaryGrid KleinOctantUniformVerifier KleinOctantPermissionPayload
open KleinOctantSynchronousWeights KleinOctantSynchronousRows TernarySupportTransfer
variable {m b : ℕ}

inductive Control where
  | low
  | high (lowBit : Bool)
  | select (lowBit highBit : Bool)
  | stop (ok : Bool)
  deriving DecidableEq, Fintype

/-- Register zero holds the permission pairs and register one holds the witness and its suffix. -/
def reader : Program 1 Control where
  start := .low
  code
    | .low => .pop 0 (.stop true) (.high false) (.high true)
    | .high lo => .pop 0 (.stop false) (.select lo false) (.select lo true)
    | .select lo hi => .pop 1 (.stop false) (if lo then .low else .stop false)
        (if hi then .low else .stop false)
    | .stop ok => .halt ok

def buffers (permissions witness : List Bool) : Registers 1 :=
  fun i => if i=0 then permissions else witness

private theorem setTable (p w v : List Bool) : set (buffers p w) 0 v=buffers v w := by
  funext i
  fin_cases i <;> rfl

private theorem setWitness (p w v : List Bool) : set (buffers p w) 1 v=buffers p v := by
  funext i
  fin_cases i <;> rfl

/-- On success the unexamined witness suffix is available to the next verifier stage. -/
def scan : List Bool → List Bool → Bool × Registers 1
  | [],w => (true,buffers [] w)
  | [_],w => (false,buffers [] w)
  | _::_::p,[] => (false,buffers p [])
  | lo::hi::p,v::w => if (if v then hi else lo) then scan p w else (false,buffers p w)

private theorem low_step (lo : Bool) (p w : List Bool) :
    step reader .low (buffers (lo::p) w)=.inr (.high lo,buffers p w) := by
  cases lo <;> exact congrArg (fun r => Sum.inr (_,r)) (setTable _ _ _)

private theorem high_step (lo hi : Bool) (p w : List Bool) :
    step reader (.high lo) (buffers (hi::p) w)=.inr (.select lo hi,buffers p w) := by
  cases hi <;> exact congrArg (fun r => Sum.inr (_,r)) (setTable _ _ _)

private theorem select_step (lo hi v : Bool) (p w : List Bool) :
    step reader (.select lo hi) (buffers p (v::w))=
      .inr (if (if v then hi else lo) then .low else .stop false,buffers p w) := by
  cases v <;> exact congrArg (fun r => Sum.inr (_,r)) (setWitness _ _ _)

private theorem empty_low (w : List Bool) :
    step reader .low (buffers [] w)=.inr (.stop true,buffers [] w) :=
  congrArg (fun r => Sum.inr (_,r)) (setTable _ _ _)

private theorem empty_high (lo : Bool) (w : List Bool) :
    step reader (.high lo) (buffers [] w)=.inr (.stop false,buffers [] w) :=
  congrArg (fun r => Sum.inr (_,r)) (setTable _ _ _)

private theorem empty_select (lo hi : Bool) (p : List Bool) :
    step reader (.select lo hi) (buffers p [])=.inr (.stop false,buffers p []) :=
  congrArg (fun r => Sum.inr (_,r)) (setWitness _ _ _)


private theorem advance {q q' : Control} {r r' : Registers 1} (fuel : ℕ)
    (h : step reader q r=.inr (q',r')) : run reader (fuel+1) q r=run reader fuel q' r' := by
  rw [run,h]

/-- The bound includes the final empty read and halt, also when the table has odd length. -/
theorem raw_run (p w : List Bool) : run reader (3*(p.length/2)+3) reader.start (buffers p w)=
    some (scan p w) := by
  change run reader _ .low _=_
  match p,w with
  | [],w =>
    rw [show 3*(([] : List Bool).length/2)+3=3 by decide,advance 2 (empty_low w)]
    rfl
  | [lo],w =>
    rw [show 3*([lo].length/2)+3=3 by simp,advance 2 (low_step lo [] w),advance 1 (empty_high lo w)]
    rfl
  | lo::hi::p,ws =>
    have time : 3*((lo::hi::p).length/2)+3=3*(p.length/2)+3+1+1+1 := by
      simp only [List.length_cons]
      omega
    rw [time,advance _ (low_step lo (hi::p) ws),advance _ (high_step lo hi p ws)]
    cases ws with
    | nil =>
      rw [advance _ (empty_select lo hi p)]
      rfl
    | cons v w =>
      rw [advance _ (select_step lo hi v p w)]
      by_cases ok : (if v then hi else lo)=true
      · simp only [ok,ite_true,scan]
        exact raw_run p w
      · simp only [ok,scan]
        rfl
termination_by p.length

abbrev Position (m b : ℕ) := (Fin (m+1) × Fin 107) × Fin b

def position : Position m b ≃ Fin ((m+1)*107*b) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

private def entry (P : Permit m b) (k : Fin ((m+1)*107*b)) (v : Digit) :=
  let a := position.symm k
  P a.1.1 a.1.2 a.2 v

private def chosen (w : Word m b) (k : Fin ((m+1)*107*b)) :=
  let a := position.symm k
  finTwoEquiv (w a.2 (physical a.1.1 a.1.2))

/-- Physical certificate bits in the row, coordinate, digit order of the input file. -/
def physicalBits (w : Word m b) := (List.finRange ((m+1)*107*b)).map (chosen w)

private theorem paired {n : ℕ} (f : Fin (n*2) → Bool) :
    List.ofFn f=(List.finRange n).flatMap fun k =>
      [f (finProdFinEquiv (k,0)), f (finProdFinEquiv (k,1))] := by
  rw [KleinOctantCompilerGuard.splitBits,List.flatMap_def,← List.ofFn_eq_map]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext k
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  rfl

private theorem pairs (P : Permit m b) :
    permissionBits P=(List.finRange ((m+1)*107*b)).flatMap (fun k => [entry P k 0,entry P k 1]) := by
  unfold permissionBits
  rw [paired]
  apply List.flatMap_congr
  intro k _
  obtain ⟨a,rfl⟩ := position.surjective k
  have eq (v : Digit) : permIndex.symm (finProdFinEquiv (position a,v))=(a,v) :=
    permIndex.symm_apply_apply (a,v)
  simp only [eq,entry,Equiv.symm_apply_apply]

private theorem scan_pairs {α : Type} (ks : List α) (lo hi choice : α → Bool) (suffix : List Bool) (r : Registers 1) :
    scan (ks.flatMap fun k => [lo k,hi k]) (ks.map choice ++ suffix)=(true,r) ↔
      r=buffers [] suffix ∧ ∀ k ∈ ks, (if choice k then hi k else lo k)=true := by
  induction ks with
  | nil =>
    simpa [scan] using (eq_comm (a:=buffers [] suffix) (b:=r))
  | cons k ks ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,scan,List.forall_mem_cons]
    by_cases h : (if choice k then hi k else lo k)=true <;> simp [h,ih]

/-- The program accepts precisely the selected permissions, returning the untouched suffix. -/
theorem grid_run (P : Permit m b) (w : Word m b) (suffix : List Bool) (r : Registers 1) :
    run reader (3*((m+1)*107*b)+3) reader.start (buffers (permissionBits P) (physicalBits w ++ suffix))=
      some (true,r) ↔ r=buffers [] suffix ∧ ∀ i j h, P i j h (w h (physical i j))=true := by
  have budget : (permissionBits P).length/2=(m+1)*107*b := by simp [permissionBits]
  rw [←budget,raw_run,Option.some.injEq,pairs,physicalBits,scan_pairs]
  simp only [List.mem_finRange,forall_const]
  apply and_congr_right'
  rw [←position.forall_congr_right]
  simp only [entry,chosen,Equiv.symm_apply_apply,Prod.forall]
  constructor
  · intro allowed i j h
    have yes := allowed i j h
    generalize w h (physical i j)=v at *
    fin_cases v <;> exact yes
  · intro allowed i j h
    have yes := allowed i j h
    generalize w h (physical i j)=v at *
    fin_cases v <;> exact yes

/-- The same physical bits feed the finite signed-residue controller once numeral boundaries are inserted. -/
theorem physical_numerators (w : Word m b) : physicalBits w=(KleinOctantNumeratorTape.words w).flatten := by
  rw [physicalBits,←List.ofFn_eq_map,KleinOctantCompilerGuard.splitBits]
  rw [KleinOctantCompilerGuard.splitBits
    (fun k : Fin ((m+1)*107) => List.ofFn fun h : Fin b => chosen w (finProdFinEquiv (k,h)))]
  simp only [List.flatten_flatten,List.map_ofFn]
  unfold KleinOctantNumeratorTape.words
  rw [List.flatMap_def,←List.ofFn_eq_map,List.flatten_flatten,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  apply congrArg List.ofFn
  funext h
  change chosen w (position ((i,j),h))=decide (w h (physical i j)≠0)
  simp only [chosen,Equiv.symm_apply_apply]
  generalize w h (physical i j)=v
  fin_cases v <;> rfl

def auxiliaryBits (w : Word m b) : List Bool :=
  (List.ofFn fun h => finTwoEquiv (w h zeroCell)) ++ (List.ofFn fun h => finTwoEquiv (w h tipCell))

def certificate (w : Word m b) := physicalBits w ++ auxiliaryBits w

theorem certificate_length (w : Word m b) : (certificate w).length=witnessBits m b := by
  simp [certificate,physicalBits,auxiliaryBits,witnessBits]
  ring


end D5.S3.Geometry.AngularReadouts.KleinOctantPermissionReader
