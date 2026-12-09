/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPermissionTape
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPermissionTape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single tape checks the selected grid permissions directly on a paired binary grid and certificate, including its unary headers and denominator field, within quadratic time. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPermissionReader
import D5.S0.Computability.BinaryMachine.StackPair
import D5.S0.Computability.BinaryMachine.StackFrame

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPermissionTape
set_option autoImplicit false

open Complexity StackProgram
open StackMachine (Registers set)
open KleinOctantPermissionReader (Control reader buffers scan physicalBits)
open KleinOctantBinaryGrid KleinOctantPermissionPayload KleinOctantUniformVerifier KleinOctantSynchronousRows
open TernarySupportTransfer
variable {m b : ℕ}

def decision (file cert : List Bool) : Bool := Id.run do
  let some (_,rest) := SAT.readNat file | return false
  let some (width,body) := SAT.readNat rest | return false
  if width > body.length then return false
  return (scan (body.drop width) cert).1

def check (input : List Bool) : Bool := (StackPair.decodePair input).any fun p => decision p.1 p.2

private def slot (i : Fin 2) : Fin 7 := ⟨i.val,by have := i.isLt; omega⟩
private def readTable := StackFrame.lift slot reader
private def afterWidth := seq StackPair.gather readTable
private def widthProgram := seq (StackParse.readUnary StackPair.input StackPair.counter) afterWidth
private def fileProgram := seq (StackParse.readUnary (k:=6) 0 3) widthProgram
private def program := seq StackPair.unpack fileProgram

private noncomputable def labels : Encoding Control :=
  let e := (Fintype.equivFin Control).trans (finCongr (show Fintype.card Control=Fintype.card Control-1+1 by
    have := Fintype.card_pos_iff.mpr (⟨Control.low⟩ : Nonempty Control)
    omega))
  ⟨_,e,e.symm,e.symm_apply_apply⟩

noncomputable def stack := StackProgram.compile program (StackPair.unpackEncoding.sum
  (StackParse.readUnaryEncoding.sum (StackParse.readUnaryEncoding.sum (StackPair.gatherEncoding.sum labels))))

private theorem table_run (p cert : List Bool) (r : Registers 6) (hp : r 0=p) (hc : r 1=cert) :
    ∃ t out, t≤3*(p.length/2)+3 ∧ Exec readTable readTable.start r t ((scan p cert).1,out) := by
  obtain ⟨t,lim,raw⟩ := run_exists_exec _ _ _ _ _ (KleinOctantPermissionReader.raw_run p cert)
  have frame : StackFrame.pull slot r=buffers p cert := by
    funext j
    fin_cases j
    · exact hp
    · exact hc
  obtain ⟨out,e,_,_⟩ := StackFrame.exec_lift slot (by decide +revert) reader raw r frame
  exact ⟨t,out,lim,e⟩

private theorem gather_run (width : ℕ) (body cert : List Bool) (r : Registers 6)
    (hb : r StackPair.input=body) (hw : r StackPair.counter=List.replicate width true) (hc : r 1=cert) :
    ∃ t out, t≤6*body.length+6 ∧ Exec afterWidth afterWidth.start r t
      ((if width>body.length then false else (scan (body.drop width) cert).1),out) := by
  by_cases short : width>body.length
  · obtain ⟨out,h⟩ := StackPair.exec_gather_short body width r hb hw short
    exact ⟨4*body.length+3,out,by omega,by simpa only [ite_eq_left short,afterWidth,seq] using exec_seq_failure _ readTable h⟩
  · let prefixBits := body.take width
    let tailBits := body.drop width
    have n : prefixBits.length=width := by simp [prefixBits,Nat.min_eq_left (by omega : width≤body.length)]
    have g := StackPair.exec_gather prefixBits tailBits r (by simpa [prefixBits,tailBits] using hb) (by rw [n]; exact hw)
    let mid := StackPair.gathered r prefixBits tailBits
    obtain ⟨t,out,lim,e⟩ := table_run tailBits cert mid
      (by simp [mid,StackPair.gathered,StackPair.input,StackPair.work,StackPair.counter])
      (by simpa [mid,StackPair.gathered,StackPair.input,StackPair.work,StackPair.counter] using hc)
    refine ⟨_,out,?_,by simpa only [ite_eq_right short,tailBits,afterWidth,seq] using exec_seq _ _ g e⟩
    rw [n]
    simp only [tailBits,List.length_drop] at lim
    omega

private theorem width_run (rest cert : List Bool) (r : Registers 6)
    (hr : r 0=rest) (hc : r 1=cert) (empty : r 2=[]) :
    ∃ t out, t≤8*rest.length+10 ∧ Exec widthProgram widthProgram.start r t
      ((match SAT.readNat rest with
        | none => false
        | some (width,body) => if width>body.length then false else (scan (body.drop width) cert).1),out) := by
  have read := StackParse.exec_readUnary (k:=6) 0 2 (by decide) r
  have lim := StackParse.readUnaryTime_le (k:=6) 0 2 r
  rw [empty,hr] at lim
  cases parsed : SAT.readNat rest with
  | none =>
    simp only [StackParse.readUnaryResult,hr,parsed] at read
    exact ⟨_,_,by simpa using lim.trans (by simp; omega),exec_seq_failure _ _ read⟩
  | some v =>
    obtain ⟨width,body⟩ := v
    simp only [StackParse.readUnaryResult,hr,parsed] at read
    obtain ⟨t,out,gt,g⟩ := gather_run width body cert (set (set r 0 body) 2 (List.replicate width true))
      (by simp [StackPair.input]) (by simp [StackPair.counter]) (by simpa using hc)
    have size := congrArg List.length (SAT.readNat_eq_some parsed)
    simp only [List.length_append,SATBounds.writeNat_length] at size
    exact ⟨_,out,by simp only [List.length_nil,Nat.zero_add] at lim; omega,exec_seq _ _ read g⟩

private theorem file_run (file cert : List Bool) : ∃ t out, t≤10*file.length+14 ∧
    Exec fileProgram fileProgram.start (StackPair.unpacked file cert) t (decision file cert,out) := by
  let r := StackPair.unpacked file cert
  have hr : r 0=file := rfl
  have read := StackParse.exec_readUnary (k:=6) 0 3 (by decide) r
  have lim := StackParse.readUnaryTime_le (k:=6) 0 3 r
  change _≤0+2*file.length+4 at lim
  cases parsed : SAT.readNat file with
  | none =>
    simp only [StackParse.readUnaryResult,hr,parsed] at read
    exact ⟨StackParse.readUnaryTime 0 3 r,_,by omega,by simpa [decision,parsed,fileProgram,seq] using exec_seq_failure _ widthProgram read⟩
  | some v =>
    obtain ⟨rows,rest⟩ := v
    simp only [StackParse.readUnaryResult,hr,parsed] at read
    obtain ⟨t,out,wt,e⟩ := width_run rest cert (set (set r 0 rest) 3 (List.replicate rows true))
      (by simp) (by rfl) (by rfl)
    have size := congrArg List.length (SAT.readNat_eq_some parsed)
    simp only [List.length_append,SATBounds.writeNat_length] at size
    refine ⟨StackParse.readUnaryTime 0 3 r+t,out,by omega,?_⟩
    have done := exec_seq _ _ read e
    cases h : SAT.readNat rest with
    | none => simpa [decision,parsed,h,fileProgram,seq] using done
    | some v =>
      obtain ⟨width,body⟩ := v
      by_cases short : width>body.length <;> simpa [decision,parsed,h,short,fileProgram,seq] using done

theorem run_stack (xs : List Bool) : ∃ t out, t≤14*xs.length+22 ∧
    StackMachine.runInput stack t xs=some (check xs,out) := by
  obtain ⟨u,r,lim,h,frame⟩ := StackPair.unpack_runs xs
  cases hp : StackPair.decodePair xs with
  | none =>
    simp only [hp,Option.isSome_none] at h
    have e := exec_seq_failure _ fileProgram h
    refine ⟨u,r,by omega,?_⟩
    rw [show check xs=false by simp [check,hp]]
    exact compile_exec _ e
  | some v =>
    obtain ⟨file,cert⟩ := v
    simp only [hp,Option.isSome_some] at h
    rw [frame file cert hp] at h
    obtain ⟨t,out,ht,he⟩ := file_run file cert
    have size := congrArg List.length ((StackPair.decodePair_eq_some_iff ..).1 hp)
    simp [pairWords] at size
    have e := exec_seq _ _ h he
    refine ⟨u+t,out,by omega,?_⟩
    rw [show check xs=decision file cert by simp [check,hp]]
    exact compile_exec _ e


theorem run_tape (xs : List Bool) : ∃ t tape, t≤15000*(xs.length+1)^2 ∧
    runInput (StackCompile.compile stack) t xs=some (check xs,tape) := by
  obtain ⟨u,r,lim,h⟩ := run_stack xs
  obtain ⟨t,tape,ht,done,_⟩ := StackCompile.simulate stack u xs (check xs,r) h
  refine ⟨t,tape,ht.trans ((StackCompile.budget_mono stack xs.length lim).trans ?_),done⟩
  change 2*xs.length+2*6+9+(14*xs.length+22)*(4*((6+1)*(xs.length+(14*xs.length+22)+1)+1)+13)≤_
  ring_nf
  omega

theorem in_p : InP (fun xs => check xs=true) := by
  refine ⟨StackCompile.compile stack,⟨15000,2,fun xs => ?_⟩,fun xs => ?_⟩
  · obtain ⟨t,tape,lim,h⟩ := run_tape xs
    exact ⟨t,_,tape,lim,h⟩
  · obtain ⟨t,tape,_,h⟩ := run_tape xs
    constructor
    · intro yes
      exact ⟨t,tape,yes ▸ h⟩
    · rintro ⟨s,tape',h'⟩
      exact congrArg Prod.fst (run_deterministic _ _ h h')

/-- The external binary interface agrees with the physical permission constraint at every precision. -/
theorem grid_check (d : Fin b → Digit) (P : Permit m b) (w : KleinOctantSynchronousWeights.Word m b)
    (suffix : List Bool) :
    check (pairWords (KleinOctantBinaryFrame.pack (grid d P)) (physicalBits w++suffix))=true ↔
      ∀ i j h, P i j h (w h (physical i j))=true := by
  let bits := List.ofFn fun h => finTwoEquiv (d h)
  have size : b≤(bits++permissionBits P).length := by simp [bits]
  have drop : (bits++permissionBits P).drop b=permissionBits P := by
    simpa only [show bits.length=b from List.length_ofFn] using List.drop_left (l₁:=bits) (l₂:=permissionBits P)
  simp only [check,StackPair.decodePair_pairWords,Option.any_some,decision,pack_grid,SAT.readNat_writeNat]
  change (if b>(bits++permissionBits P).length then false else
    (scan ((bits++permissionBits P).drop b) (physicalBits w++suffix)).1)=true ↔ _
  rw [ite_eq_right (by omega),drop]
  have run := KleinOctantPermissionReader.raw_run (permissionBits P) (physicalBits w++suffix)
  have budget : (permissionBits P).length/2=(m+1)*107*b := by simp [permissionBits]
  rw [budget] at run
  constructor
  · intro ok
    exact ((KleinOctantPermissionReader.grid_run P w suffix _).1
      (run.trans (congrArg some (Prod.ext ok rfl)))).2
  · intro ok
    have yes := (KleinOctantPermissionReader.grid_run P w suffix (buffers [] suffix)).2 ⟨rfl,ok⟩
    exact congrArg Prod.fst (Option.some.inj (run.symm.trans yes))

private theorem grid_fields (a : File) : grid (den a) (permit a)=a := by
  obtain ⟨m,b,data⟩ := a
  apply congrArg (KleinOctantBinaryFrame.Frame.mk m b)
  funext k
  obtain ⟨h|j,rfl⟩ := (@finSumFinEquiv b ((m+1)*107*b*2)).surjective k
  · let a : File := ⟨m,b,data⟩
    have eq := congrArg finTwoEquiv (congrFun (den_grid (den a) (permit a)) h)
    change (grid (den a) (permit a)).data (finSumFinEquiv (.inl h))=a.data (finSumFinEquiv (.inl h))
    simp only [den,Equiv.apply_symm_apply] at eq
    exact eq
  · obtain ⟨⟨⟨⟨i,j⟩,h⟩,v⟩,rfl⟩ := permIndex.surjective j
    exact congrFun (congrFun (congrFun (congrFun (permit_grid _ _) i) j) h) v

theorem file_check (a : File) (w : KleinOctantSynchronousWeights.Word a.first a.second) :
    check (pairWords (KleinOctantBinaryFrame.pack a) (KleinOctantPermissionReader.certificate w))=true ↔
      ∀ i j h, permit a i j h (w h (physical i j))=true := by
  have h := grid_check (den a) (permit a) w (KleinOctantPermissionReader.auxiliaryBits w)
  rw [grid_fields a] at h
  exact h

/-- Exact remaining geometric obligations after the binary permission machine. -/
theorem language_iff (xs : List Bool) : language xs ↔
    ∃ (a : File) (w : KleinOctantSynchronousWeights.Word a.first a.second),
      xs=KleinOctantBinaryFrame.pack a ∧
      (KleinOctantPermissionReader.certificate w).length≤xs.length ∧
      check (pairWords xs (KleinOctantPermissionReader.certificate w))=true ∧
      0<readWord (den a) ∧ KleinOctantGridReadback.admissible (den a) w := by
  constructor
  · rintro ⟨a,w,rfl,hd,hw,hp⟩
    refine ⟨a,w,rfl,?_,(file_check a w).2 hp,hd,hw⟩
    rw [KleinOctantPermissionReader.certificate_length,KleinOctantBinaryFrame.length_pack]
    have lim := (witness_length a.first a.second).2
    omega
  · rintro ⟨a,w,rfl,_,yes,hd,hw⟩
    exact ⟨a,w,rfl,hd,hw,(file_check a w).1 yes⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantPermissionTape
