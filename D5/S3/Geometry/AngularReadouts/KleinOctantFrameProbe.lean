/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFrameProbe
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFrameProbe
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A uniform bounded-index program recovers both grid dimensions from the raw pair, verifies its exact input and certificate lengths, and checks that a denominator bit is set. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantHeaderTags
import D5.S0.Computability.BinaryMachine.StackTableauMachineBounds
import D5.S0.Computability.BinaryMachine.DecisionComposition

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFrameProbe
set_option autoImplicit false

open Complexity StackTableauEmitter KleinOctantHeaderTags
open KleinOctantUniformVerifier

def fileLength (m b : ℕ) := m+b+2+denseInputBits m b
def pairLength (m b : ℕ) := 2*fileLength m b+1+witnessBits m b
def dataStart (m b : ℕ) := fileLength m b+1+(m+1+b)+1

section Syntax
open NumExpr
variable {n : ℕ}

private def fileSize (m b : NumExpr n) := add (add (add m b) (const 2))
  (add b (mul (mul (mul (add m (const 1)) (const 107)) b) (const 2)))
private def pairSize (m b : NumExpr n) := add (add (mul (const 2) (fileSize m b)) (const 1))
  (mul b (add (mul (add m (const 1)) (const 107)) (const 2)))
private def track (address : NumExpr n) (lane : ℕ) := add (mul (const 4) address) (const lane)
private def bit (address : NumExpr n) (body : ClauseProgram n) := ClauseProgram.ifInput address .skip .skip body
private def same (a b : NumExpr n) (body : ClauseProgram n) :=
  ClauseProgram.ifLe a b (.ifLe b a body .skip) .skip

/-- Bind m, then b. The innermost environment stores b, m and tagged input length. -/
def framed (body : ClauseProgram 3) : ClauseProgram 1 :=
  let m : NumExpr 3 := var 1
  let b : NumExpr 3 := var 0
  let a := fileSize m b
  let start := add a (const 1)
  .forDown (var 0) (.forDown (var 1)
    (same (var 2) (mul (const 4) (pairSize m b))
      (bit (track a 1) (bit (track (add start m) 2)
        (bit (track (add start (add (add m (const 1)) b)) 3) body)))))

private def positiveBody : ClauseProgram 3 :=
  let m : NumExpr 4 := var 2
  let b : NumExpr 4 := var 1
  let start := add (add (add (fileSize m b) (const 1)) (add (add m (const 1)) b)) (const 1)
  .forDown (var 0) (bit (track (add start (var 0)) 0) (.clause []))
end Syntax

private theorem hit_bit {n : ℕ} (a : NumExpr n) (p : ClauseProgram n) (xs : Word) (env : Env n) :
    (bit a p).emit xs env≠[] ↔ xs[a.eval env]?=some true ∧ p.emit xs env≠[] := by
  rw [bit,ClauseProgram.emit]
  cases h : xs[a.eval env]? with
  | none => simp
  | some v => cases v <;> simp

private theorem hit_same {n : ℕ} (a b : NumExpr n) (p : ClauseProgram n) (xs : Word) (env : Env n) :
    (same a b p).emit xs env≠[] ↔ a.eval env=b.eval env ∧ p.emit xs env≠[] := by
  change (if a.eval env≤b.eval env then (if b.eval env≤a.eval env then p.emit xs env else []) else [])≠[] ↔ _
  by_cases ab : a.eval env≤b.eval env <;> by_cases ba : b.eval env≤a.eval env <;> simp_all <;> omega

private theorem hit_loop {n : ℕ} (a : NumExpr n) (p : ClauseProgram (n+1)) (xs : Word) (env : Env n) :
    (ClauseProgram.forDown a p).emit xs env≠[] ↔ ∃ i<a.eval env, p.emit xs (extend i env)≠[] := by
  simp [ClauseProgram.emit_forDown,List.flatMap_eq_nil_iff]

def envFor (xs : Word) (m b : ℕ) : Env 3 := extend b (extend m fun _ => (tags 3 xs).length)

def shaped (xs : Word) (m b : ℕ) :=
  xs.length=pairLength m b ∧ ∃ tail, xs=SAT.writeNat (fileLength m b)++(SAT.writeNat m++(SAT.writeNat b++tail))

theorem framed_iff (p : ClauseProgram 3) (xs : Word) :
    (framed p).emit (tags 3 xs) (fun _ => (tags 3 xs).length)≠[] ↔
      ∃ m b, shaped xs m b ∧ p.emit (tags 3 xs) (envFor xs m b)≠[] := by
  simp only [framed,hit_loop,hit_same,hit_bit,track,fileSize,pairSize,NumExpr.eval,extend_zero]
  change (∃ m<(tags 3 xs).length, ∃ b<(tags 3 xs).length,
    (tags 3 xs).length=4*pairLength m b ∧
    (tags 3 xs)[4*fileLength m b+1]?=some true ∧
    (tags 3 xs)[4*(fileLength m b+1+m)+2]?=some true ∧
    (tags 3 xs)[4*(fileLength m b+1+(m+1+b))+3]?=some true ∧ _) ↔ _
  constructor
  · rintro ⟨m,_,b,_,sz,h₁,h₂,h₃,hp⟩
    rw [length_tags] at sz
    exact ⟨m,b,⟨by omega,(headers xs _ _ _).1 ⟨h₁,h₂,h₃⟩⟩,hp⟩
  · rintro ⟨m,b,⟨sz,tail,ht⟩,hp⟩
    obtain ⟨h₁,h₂,h₃⟩ := (headers xs (fileLength m b) m b).2 ⟨tail,ht⟩
    have len := congrArg List.length ht
    simp only [List.length_append,SATBounds.writeNat_length] at len
    simp only [length_tags]
    simp only [envFor,length_tags] at hp
    exact ⟨m,by omega,b,by omega,by rw [sz],h₁,h₂,h₃,hp⟩

private theorem positive_iff (xs : Word) (m b : ℕ) :
    positiveBody.emit (tags 3 xs) (envFor xs m b)≠[] ↔ ∃ h<b, xs[dataStart m b+h]?=some true := by
  simp only [positiveBody,hit_loop,hit_bit,track,fileSize,NumExpr.eval,envFor,extend_zero,
    ClauseProgram.emit_clause,List.map_nil]
  change (∃ h<b, (tags 3 xs)[4*(dataStart m b+h)+0]?=some true ∧ [([] : SAT.Clause)]≠[]) ↔ _
  simp [data_at]

/-- On every binary word, accept exactly when the lengths agree and some denominator digit is one. -/
def valid (xs : Word) := ∃ m b, shaped xs m b ∧ ∃ h<b, xs[dataStart m b+h]?=some true

theorem positive_framed (xs : Word) :
    (framed positiveBody).emit (tags 3 xs) (fun _ => (tags 3 xs).length)≠[] ↔ valid xs := by
  simp only [framed_iff,positive_iff,valid]

private def firstBit : Machine where
  states := 0
  start := 0
  code _ a := .halt (decide (a=Symbol.bit true))

private theorem first_step (xs : Word) : runInput firstBit 1 xs=some (xs.head?.getD false,(initial firstBit xs).tape) := by
  cases xs with
  | nil => rfl
  | cons v vs => cases v <;> rfl

/-- Every fixed query over the three header tracks and the original input decides a P language. -/
theorem query_in_p (p : ClauseProgram 3) : InP (fun xs => ∃ m b,
    shaped xs m b ∧ p.emit (tags 3 xs) (envFor xs m b)≠[]) := by
  let f := fun xs => SAT.encode ((framed p).emit (tags 3 xs) (fun _ => (tags 3 xs).length))
  have pt : PolyTime f := polyTime_comp (polyTime_emitter (framed p)) KleinOctantHeaderTags.polytime
  have time : PolynomialTimeMachine firstBit := ⟨1,0,fun xs => ⟨1,_,_,by simp [powerBound_eq],first_step xs⟩⟩
  obtain ⟨M,runtime,ok⟩ := DecisionComposition.preprocess pt firstBit time
  refine ⟨M,runtime,fun xs => ?_⟩
  change (∃ m b, shaped xs m b ∧ p.emit (tags 3 xs) (envFor xs m b)≠[]) ↔ _
  rw [←framed_iff,ok]
  have step := first_step (f xs)
  have head (cnf : SAT.CNF) : (SAT.encode cnf).head?.getD false=true ↔ cnf≠[] := by
    cases cnf with
    | nil => decide
    | cons c cs => simp [SAT.encode,SAT.writeList,SAT.writeNat]
  constructor
  · intro hit
    have yes := (head _).2 hit
    exact ⟨1,_,by simpa only [f,yes] using step⟩
  · rintro ⟨t,tape,accepted⟩
    exact (head _).1 (congrArg Prod.fst (run_deterministic _ _ step accepted))

theorem in_p : InP valid := by
  have eq : valid=(fun xs => ∃ m b, shaped xs m b ∧ positiveBody.emit (tags 3 xs) (envFor xs m b)≠[]) := by
    funext xs
    apply propext
    simp only [valid,positive_iff]
  rw [eq]
  exact query_in_p positiveBody

open KleinOctantBinaryGrid KleinOctantBinaryFrame TernarySupportTransfer

def prefixBits (m b : ℕ) :=
  SAT.writeNat (fileLength m b) ++ SAT.writeNat m ++ SAT.writeNat b

theorem prefix_length (m b : ℕ) : (prefixBits m b).length=dataStart m b := by
  simp [prefixBits,dataStart]; omega

private theorem packet (a : File) (cert : Word) :
    pairWords (pack a) cert=prefixBits a.first a.second++(List.ofFn a.data++cert) := by
  rw [pairWords,length_pack]
  simp [prefixBits,pack,fileLength,StackParse.writeNat_eq,List.append_assoc]

private theorem body_den (a : File) (cert : Word) (h : Fin a.second) :
    (pairWords (pack a) cert)[dataStart a.first a.second+h.val]?=some (finTwoEquiv (den a h)) := by
  rw [packet,List.getElem?_append_right (by rw [prefix_length]; omega),prefix_length,Nat.add_sub_cancel_left]
  have inside : h.val<(List.ofFn a.data).length := by
    simp only [List.length_ofFn]
    change h.val<a.second+_
    omega
  rw [List.getElem?_append_left inside,List.getElem?_eq_getElem inside,List.getElem_ofFn]
  simp only [den,Equiv.apply_symm_apply]
  rfl

theorem shaped_iff (xs : Word) (m b : ℕ) : shaped xs m b ↔
    ∃ (v : Bits (denseInputBits m b)) (cert : Word),
      xs=pairWords (pack (⟨m,b,v⟩ : File)) cert ∧ cert.length=witnessBits m b := by
  constructor
  · rintro ⟨len,tail,ht⟩
    have form : xs=prefixBits m b++tail := by simpa only [prefixBits,List.append_assoc] using ht
    have tl := congrArg List.length form
    rw [List.length_append,prefix_length] at tl
    have total : tail.length=denseInputBits m b+witnessBits m b := by
      simp only [pairLength,fileLength,dataStart] at len tl
      omega
    let n := denseInputBits m b
    let v : Bits n := fun i => tail[i.val]'(by have := i.isLt; change _<denseInputBits m b at this; omega)
    have taken : List.ofFn v=tail.take n := by
      apply List.ext_getElem
      · simp [total,n]
      · intro i hi hj
        simp [v]
    refine ⟨v,tail.drop n,?_,by simp [n,total]⟩
    rw [packet,taken,List.take_append_drop,form]
  · rintro ⟨v,cert,rfl,len⟩
    rw [packet]
    refine ⟨?_,⟨List.ofFn v++cert,by simp [prefixBits]⟩⟩
    simp only [List.length_append,prefix_length,List.length_ofFn,len,pairLength,dataStart,fileLength]
    omega

private theorem positive_digits (a : File) : (∃ h : Fin a.second, finTwoEquiv (den a h)=true) ↔
    0<readWord (den a) := by
  rw [←KleinOctantBinaryGrid.positive_iff a]
  simp only [positive,List.any_eq_true,List.mem_finRange,true_and,decide_eq_true_eq]
  apply exists_congr
  intro h
  generalize den a h=v
  fin_cases v <;> decide

/-- Recognition on arbitrary input is equivalent to a canonical grid, exact witness size and positive denominator. -/
theorem binary_iff (xs : Word) : valid xs ↔ ∃ (a : File) (cert : Word),
    xs=pairWords (pack a) cert ∧ cert.length=witnessBits a.first a.second ∧ 0<readWord (den a) := by
  constructor
  · rintro ⟨m,b,frame,h,hb,yes⟩
    obtain ⟨v,cert,rfl,len⟩ := (shaped_iff _ _ _).1 frame
    let a : File := ⟨m,b,v⟩
    have atBit := body_den a cert ⟨h,hb⟩
    exact ⟨a,cert,rfl,len,(positive_digits a).1 ⟨⟨h,hb⟩,Option.some.inj (atBit.symm.trans yes)⟩⟩
  · rintro ⟨⟨m,b,v⟩,cert,rfl,len,pos⟩
    let a : File := ⟨m,b,v⟩
    obtain ⟨h,yes⟩ := (positive_digits a).2 pos
    exact ⟨m,b,(shaped_iff _ _ _).2 ⟨v,cert,rfl,len⟩,h.val,h.isLt,(body_den a cert h).trans (congrArg some yes)⟩

/-- A direct executable check with the same language as the compiled single-tape procedure. -/
def check (xs : Word) := (StackPair.decodePair xs).any fun (file,cert) =>
  (parse denseInputBits file).any fun a => decide (cert.length=witnessBits a.first a.second) && positive a

theorem check_iff (xs : Word) : check xs=true ↔ valid xs := by
  rw [binary_iff]
  constructor
  · intro ok
    obtain ⟨⟨file,cert⟩,hp,body⟩ := (Option.any_eq_true _ _).mp ok
    obtain ⟨a,ha,h⟩ := (Option.any_eq_true _ _).mp body
    obtain ⟨sz,pos⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨a,cert,((StackPair.decodePair_eq_some_iff ..).1 hp).trans (by rw [canonical ha]),
      of_decide_eq_true sz,(KleinOctantBinaryGrid.positive_iff a).1 pos⟩
  · rintro ⟨a,cert,rfl,len,pos⟩
    simp [check,parse_pack,len,(KleinOctantBinaryGrid.positive_iff a).2 pos]


end D5.S3.Geometry.AngularReadouts.KleinOctantFrameProbe
