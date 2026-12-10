/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueNameRankMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueNameRankMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the insertion rank and presence of any unary source name from a CNF packet on one binary tape. Read the ordered variable-vertex index from the output for each appearing name. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameRankSweep

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameRankMachine
open Complexity StackProgram
open StackMachine (Registers set)
open KleinOctantSATAxisCycleWriter (unary)
open KleinOctantSATFirstTrueNameRankSweep
open KleinOctantSATFirstTrueVertexNumbers (occursName)
open KleinOctantSATFirstTrueNameScan (frequency)
set_option autoImplicit false

def packet (f : SAT.CNF) (v : ℕ) := SAT.writeNat v ++ SAT.encode f

theorem packet_length (f : SAT.CNF) (v : ℕ) :
    (packet f v).length=v+1+(SAT.encode f).length := by simp [packet]

private def prepare := seq (StackParse.readUnary (k:=8) 0 7) (StackControl.moveWord 0 6 2)
private def writeRank := seq (push (k:=8) 0 false) (StackWords.transfer 8 0)
def program := seq prepare (seq sweep (seq checkName (seq writeRank present)))
def encoding := (StackParse.readUnaryEncoding.sum StackControl.moveEncoding).sum
  (KleinOctantSATFirstTrueNameRankSweep.encoding.sum (checkEncoding.sum
    ((Encoding.bool.sum (Encoding.fin 3)).sum (Encoding.fin 2))))
noncomputable def machine := compile program encoding

private theorem prepare_run (f : SAT.CNF) (v : ℕ) : let w := SAT.encode f
    Exec prepare prepare.start (state (packet f v) [] 0 0 0 0) (2*v+4+(4*w.length+6))
      (true,state [] w 0 0 v 0) := by
  let w := SAT.encode f
  let s := state (packet f v) [] 0 0 0 0
  let mid := state w [] 0 0 v 0
  have rd := StackParse.exec_readUnary_encoded (k:=8) 0 7 (by decide) v w s rfl
  have p : set (set s 0 w) 7 (unary v)=mid := by funext i; fin_cases i <;> rfl
  change Exec _ _ _ (0+2*v+4) (true,set (set s 0 w) 7 (unary v)) at rd
  rw [Nat.zero_add,p] at rd
  have mv := StackControl.exec_moveWord (k:=8) 0 6 2 (by decide) (by decide) (by decide) mid rfl
  change Exec _ _ _ (0+4*w.length+6) (true,set (set mid 0 []) 6 w) at mv
  have q : set (set mid 0 []) 6 w=state [] w 0 0 v 0 := by funext i; fin_cases i <;> rfl
  rw [Nat.zero_add,q] at mv
  exact exec_seq _ _ rd mv

private theorem write_run (w : Word) (v h r : ℕ) :
    Exec writeRank writeRank.start (state [] w v h 0 r) (2+(2*r+2))
      (true,state (SAT.writeNat r) w v h 0 0) := by
  let s := state [] w v h 0 r
  let mid := state [false] w v h 0 r
  have pushZero := exec_push (k:=8) 0 false s
  have p : set s 0 (false::s 0)=mid := by funext i; fin_cases i <;> rfl
  rw [p] at pushZero
  have tr := StackWords.exec_transfer (k:=8) 8 0 (by decide) mid
  have out : set (set mid 8 []) 0 ((mid 8).reverse++mid 0)=state (SAT.writeNat r) w v h 0 0 := by
    funext i; fin_cases i
    · change (unary r).reverse++[false]=SAT.writeNat r
      simp [unary,StackParse.writeNat_eq]
    all_goals rfl
  rw [out,show (mid 8).length=r from List.length_replicate] at tr
  exact exec_seq _ _ pushZero tr

theorem rank_le (f : SAT.CNF) (v : ℕ) : countRange f 0 v ≤ v := by
  simpa [countRange] using List.countP_le_length (p:=occursName f) (l:=List.range' 0 v)

theorem program_run (f : SAT.CNF) (v : ℕ) : let r := countRange f 0 v
    ∃ t ≤ 40*((packet f v).length+1)^2, Exec program program.start (state (packet f v) [] 0 0 0 0) t
      (occursName f v,state (SAT.writeNat r) (SAT.encode f) v (frequency f v) 0 0) := by
  let w := SAT.encode f
  let L := w.length
  let r := countRange f 0 v
  let h := frequency f v
  have prep := prepare_run f v
  obtain ⟨t,ht,sw⟩ := sweep_run f 0 v 0
  simp only [Nat.zero_add] at sw
  obtain ⟨u,hu,chk⟩ := check_run f v 0 r
  have wr := write_run w v h r
  have flag := present_run (SAT.writeNat r) w v h 0 0
  have eq : decide (0<h)=occursName f v := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact KleinOctantSATFirstTrueNameScan.positive_iff f v
  rw [eq] at flag
  refine ⟨_,?_,exec_seq _ _ prep (exec_seq _ _ sw (exec_seq _ _ chk (exec_seq _ _ wr flag)))⟩
  change t ≤ v*(16*L+17)+2 at ht
  change u ≤ 15*L+8 at hu
  rw [packet_length]
  change 2*v+4+(4*L+6)+(t+(u+(2+(2*r+2)+2))) ≤ 40*(v+1+L+1)^2
  have le := rank_le f v
  change r ≤ v at le
  nlinarith only [ht,hu,le,Nat.zero_le v,Nat.zero_le L,Nat.zero_le (v^2),Nat.zero_le (L^2),Nat.zero_le (v*L)]

/-- The halting bit reports presence, and the tape contains a terminated unary insertion rank. -/
theorem tape_run (f : SAT.CNF) (v : ℕ) : let Q := (packet f v).length
    ∃ t tape, t ≤ 64000*(Q+1)^4 ∧ Complexity.runInput (StackCompile.compile machine) t (packet f v) =
      some (occursName f v,tape) ∧ tape.output=SAT.writeNat (countRange f 0 v) := by
  let Q := (packet f v).length
  obtain ⟨u,hu,ex⟩ := program_run f v
  have init : (StackMachine.initial machine (packet f v)).registers=state (packet f v) [] 0 0 0 0 := by
    funext i; fin_cases i <;> rfl
  have run : StackMachine.runInput machine u (packet f v)=some
      (occursName f v,state (SAT.writeNat (countRange f 0 v)) (SAT.encode f) v (frequency f v) 0 0) := by
    change StackMachine.run machine u ⟨machine.start,(StackMachine.initial machine (packet f v)).registers⟩=_
    rw [init]
    exact compile_exec _ ex
  obtain ⟨t,tape,ht,h,ho⟩ := StackCompile.simulate machine u _ _ run
  refine ⟨t,tape,ht.trans ?_,h,ho⟩
  change u ≤ 40*(Q+1)^2 at hu
  change 2*Q+2*8+9+u*(4*((8+1)*(Q+u+1)+1)+13) ≤ 64000*(Q+1)^4
  calc
    _ ≤ 2*Q+2*8+9+40*(Q+1)^2*(4*(9*(Q+40*(Q+1)^2+1)+1)+13) := by gcongr
    _ ≤ _ := by ring_nf; omega

theorem numbered_choice (f : SAT.CNF) (v : KleinOctantSATClauseFreeVariables.Var f) (b : Bool) :
    (KleinOctantSATFirstTrueTable.number f (.inl (v,b))).val=2*countRange f 0 v.val+b.toNat := by
  rw [name_rank,KleinOctantSATFirstTrueVertexNumbers.choice_number]
  rfl

/-- Crossing the full source length counts every occurring name exactly once. -/
theorem full_rank (f : SAT.CNF) : countRange f 0 (SAT.encode f).length =
    (KleinOctantSATClauseFreeVariables.names f).card := by
  rw [←Finset.length_sort (s:=KleinOctantSATClauseFreeVariables.names f) (r:=(· ≤ ·)),
    ←KleinOctantSATFirstTrueVertexNumbers.sorted_names]
  simp only [countRange,KleinOctantSATFirstTrueVertexNumbers.nameList,List.range_eq_range',
    List.countP_eq_length_filter]

/-- A standalone occurrence query scans the source just once. -/
private def testHits := peekCase (k:=5) 5 (stop 5 false) (stop 5 true) (stop 5 true)
def membership := seq (StackParse.readUnary (k:=5) 0 1) (seq KleinOctantSATFirstTrueNameScan.scan testHits)
private def membershipEncoding := StackParse.readUnaryEncoding.sum
  (KleinOctantSATFirstTrueNameScan.encoding.sum
    (Encoding.unit.sum (Encoding.unit.sum (Encoding.unit.sum Encoding.unit))))
noncomputable def membershipMachine := compile membership membershipEncoding

theorem membership_run (f : SAT.CNF) (v : ℕ) : let w := packet f v
    ∃ t ≤ 10*(w.length+1), Exec membership membership.start (KleinOctantSATFirstTrueNameScan.bank w 0 0 0 0) t
      (occursName f v,KleinOctantSATFirstTrueNameScan.bank [] v 0 0 (frequency f v)) := by
  let w := SAT.encode f
  let s := KleinOctantSATFirstTrueNameScan.bank (packet f v) 0 0 0 0
  let mid := KleinOctantSATFirstTrueNameScan.bank w v 0 0 0
  let last (h : ℕ) := KleinOctantSATFirstTrueNameScan.bank [] v 0 0 h
  have rd := StackParse.exec_readUnary_encoded (k:=5) 0 1 (by decide) v w s rfl
  have ready : set (set s 0 w) 1 (unary v)=mid := by funext i; fin_cases i <;> rfl
  change Exec _ _ _ (0+2*v+4) (true,set (set s 0 w) 1 (unary v)) at rd
  rw [Nat.zero_add,ready] at rd
  obtain ⟨u,hu,sc⟩ := KleinOctantSATFirstTrueNameScan.scan_run f v [] 0
  simp only [List.append_nil,Nat.zero_add] at sc
  have finish (h : ℕ) : Exec testHits testHits.start (last h) 2 (decide (0<h),last h) := by
    cases h with
    | zero => exact exec_peekCase_empty 5 _ _ _ rfl (exec_stop _ _ _)
    | succ h => exact exec_peekCase_one 5 _ _ _ (tail:=unary h) rfl (exec_stop _ _ _)
  have flag := finish (frequency f v)
  have eq : decide (0<frequency f v)=occursName f v := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact KleinOctantSATFirstTrueNameScan.positive_iff f v
  rw [eq] at flag
  refine ⟨_,?_,exec_seq _ _ rd (exec_seq _ _ sc flag)⟩
  rw [packet_length]
  omega

theorem membership_tape (f : SAT.CNF) (v : ℕ) : let Q := (packet f v).length
    ∃ t tape, t ≤ 3000*(Q+1)^2 ∧ Complexity.runInput (StackCompile.compile membershipMachine) t (packet f v) =
      some (occursName f v,tape) := by
  let Q := (packet f v).length
  obtain ⟨u,hu,ex⟩ := membership_run f v
  have init : (StackMachine.initial membershipMachine (packet f v)).registers=
      KleinOctantSATFirstTrueNameScan.bank (packet f v) 0 0 0 0 := by funext i; fin_cases i <;> rfl
  have run : StackMachine.runInput membershipMachine u (packet f v)=some
      (occursName f v,KleinOctantSATFirstTrueNameScan.bank [] v 0 0 (frequency f v)) := by
    change StackMachine.run membershipMachine u ⟨membershipMachine.start,
      (StackMachine.initial membershipMachine (packet f v)).registers⟩=_
    rw [init]
    exact compile_exec _ ex
  obtain ⟨t,tape,ht,h,_⟩ := StackCompile.simulate membershipMachine u _ _ run
  refine ⟨t,tape,ht.trans ?_,h⟩
  change u ≤ 10*(Q+1) at hu
  change 2*Q+2*5+9+u*(4*((5+1)*(Q+u+1)+1)+13) ≤ 3000*(Q+1)^2
  calc
    _ ≤ 2*Q+2*5+9+10*(Q+1)*(4*(6*(Q+10*(Q+1)+1)+1)+13) := by gcongr
    _ ≤ _ := by ring_nf; omega

/-- Count the used names directly from the source. Its bit length bounds all possible names. -/
private def measure := seq (StackControl.moveWord (k:=8) 0 6 2) (StackWords.copyMap 6 7 2 true true)
def cardinality := seq measure (seq sweep writeRank)
private def cardEncoding := (StackControl.moveEncoding.sum StackWords.copyMapEncoding).sum
  (KleinOctantSATFirstTrueNameRankSweep.encoding.sum (Encoding.bool.sum (Encoding.fin 3)))
noncomputable def cardMachine := compile cardinality cardEncoding

theorem card_run (f : SAT.CNF) : let w := SAT.encode f; let d := (KleinOctantSATClauseFreeVariables.names f).card
    ∃ t ≤ 24*(w.length+1)^2, Exec cardinality cardinality.start (state w [] 0 0 0 0) t
      (true,state (SAT.writeNat d) w w.length 0 0 0) := by
  let w := SAT.encode f
  let L := w.length
  let d := (KleinOctantSATClauseFreeVariables.names f).card
  let s := state w [] 0 0 0 0
  let mid := state [] w 0 0 0 0
  have mv := StackControl.exec_moveWord (k:=8) 0 6 2 (by decide) (by decide) (by decide) s rfl
  have p : set (set s 0 []) 6 w=mid := by funext i; fin_cases i <;> rfl
  change Exec _ _ _ (0+4*L+6) (true,set (set s 0 []) 6 w) at mv
  rw [Nat.zero_add,p] at mv
  have cp := StackWords.exec_copyMap (k:=8) 6 7 2 (by decide) (by decide) (by decide) true true mid rfl
  have ones (xs : Word) : xs.map (StackWords.mapBit true true)=unary xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih => cases b <;> simp [StackWords.mapBit,unary,List.replicate_succ] at ih ⊢ <;> exact ih
  change Exec _ _ _ (0+5*L+6) (true,set mid 7 (w.map (StackWords.mapBit true true))) at cp
  have ready : set mid 7 (unary L)=state [] w 0 0 L 0 := by funext i; fin_cases i <;> rfl
  rw [Nat.zero_add,ones,ready] at cp
  obtain ⟨u,hu,sw⟩ := sweep_run f 0 L 0
  have heq : countRange f 0 L=d := full_rank f
  simp only [Nat.zero_add,heq] at sw
  refine ⟨_,?_,exec_seq _ _ (exec_seq _ _ mv cp) (exec_seq _ _ sw (write_run w L 0 d))⟩
  have sz := rank_le f L
  rw [heq] at sz
  change u ≤ L*(16*L+17)+2 at hu
  change 4*L+6+(5*L+6)+(u+(2+(2*d+2))) ≤ 24*(L+1)^2
  nlinarith only [hu,sz,Nat.zero_le L,Nat.zero_le (L^2)]

theorem card_tape (f : SAT.CNF) : let w := SAT.encode f; let L := w.length
    ∃ t tape, t ≤ 23000*(L+1)^4 ∧ Complexity.runInput (StackCompile.compile cardMachine) t w =
      some (true,tape) ∧ tape.output=SAT.writeNat (KleinOctantSATClauseFreeVariables.names f).card := by
  let w := SAT.encode f
  let L := w.length
  obtain ⟨u,hu,ex⟩ := card_run f
  have init : (StackMachine.initial cardMachine w).registers=state w [] 0 0 0 0 := by
    funext i; fin_cases i <;> rfl
  have run : StackMachine.runInput cardMachine u w=some
      (true,state (SAT.writeNat (KleinOctantSATClauseFreeVariables.names f).card) w L 0 0 0) := by
    change StackMachine.run cardMachine u ⟨cardMachine.start,(StackMachine.initial cardMachine w).registers⟩=_
    rw [init]
    exact compile_exec _ ex
  obtain ⟨t,tape,ht,h,ho⟩ := StackCompile.simulate cardMachine u _ _ run
  refine ⟨t,tape,ht.trans ?_,h,ho⟩
  change u ≤ 24*(L+1)^2 at hu
  change 2*L+2*8+9+u*(4*((8+1)*(L+u+1)+1)+13) ≤ 23000*(L+1)^4
  calc
    _ ≤ 2*L+2*8+9+24*(L+1)^2*(4*(9*(L+24*(L+1)^2+1)+1)+13) := by gcongr
    _ ≤ _ := by ring_nf; omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameRankMachine
