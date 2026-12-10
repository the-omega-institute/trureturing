/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueRowUpdate
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueRowUpdate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Consume the two polarity counts of a prefix probe. Insert a new signed literal only on its first occurrence, add exactly the incident edges, advance the column, and release the probe workspace. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTruePrefixMachine
import D5.S0.Computability.BinaryMachine.StackTableauArithmetic

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRowUpdate
open Complexity StackProgram StackTableauArithmetic
open StackMachine (Registers set)
open KleinOctantSATFirstTrueLiteralProbe (unary)
set_option autoImplicit false

def bank (v same opp size col edges : ℕ) (pre : Word) : Registers 7 :=
  ![unary v,unary same,unary opp,unary size,unary col,unary edges,pre,[]]

private def emptyDo {L : Type} (j : Fin 8) (p : Program 7 L) := peekCase j p (stop 7 true) (stop 7 true)
private def insertField (sign : Bool) := seq (prependNat (k:=7) 0 6 7) (push 6 sign)
private def bonus := emptyDo 2 (push (k:=7) 5 true)
private def insertNew (sign : Bool) := emptyDo 1 (insertField sign)
private def reset := seq (StackWords.clear (k:=7) 0) (seq (StackWords.clear 1) (StackWords.clear 2))
def program (sign : Bool) := seq bonus (seq (insertNew sign) (seq (StackWords.transfer 3 5)
  (seq (addLength 4 5 7) (seq (push 4 true) reset))))

private theorem on_empty {L : Type} (j : Fin 8) (p : Program 7 L) (r out : Registers 7) (t : ℕ)
    (z : r j=[]) (h : Exec p p.start r t (true,out)) :
    Exec (emptyDo j p) (emptyDo j p).start r (t+1) (true,out) := exec_peekCase_empty _ _ _ _ z h
private theorem on_full {L : Type} (j : Fin 8) (p : Program 7 L) (r : Registers 7) (tail : Word)
    (z : r j=true::tail) : Exec (emptyDo j p) (emptyDo j p).start r 2 (true,r) :=
  exec_peekCase_one _ _ _ _ z (exec_stop ..)

private theorem bonus_run (v n p s j e : ℕ) (w : Word) : ∃ t ≤ 3, Exec bonus bonus.start (bank v n p s j e w) t
    (true,bank v n p s j (e+(if p=0 then 1 else 0)) w) := by
  cases p with
  | zero =>
    let r := bank v n 0 s j e w
    have h := exec_push (k:=7) 5 true r
    have eq : set r 5 (true::r 5)=bank v n 0 s j (e+1) w := by funext i; fin_cases i <;> rfl
    rw [eq] at h
    exact ⟨3,by decide,on_empty 2 _ r _ 2 rfl h⟩
  | succ p =>
    refine ⟨2,by decide,?_⟩
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_zero]
    exact on_full 2 (push (k:=7) 5 true) (bank v n (p+1) s j e w) (unary p) rfl

def updated (v : ℕ) (sign : Bool) (same : ℕ) (w : Word) :=
  if same=0 then SAT.encodeLiteral ⟨v,sign⟩++w else w

private theorem insert_run (v n p s j e : ℕ) (sign : Bool) (w : Word) : ∃ t ≤ 5*v+9,
    Exec (insertNew sign) (insertNew sign).start (bank v n p s j e w) t
      (true,bank v n p s j e (updated v sign n w)) := by
  cases n with
  | zero =>
    let r := bank v 0 p s j e w
    have h := exec_prependNat (k:=7) 0 6 7 (by decide) (by decide) (by decide) r rfl
    let mid := bank v 0 p s j e (SAT.writeNat v++w)
    have eq : set r 6 (SAT.writeNat v++r 6)=mid := by funext i; fin_cases i <;> rfl
    rw [show (r 0).length=v from List.length_replicate,eq] at h
    have k := exec_push 6 sign mid
    have endEq : set mid 6 (sign::mid 6)=bank v 0 p s j e (updated v sign 0 w) := by funext i; fin_cases i <;> rfl
    rw [endEq] at k
    exact ⟨_,by omega,on_empty 1 (insertField sign) r _ _ rfl (exec_seq _ _ h k)⟩
  | succ n =>
    exact ⟨2,by omega,on_full 1 (insertField sign) (bank v (n+1) p s j e w) (unary n) rfl⟩

private theorem reset_run (v n p j e : ℕ) (w : Word) : Exec reset reset.start (bank v n p 0 j e w)
    (v+2+(n+2+(p+2))) (true,bank 0 0 0 0 j e w) := by
  have clearV := StackWords.exec_clear (k:=7) 0 (bank v n p 0 j e w)
  have clearN := StackWords.exec_clear (k:=7) 1 (bank 0 n p 0 j e w)
  have clearP := StackWords.exec_clear (k:=7) 2 (bank 0 0 p 0 j e w)
  have ev : set (bank v n p 0 j e w) 0 []=bank 0 n p 0 j e w := by funext i; fin_cases i <;> rfl
  have en : set (bank 0 n p 0 j e w) 1 []=bank 0 0 p 0 j e w := by funext i; fin_cases i <;> rfl
  have ep : set (bank 0 0 p 0 j e w) 2 []=bank 0 0 0 0 j e w := by funext i; fin_cases i <;> rfl
  rw [ev,show ((bank v n p 0 j e w) 0).length=v from List.length_replicate] at clearV
  rw [en,show ((bank 0 n p 0 j e w) 1).length=n from List.length_replicate] at clearN
  rw [ep,show ((bank 0 0 p 0 j e w) 2).length=p from List.length_replicate] at clearP
  exact exec_seq _ _ clearV (exec_seq _ _ clearN clearP)

theorem program_run (v n p s j e : ℕ) (sign : Bool) (w : Word) : ∃ t ≤ 6*v+5*j+2*s+n+p+26,
    Exec (program sign) (program sign).start (bank v n p s j e w) t
      (true,bank 0 0 0 0 (j+1) (e+j+(s+(if p=0 then 1 else 0))) (updated v sign n w)) := by
  let a := e+(if p=0 then 1 else 0)
  let z := updated v sign n w
  obtain ⟨t,ht,h⟩ := bonus_run v n p s j e w
  obtain ⟨u,hu,k⟩ := insert_run v n p s j a sign w
  let r := bank v n p s j a z
  have move := StackWords.exec_transfer (k:=7) 3 5 (by decide) r
  change Exec _ _ r (2*(unary s).length+2) (true,set (set r 3 []) 5 ((unary s).reverse++unary a)) at move
  have rev : (unary s).reverse++unary a=unary (s+a) := by rw [List.reverse_replicate,←List.replicate_add]
  have me : set (set r 3 []) 5 (unary (s+a))=bank v n p 0 j (s+a) z := by funext i; fin_cases i <;> rfl
  rw [List.length_replicate,rev,me] at move
  let mid := bank v n p 0 j (s+a) z
  have add := exec_add (k:=7) 4 5 7 (by decide) (by decide) (by decide) mid rfl j (s+a) rfl rfl
  have ae : set mid 5 (unary (j+(s+a)))=bank v n p 0 j (j+(s+a)) z := by funext i; fin_cases i <;> rfl
  rw [ae] at add
  let e' := j+(s+a)
  let old := bank v n p 0 j e' z
  have inc := exec_push 4 true old
  have ie : set old 4 (true::old 4)=bank v n p 0 (j+1) e' z := by funext i; fin_cases i <;> rfl
  rw [ie] at inc
  have res := reset_run v n p (j+1) e' z
  have run := exec_seq _ _ h (exec_seq _ _ k (exec_seq _ _ move (exec_seq _ _ add (exec_seq _ _ inc res))))
  rw [show e+j+(s+(if p=0 then 1 else 0))=e' by dsimp [e',a]; omega]
  exact ⟨_,by omega,run⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRowUpdate
