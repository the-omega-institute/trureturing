/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueNameDirectory
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueNameDirectory
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Generate a counted directory of the distinct original variable names in increasing order by scanning candidates downwards and prepending only those present in the source. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameRankSweep
import D5.S0.Computability.BinaryMachine.StackTableauArithmetic

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameDirectory
open Complexity StackProgram StackControl StackTableauArithmetic
open StackMachine (Registers set)
open KleinOctantSATAxisCycleWriter (unary)
open KleinOctantSATFirstTrueNameRankSweep (checkName checkEncoding)
open KleinOctantSATFirstTrueVertexNumbers (occursName nameList)
set_option autoImplicit false

def bank (input saved out : Word) (v h n k : ℕ) : Registers 9 :=
  ![input,unary v,[],[],[],unary h,saved,unary n,unary k,out]
private def slot (i : Fin 9) : Fin 10 := ⟨i.val,by omega⟩
private def check := StackFrame.lift slot checkName
private theorem check_run (f : SAT.CNF) (v n k : ℕ) (o : Word) : let w := SAT.encode f
    ∃ t ≤ 15*w.length+8, Exec check check.start (bank [] w o v 0 n k) t
      (true,bank [] w o v (KleinOctantSATFirstTrueNameScan.frequency f v) n k) := by
  let w := SAT.encode f
  let s := bank [] w o v 0 n k
  obtain ⟨t,ht,h⟩ := KleinOctantSATFirstTrueNameRankSweep.check_run f v n k
  have view : StackFrame.pull slot s=KleinOctantSATFirstTrueNameRankSweep.state [] w v 0 n k := by
    funext i; fin_cases i <;> rfl
  obtain ⟨out,run,post,keep⟩ := StackFrame.exec_lift slot (by decide +revert) _ h s view
  refine ⟨t,ht,?_⟩
  have eq : out=bank [] w o v (KleinOctantSATFirstTrueNameScan.frequency f v) n k := by
    funext i; fin_cases i
    · exact congrFun post 0
    · exact congrFun post 1
    · exact congrFun post 2
    · exact congrFun post 3
    · exact congrFun post 4
    · exact congrFun post 5
    · exact congrFun post 6
    · exact congrFun post 7
    · exact congrFun post 8
    · exact keep 9 (by decide)
  exact eq ▸ run

private def emit := seq (prependNat (k:=9) 1 9 2) (push 8 true)
private def select := peekCase (k:=9) 5 (stop 9 true) emit emit
private def visit := seq (StackWords.copy (k:=9) 7 1 2) (seq check (seq select (StackWords.clear 5)))
def sweep := whileCounter (k:=9) 7 visit
private def emitEncoding := prependNatEncoding.sum Encoding.bool
private def selectEncoding := Encoding.unit.sum (Encoding.unit.sum (emitEncoding.sum emitEncoding))
def encoding := Encoding.bool.sum (StackWords.copyMapEncoding.sum (checkEncoding.sum (selectEncoding.sum Encoding.bool)))

private theorem emit_run (w o : Word) (v h n k : ℕ) : Exec emit emit.start (bank [] w o v h n k)
    (5*v+6+2) (true,bank [] w (SAT.writeNat v++o) v h n (k+1)) := by
  let s := bank [] w o v h n k
  let mid := bank [] w (SAT.writeNat v++o) v h n k
  have pr := exec_prependNat (k:=9) 1 9 2 (by decide) (by decide) (by decide) s rfl
  rw [show (s 1).length=v from List.length_replicate] at pr
  have eq : set s 9 (SAT.writeNat v++s 9)=mid := by funext i; fin_cases i <;> rfl
  rw [eq] at pr
  have pu := exec_push (k:=9) 8 true mid
  have eq2 : set mid 8 (true::mid 8)=bank [] w (SAT.writeNat v++o) v h n (k+1) := by
    funext i; fin_cases i <;> rfl
  rw [eq2] at pu
  exact exec_seq _ _ pr pu

private theorem select_run (w o : Word) (v h n k : ℕ) : ∃ t ≤ 5*v+9,
    Exec select select.start (bank [] w o v h n k) t
      (true,bank [] w (if 0<h then SAT.writeNat v++o else o) v h n (k+(decide (0<h)).toNat)) := by
  cases h with
  | zero => exact ⟨2,by omega,exec_peekCase_empty 5 _ _ _ rfl (exec_stop _ _ _)⟩
  | succ h => exact ⟨_,by omega,exec_peekCase_one 5 _ _ _ (tail:=unary h) rfl (emit_run ..)⟩

def below (f : SAT.CNF) (n : ℕ) := (List.range n).filter (occursName f)
def fields (ns : List ℕ) := ns.flatMap SAT.writeNat

private theorem visit_run (f : SAT.CNF) (n old k : ℕ) (o : Word) : let w := SAT.encode f
    ∃ t ≤ old+10*n+16*w.length+25, Exec visit visit.start (bank [] w o old 0 n k) t
      (true,bank [] w (if occursName f n then SAT.writeNat n++o else o) n 0 n (k+(occursName f n).toNat)) := by
  let w := SAT.encode f
  let s := bank [] w o old 0 n k
  let h := KleinOctantSATFirstTrueNameScan.frequency f n
  have cp := StackWords.exec_copy (k:=9) 7 1 2 (by decide) (by decide) (by decide) s rfl
  have p : set s 1 (s 7)=bank [] w o n 0 n k := by funext i; fin_cases i <;> rfl
  rw [p,show (s 1).length=old from List.length_replicate,show (s 7).length=n from List.length_replicate] at cp
  obtain ⟨t,ht,ck⟩ := check_run f n n k o
  obtain ⟨u,hu,pr⟩ := select_run w o n h n k
  have eq : decide (0<h)=occursName f n := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact KleinOctantSATFirstTrueNameScan.positive_iff f n
  have eq' : (0<h) ↔ occursName f n=true := KleinOctantSATFirstTrueNameScan.positive_iff f n
  rw [eq] at pr
  simp only [propext eq'] at pr
  let o' := if occursName f n then SAT.writeNat n++o else o
  let k' := k+(occursName f n).toNat
  let last := bank [] w o' n h n k'
  have cl := StackWords.exec_clear (k:=9) 5 last
  have endEq : set last 5 []=bank [] w o' n 0 n k' := by funext i; fin_cases i <;> rfl
  rw [endEq,show (last 5).length=h from List.length_replicate] at cl
  refine ⟨_,?_,exec_seq _ _ cp (exec_seq _ _ ck (exec_seq _ _ pr cl))⟩
  have le := KleinOctantSATFirstTrueNameRankSweep.frequency_bound f n
  dsimp only [w,h]; omega

/-- Iterate downwards, so a prepended record is always smaller than the existing suffix. -/
theorem sweep_run (f : SAT.CNF) (n old k : ℕ) (o : Word) (hn : n ≤ (SAT.encode f).length)
    (ho : old ≤ (SAT.encode f).length) : let w := SAT.encode f; let xs := below f n
    ∃ t ≤ n*(27*w.length+26)+2, Exec sweep sweep.start (bank [] w o old 0 n k) t
      (true,bank [] w (fields xs++o) (if n=0 then old else 0) 0 0 (k+xs.length)) := by
  induction n generalizing old k o with
  | zero => exact ⟨2,by simp,exec_whileCounter_done 7 visit _ rfl⟩
  | succ n ih =>
    let w := SAT.encode f
    let s := bank [] w o old 0 (n+1) k
    let b := occursName f n
    let o' := if b then SAT.writeNat n++o else o
    have dec : set s 7 (unary n)=bank [] w o old 0 n k := by funext i; fin_cases i <;> rfl
    obtain ⟨t,ht,vis⟩ := visit_run f n old k o
    obtain ⟨u,hu,rest⟩ := ih n (k+b.toNat) o' (by omega) (by omega)
    have ex := exec_whileCounter_next 7 visit (show s 7=true::unary n from rfl) (by rw [dec]; exact vis) rest
    refine ⟨t+u+1,?_,?_⟩
    · change _ ≤ (n+1)*(27*w.length+26)+2
      rw [Nat.add_mul,one_mul]
      dsimp only [w]; omega
    · have endName : (if n=0 then n else 0)=0 := by split <;> omega
      change Exec (whileCounter 7 visit) (.inl false) _ _ _
      rw [endName] at ex
      cases flag : occursName f n <;>
        simpa [s,b,o',below,List.range_succ,flag,fields,List.append_assoc,Nat.add_comm,
          Nat.add_assoc,Nat.add_left_comm] using ex

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameDirectory
