/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueConstantWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueConstantWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Emit all constant substitution regions with a fixed three-stack program. Five unary run lengths determine the loops, and the incoming variable-name prefix is preserved in the reverse output accumulator. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionLength
import D5.S0.Computability.BinaryMachine.StackControl
import D5.S0.Computability.BinaryMachine.StackParse

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueConstantWriter
open Complexity StackProgram StackControl
open StackMachine (Registers set)
open KleinOctantSATFirstTrueProjectionBlocks (repeatFields palette blocks choice)
open KleinOctantSATFirstTrueProjectionLength (bits bits_append bits_repeat)
set_option autoImplicit false

abbrev unary (n : ℕ) : Word := List.replicate n true
def bank (src : Word) (n : ℕ) (acc : Word) : Registers 2 := ![src,unary n,acc]
private def literal (pat : List ℕ) := write (k:=2) 2 (bits pat).reverse
private def runBlock (pat : List ℕ) := whileCounter (k:=2) 1 (literal pat)
private def counted (pat : List ℕ) := seq (StackParse.readUnary (k:=2) 0 1) (runBlock pat)

/-- Five counts in output order, with the fixed three palette triples between the last two runs. -/
def counts (m q v p : ℕ) := bits [m,q,v,2*p,30*p+18]
def program := seq (counted [0,1,1]) (seq (counted [0,2,1]) (seq (counted [1,0,1])
  (seq (counted [1,1,1]) (seq (literal palette) (counted [1,1,1])))))

private def literalEncoding (pat : List ℕ) := writeEncoding (bits pat).reverse
private def countedEncoding (pat : List ℕ) := StackParse.readUnaryEncoding.sum (Encoding.bool.sum (literalEncoding pat))
def encoding := (countedEncoding [0,1,1]).sum ((countedEncoding [0,2,1]).sum ((countedEncoding [1,0,1]).sum
  ((countedEncoding [1,1,1]).sum ((literalEncoding palette).sum (countedEncoding [1,1,1])))))

private theorem literal_run (pat : List ℕ) (w acc : Word) (n : ℕ) :
    Exec (literal pat) (literal pat).start (bank w n acc) (2*(bits pat).length+1)
      (true,bank w n ((bits pat).reverse++acc)) := by
  have h := exec_write (k:=2) 2 (bits pat).reverse (bank w n acc)
  have eq : set (bank w n acc) 2 ((bits pat).reverse++bank w n acc 2)=bank w n ((bits pat).reverse++acc) := by
    funext j; fin_cases j <;> rfl
  rwa [List.length_reverse,eq] at h

private theorem run_block (pat : List ℕ) (n : ℕ) (w acc : Word) : Exec (runBlock pat) (runBlock pat).start
    (bank w n acc) (n*(2*(bits pat).length+2)+2)
    (true,bank w 0 ((bits (repeatFields n pat)).reverse++acc)) := by
  induction n generalizing acc with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add]
    exact exec_whileCounter_done 1 (literal pat) (bank w 0 acc) rfl
  | succ n ih =>
    have pop : bank w (n+1) acc 1=true::unary n := rfl
    have eq : set (bank w (n+1) acc) 1 (unary n)=bank w n acc := by funext i; fin_cases i <;> rfl
    have h := exec_whileCounter_next 1 (literal pat) pop (by rw [eq]; exact literal_run pat w acc n) (ih _)
    have output : bits (repeatFields (n+1) pat)=bits pat++bits (repeatFields n pat) := by
      simp only [repeatFields,List.replicate_succ,List.flatten_cons,bits_append]
    rw [output,List.reverse_append,List.append_assoc]
    rw [show (n+1)*(2*(bits pat).length+2)+2=(2*(bits pat).length+1)+(n*(2*(bits pat).length+2)+2)+1 by ring]
    exact h

private def ticks (pat : List ℕ) (n : ℕ) := 2*n+4+(n*(2*(bits pat).length+2)+2)
private theorem counted_run (pat : List ℕ) (n : ℕ) (w acc : Word) :
    Exec (counted pat) (counted pat).start (bank (SAT.writeNat n++w) 0 acc) (ticks pat n)
      (true,bank w 0 ((bits (repeatFields n pat)).reverse++acc)) := by
  let r := bank (SAT.writeNat n++w) 0 acc
  have h := StackParse.exec_readUnary_encoded (k:=2) 0 1 (by decide) n w r rfl
  have eq : set (set r 0 w) 1 (unary n)=bank w n acc := by funext i; fin_cases i <;> rfl
  change Exec _ _ r (0+2*n+4) (true,set (set r 0 w) 1 (unary n)) at h
  rw [eq,Nat.zero_add] at h
  exact exec_seq _ _ h (run_block pat n w acc)

def cost (m q v p : ℕ) := 14*m+16*q+14*v+16*(2*p)+16*(30*p+18)+55

theorem program_run (ns : List ℕ) (m q e : ℕ) (tail : Word) :
    let v := 2*ns.length+m+q; let p := e+2*v
    Exec program program.start (bank (counts m q v p++tail) 0 (bits (ns.flatMap choice)).reverse)
      (cost m q v p) (true,bank tail 0 (bits (blocks ns m q e)).reverse) := by
  let v := 2*ns.length+m+q
  let p := e+2*v
  let x := (bits (ns.flatMap choice)).reverse
  let s4 := SAT.writeNat (30*p+18)++tail
  let s3 := SAT.writeNat (2*p)++s4
  let s2 := SAT.writeNat v++s3
  let s1 := SAT.writeNat q++s2
  have h1 := counted_run [0,1,1] m s1 x
  let x1 := (bits (repeatFields m [0,1,1])).reverse++x
  let x2 := (bits (repeatFields q [0,2,1])).reverse++x1
  let x3 := (bits (repeatFields v [1,0,1])).reverse++x2
  let x4 := (bits (repeatFields (2*p) [1,1,1])).reverse++x3
  have h2 := counted_run [0,2,1] q s2 x1
  have h3 := counted_run [1,0,1] v s3 x2
  have h4 := counted_run [1,1,1] (2*p) s4 x3
  have color := literal_run palette s4 x4 0
  have h5 := counted_run [1,1,1] (30*p+18) tail ((bits palette).reverse++x4)
  have input : counts m q v p++tail=SAT.writeNat m++s1 := by simp [counts,bits,SAT.writeValues,s1,s2,s3,s4,List.append_assoc]
  have run := exec_seq _ _ h1 (exec_seq _ _ h2 (exec_seq _ _ h3 (exec_seq _ _ h4 (exec_seq _ _ color h5))))
  have time : cost m q v p=ticks [0,1,1] m+(ticks [0,2,1] q+(ticks [1,0,1] v+
      (ticks [1,1,1] (2*p)+(2*(bits palette).length+1+ticks [1,1,1] (30*p+18))))) := by
    change _=2*m+4+(m*(2*5+2)+2)+(2*q+4+(q*(2*6+2)+2)+(2*v+4+(v*(2*5+2)+2)+
      (2*(2*p)+4+((2*p)*(2*6+2)+2)+(2*12+1+(2*(30*p+18)+4+((30*p+18)*(2*6+2)+2))))))
    unfold cost; ring
  change Exec program program.start (bank (counts m q v p++tail) 0 x) (cost m q v p) _
  rw [input,time]
  simp only [blocks,bits_append,List.reverse_append,List.append_assoc,x4,x3,x2,x1,x,p,v] at run ⊢
  exact run

theorem cost_le_bits (ns : List ℕ) (m q e : ℕ) : let v := 2*ns.length+m+q
    cost m q v (e+2*v) ≤ 3*(bits (blocks ns m q e)).length := by
  rw [KleinOctantSATFirstTrueProjectionLength.block_length]
  dsimp only [cost]
  omega

/-- A prepared prefix and the five unary counts suffice to finish the canonical CNF directory. -/
theorem directory_run (f : SAT.CNF) (tail : Word) :
    let ns := KleinOctantSATFirstTrueVertexNumbers.nameList f
    let m := f.flatten.length
    let q := ns.length+f.length
    let (v,e) := KleinOctantSATFirstTrueSourceProjection.sizes f ns.length m
    ∃ t, t ≤ 3*(KleinOctantSATFirstTrueProjectionDirectory.directory f).length ∧
      Exec program program.start (bank (counts m q v (e+2*v)++tail) 0 (bits (ns.flatMap choice)).reverse) t
        (true,bank tail 0 (KleinOctantSATFirstTrueProjectionDirectory.directory f).reverse) := by
  let ns := KleinOctantSATFirstTrueVertexNumbers.nameList f
  let m := f.flatten.length
  let q := ns.length+f.length
  let e := (KleinOctantSATFirstTrueSourceProjection.sizes f ns.length m).2
  have eq : bits (blocks ns m q e)=KleinOctantSATFirstTrueProjectionDirectory.directory f :=
    KleinOctantSATFirstTrueProjectionBlocks.directory_eq f
  have h := program_run ns m q e tail
  have bound := cost_le_bits ns m q e
  dsimp only at h bound ⊢
  rw [eq] at h bound
  exact ⟨_,bound,h⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueConstantWriter
