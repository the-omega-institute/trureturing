/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueChoiceWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueChoiceWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Expand a counted file of unary variable names to the two rational choice triples per name. Each unary bit is read once and copied twice to both the output and a scratch stack for the second sign. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueConstantWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueChoiceWriter
open Complexity StackProgram StackControl
open StackMachine (Registers set)
open KleinOctantSATFirstTrueProjectionBlocks (choice)
open KleinOctantSATFirstTrueProjectionLength (bits bits_append)
open KleinOctantSATFirstTrueConstantWriter (unary)
set_option autoImplicit false

def bank (src : Word) (n : ℕ) (acc scratch : Word) : Registers 3 := ![src,unary n,acc,scratch]
private def first : Word := [false,true,true,true]
private def middle : Word := [false,true,false,false,true,true,true,true]
private def lastBits : Word := [false,true,false]

private def doubleField : Program 3 (Fin 7) where
  start := 0
  code i := match i with
    | 0 => .pop 0 6 5 1
    | 1 => .push 2 true 2
    | 2 => .push 2 true 3
    | 3 => .push 3 true 4
    | 4 => .push 3 true 0
    | 5 => .halt true
    | _ => .halt false

private def put (w : Word) := write (k:=3) 2 w.reverse
private def one := seq (put first) (seq doubleField (seq (put middle) (seq (StackWords.transfer 3 2) (put lastBits))))
private def names := whileCounter (k:=3) 1 one
def program := seq (StackParse.readUnary (k:=3) 0 1) names
private def oneEncoding := (writeEncoding first.reverse).sum ((Encoding.fin 6).sum
  ((writeEncoding middle.reverse).sum ((Encoding.fin 3).sum (writeEncoding lastBits.reverse))))
def encoding := StackParse.readUnaryEncoding.sum (Encoding.bool.sum oneEncoding)

private theorem input (src dst : Word) (n : ℕ) (acc aux : Word) : set (bank src n acc aux) 0 dst=bank dst n acc aux := by
  funext j; fin_cases j <;> rfl
private theorem output (src : Word) (n : ℕ) (acc dst aux : Word) : set (bank src n acc aux) 2 dst=bank src n dst aux := by
  funext j; fin_cases j <;> rfl
private theorem stash (src : Word) (n : ℕ) (acc aux dst : Word) : set (bank src n acc aux) 3 dst=bank src n acc dst := by
  funext j; fin_cases j <;> rfl

private theorem put_run (w src : Word) (n : ℕ) (acc aux : Word) :
    Exec (put w) (put w).start (bank src n acc aux) (2*w.length+1) (true,bank src n (w.reverse++acc) aux) := by
  have h := exec_write (k:=3) 2 w.reverse (bank src n acc aux)
  rw [List.length_reverse,output] at h
  exact h

private theorem double_run (x n : ℕ) (tail acc aux : Word) : Exec doubleField 0
    (bank (SAT.writeNat x++tail) n acc aux) (5*x+2)
    (true,bank tail n (unary (2*x)++acc) (unary (2*x)++aux)) := by
  induction x generalizing acc aux with
  | zero =>
    exact .next (congrArg (fun r => Sum.inr (5,r)) (input _ tail n acc aux)) (.halt rfl)
  | succ x ih =>
    let w := SAT.writeNat x++tail
    have pop : StackProgram.step doubleField 0 (bank (SAT.writeNat (x+1)++tail) n acc aux)=
        .inr (1,bank w n acc aux) := congrArg (fun r => Sum.inr (1,r)) (input _ w n acc aux)
    have p1 : StackProgram.step doubleField 1 (bank w n acc aux)=.inr (2,bank w n (true::acc) aux) :=
      congrArg (fun r => Sum.inr (2,r)) (output ..)
    have p2 : StackProgram.step doubleField 2 (bank w n (true::acc) aux)=.inr (3,bank w n (true::true::acc) aux) :=
      congrArg (fun r => Sum.inr (3,r)) (output ..)
    have p3 : StackProgram.step doubleField 3 (bank w n (true::true::acc) aux)=.inr (4,bank w n (true::true::acc) (true::aux)) :=
      congrArg (fun r => Sum.inr (4,r)) (stash ..)
    have p4 : StackProgram.step doubleField 4 (bank w n (true::true::acc) (true::aux))=.inr (0,bank w n (true::true::acc) (true::true::aux)) :=
      congrArg (fun r => Sum.inr (0,r)) (stash ..)
    have eq (xs : Word) : unary (2*(x+1))++xs=unary (2*x)++true::true::xs := by
      rw [Nat.mul_add,unary,List.replicate_add,List.append_assoc]; rfl
    rw [eq,eq,show 5*(x+1)+2=(5*x+2)+1+1+1+1+1 by omega]
    exact .next pop (.next p1 (.next p2 (.next p3 (.next p4 (ih _ _)))))

private theorem wire (x : ℕ) : bits (choice x)=first++unary (2*x)++middle++unary (2*x)++lastBits := by
  simp only [choice,bits,SAT.writeValues,StackParse.writeNat_eq,List.replicate_add,List.append_assoc]
  rfl

theorem one_run (x n : ℕ) (tail acc : Word) : Exec one one.start (bank (SAT.writeNat x++tail) n acc []) (9*x+37)
    (true,bank tail n ((bits (choice x)).reverse++acc) []) := by
  let a := first.reverse++acc
  let u := unary (2*x)
  let b := middle.reverse++(u++a)
  have h1 := put_run first (SAT.writeNat x++tail) n acc []
  have h2 := double_run x n tail a []
  rw [List.append_nil] at h2
  have h3 := put_run middle tail n (u++a) u
  have mv := StackWords.exec_transfer (k:=3) 3 2 (by decide) (bank tail n b u)
  change Exec _ _ _ (2*u.length+2) (true,set (set (bank tail n b u) 3 []) 2 (u.reverse++b)) at mv
  have len : u.length=2*x := List.length_replicate
  have rev : u.reverse=u := List.reverse_replicate
  rw [len,rev,stash,output] at mv
  have h5 := put_run lastBits tail n (u++b) []
  have h := exec_seq _ _ h1 (exec_seq _ _ h2 (exec_seq _ _ h3 (exec_seq _ _ mv h5)))
  rw [wire,List.reverse_append,List.reverse_append,List.reverse_append,List.reverse_append]
  change Exec _ _ _ _ (true,bank tail n (_++acc) [])
  rw [show 9*x+37=(2*first.length+1)+(5*x+2+(2*middle.length+1+(2*(2*x)+2+(2*lastBits.length+1)))) by
    change _=9+(5*x+2+(17+(2*(2*x)+2+7))); omega]
  simp only [List.append_assoc,u,a,b,List.reverse_replicate,unary] at h ⊢
  exact h

def cost (ns : List ℕ) := 2*ns.length+4+((ns.map (fun x => 9*x+38)).sum+2)

private theorem names_run (ns : List ℕ) (tail acc : Word) : Exec names names.start
    (bank (bits ns++tail) ns.length acc []) ((ns.map (fun x => 9*x+38)).sum+2)
    (true,bank tail 0 ((bits (ns.flatMap choice)).reverse++acc) []) := by
  induction ns generalizing acc with
  | nil => exact exec_whileCounter_done 1 one (bank tail 0 acc []) rfl
  | cons x ns ih =>
    let w := bits ns++tail
    have dec : set (bank (SAT.writeNat x++w) (ns.length+1) acc []) 1 (unary ns.length)=
        bank (SAT.writeNat x++w) ns.length acc [] := by funext j; fin_cases j <;> rfl
    have h := exec_whileCounter_next 1 one (r:=bank (SAT.writeNat x++w) (ns.length+1) acc []) (tail:=unary ns.length) (b:=true)
      rfl (by rw [dec]; exact one_run x ns.length w acc) (ih _)
    have src : bits (x::ns)++tail=SAT.writeNat x++w := List.append_assoc ..
    rw [src,List.length_cons,List.flatMap_cons,bits_append,List.reverse_append,List.append_assoc,List.map_cons,List.sum_cons]
    rw [show 9*x+38+(ns.map (fun x => 9*x+38)).sum+2=(9*x+37)+((ns.map (fun x => 9*x+38)).sum+2)+1 by omega]
    exact h

theorem program_run (ns : List ℕ) (tail acc : Word) : Exec program program.start
    (bank (SAT.writeList SAT.writeNat ns++tail) 0 acc []) (cost ns)
    (true,bank tail 0 ((bits (ns.flatMap choice)).reverse++acc) []) := by
  let w := bits ns++tail
  let r := bank (SAT.writeList SAT.writeNat ns++tail) 0 acc []
  have h := StackParse.exec_readUnary_encoded (k:=3) 0 1 (by decide) ns.length w r (List.append_assoc ..)
  have eq : set (set r 0 w) 1 (unary ns.length)=bank w ns.length acc [] := by funext j; fin_cases j <;> rfl
  change Exec _ _ r (0+2*ns.length+4) (true,set (set r 0 w) 1 (unary ns.length)) at h
  rw [eq,Nat.zero_add] at h
  exact exec_seq _ _ h (names_run ns tail acc)

theorem cost_le_output (ns : List ℕ) : cost ns≤3*(bits (ns.flatMap choice)).length+6 := by
  induction ns with
  | nil => decide
  | cons x ns ih =>
    have len : (bits (choice x)).length=15+4*x := by simp [choice,bits,SAT.writeValues]; omega
    simp only [cost,List.length_cons,List.map_cons,List.sum_cons,List.flatMap_cons,bits_append,List.length_append,len] at ih ⊢
    omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueChoiceWriter
