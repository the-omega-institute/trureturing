/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignedHeaderScan
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignedHeaderScan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reverse the emitted edge buffer onto the output register and count each pair of unary field terminators as a single edge. Prove exact time on arbitrary bit strings. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedPayloadMachine

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedHeaderScan
open Complexity StackProgram
open KleinOctantSATDirectoryRowFrame (bank)
open KleinOctantSATAxisCycleWriter (unary)
open KleinOctantSATFormulaGraphWords (edgeBits)
open StackMachine (set)
set_option autoImplicit false

def scan : Program 12 (Bool × Fin 5) where
  start := (false,0)
  code q := match q with
    | (p,0) => .pop 1 (p,4) (p,1) (p,2)
    | (p,1) => .push 0 false (if p then (false,3) else (true,0))
    | (p,2) => .push 0 true (p,0)
    | (_,3) => .push 5 true (false,0)
    | (_,_) => .halt true
def encoding := Encoding.bool.prod (Encoding.fin 4)

private def pairs (xs : Word) (p : Bool) := (xs.count false+p.toNat)/2

private theorem walk (xs dst src : Word) (x v n : ℕ) (p : Bool) :
    Exec scan (p,0) (bank dst xs [] src x v n 0 0) (2*xs.length+pairs xs p+2)
      (true,bank (xs.reverse++dst) [] [] src x v (n+pairs xs p) 0 0) := by
  induction xs generalizing p n dst with
  | nil =>
    let r := bank dst [] [] src x v n 0 0
    have same : set r 1 []=r := by funext i; fin_cases i <;> rfl
    have pop : step scan (p,0) r=.inr ((p,4),r) := congrArg (fun s => Sum.inr ((p,(4 : Fin 5)),s)) same
    cases p <;> simp [pairs] <;> exact .next pop (.halt rfl)
  | cons b xs ih =>
    let r (w o : Word) (z : ℕ) := bank o w [] src x v z 0 0
    have pop : set (r (b::xs) dst n) 1 xs=r xs dst n := by funext i; fin_cases i <;> rfl
    have push : set (r xs dst n) 0 (b::dst)=r xs (b::dst) n := by funext i; fin_cases i <;> rfl
    have inc : set (r xs (b::dst) n) 5 (true::unary n)=r xs (b::dst) (n+1) := by funext i; fin_cases i <;> rfl
    have step₀ : step scan (p,0) (r (b::xs) dst n)=.inr ((p,if b then 2 else 1),r xs dst n) := by
      cases b <;> exact congrArg (fun s => Sum.inr (_,s)) pop
    have back : (b::xs).reverse++dst=xs.reverse++b::dst := by simp
    rw [back,List.length_cons]
    cases b with
    | true =>
      have eq : pairs (true::xs) p=pairs xs p := by simp [pairs]
      rw [eq,show 2*(xs.length+1)+pairs xs p+2=(2*xs.length+pairs xs p+2)+1+1 by omega]
      exact .next step₀ (.next (congrArg (fun s => Sum.inr ((p,(0 : Fin 5)),s)) push) (ih (true::dst) n p))
    | false =>
      cases p with
      | false =>
        have eq : pairs (false::xs) false=pairs xs true := by simp [pairs]
        rw [eq,show 2*(xs.length+1)+pairs xs true+2=(2*xs.length+pairs xs true+2)+1+1 by omega]
        exact .next step₀ (.next (congrArg (fun s => Sum.inr ((true,(0 : Fin 5)),s)) push) (ih (false::dst) n true))
      | true =>
        have eq : pairs (false::xs) true=pairs xs false+1 := by simp [pairs]; omega
        rw [eq,show 2*(xs.length+1)+(pairs xs false+1)+2=(2*xs.length+pairs xs false+2)+1+1+1 by omega,
          show n+(pairs xs false+1)=n+1+pairs xs false by omega]
        exact .next step₀ (.next (congrArg (fun s => Sum.inr ((false,(3 : Fin 5)),s)) push)
          (.next (congrArg (fun s => Sum.inr ((false,(0 : Fin 5)),s)) inc) (ih (false::dst) (n+1) false)))

private theorem terminators (es : List (ℕ × ℕ)) : (es.flatMap edgeBits).count false=2*es.length := by
  have one (n : ℕ) : (SAT.writeNat n).count false=1 := by induction n with
    | zero => rfl
    | succ n ih => simp [SAT.writeNat,ih]
  induction es with
  | nil => rfl
  | cons a es ih => simp [edgeBits,one,ih,Nat.mul_add]; omega

theorem run (es : List (ℕ × ℕ)) (src : Word) (x v : ℕ) : let bits := es.flatMap edgeBits
    Exec scan scan.start (bank [] bits.reverse [] src x v 0 0 0) (2*bits.length+es.length+2)
      (true,bank bits [] [] src x v es.length 0 0) := by
  have h := walk (es.flatMap edgeBits).reverse [] src x v 0 false
  change Exec _ (false,0) _ _ _
  simpa [pairs,terminators] using h

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedHeaderScan
