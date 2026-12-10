/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisHeaderWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisHeaderWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Parse both raw graph counts, form the first private vertex and write both target header fields with linear counted stack instructions. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisEdgeSweep
import D5.S0.Computability.BinaryMachine.StackTableauArithmetic

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisHeaderWriter
open Complexity StackProgram StackTableauArithmetic
open KleinOctantSATAxisCycleWriter (unary)
open KleinOctantSATAxisEdgeSweep (state)
open StackMachine (Registers set)
set_option autoImplicit false

def header (v n : ℕ) := SAT.writeNat (n+6*v)++SAT.writeNat (n+3*v)

private def addV := addLength (k:=8) 7 5 2
private def tripleV := seq addV (seq addV addV)
private def addRows := addLength (k:=8) 6 1 2
private def addPrivate := addLength (k:=8) 5 1 2
private def counts := seq addRows (seq addPrivate (push 1 false))
private def emit := seq addPrivate (seq counts counts)

def writer := seq (StackParse.readUnary (k:=8) 0 7) (seq (StackParse.readUnary 0 6) (seq tripleV emit))
private def countsEncoding := addEncoding.sum (addEncoding.sum Encoding.bool)
def encoding := StackParse.readUnaryEncoding.sum (StackParse.readUnaryEncoding.sum
  ((addEncoding.sum (addEncoding.sum addEncoding)).sum (addEncoding.sum (countsEncoding.sum countsEncoding))))

def initial (w : Word) : Registers 8 := state w [] 0 0 0 0 0 0

private theorem add_v (w out : Word) (k n v : ℕ) :
    Exec addV addV.start (state w out k 0 0 0 n v) (5*v+4) (true,state w out (v+k) 0 0 0 n v) := by
  have e := exec_add (k:=8) 7 5 2 (by decide) (by decide) (by decide) (state w out k 0 0 0 n v) rfl v k rfl rfl
  have update : set (state w out k 0 0 0 n v) 5 (List.replicate (v+k) true)=state w out (v+k) 0 0 0 n v := by
    funext j; fin_cases j <;> rfl
  rw [update] at e
  exact e

private theorem triple_run (w out : Word) (n v : ℕ) :
    Exec tripleV tripleV.start (state w out 0 0 0 0 n v) (15*v+12) (true,state w out (3*v) 0 0 0 n v) := by
  have e := exec_seq _ _ (add_v w out 0 n v)
    (exec_seq _ _ (add_v w out (v+0) n v) (add_v w out (v+(v+0)) n v))
  rw [show v+(v+(v+0))=3*v by omega,show 5*v+4+(5*v+4+(5*v+4))=15*v+12 by omega] at e
  exact e

private theorem add_buf (j : Fin 9) (d : ℕ) (w out : Word) (k n v : ℕ) (h₁ : j≠1) (h₂ : j≠2)
    (src : state w out k 0 0 0 n v j=unary d) :
    Exec (addLength j 1 2) (.inl 0) (state w out k 0 0 0 n v) (5*d+4)
      (true,state w (unary d++out) k 0 0 0 n v) := by
  have e := exec_addLength j 1 2 h₁ h₂ (by decide) (state w out k 0 0 0 n v) rfl
  rw [src,show (unary d).length=d from List.length_replicate] at e
  have update : set (state w out k 0 0 0 n v) 1 (List.replicate d true++state w out k 0 0 0 n v 1)=
      state w (unary d++out) k 0 0 0 n v := by funext q; fin_cases q <;> rfl
  rwa [update] at e

private theorem put_counts (w out : Word) (k n v : ℕ) :
    Exec counts counts.start (state w out k 0 0 0 n v) (5*n+5*k+10)
      (true,state w ((SAT.writeNat (n+k)).reverse++out) k 0 0 0 n v) := by
  let o := unary k++(unary n++out)
  have e₁ := add_buf 6 n w out k n v (by decide) (by decide) rfl
  have e₂ := add_buf 5 k w (unary n++out) k n v (by decide) (by decide) rfl
  have e₃ := exec_push (k:=8) 1 false (state w o k 0 0 0 n v)
  have bits : false::o=(SAT.writeNat (n+k)).reverse++out := by
    simp only [o,unary,StackParse.writeNat_eq,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.reverse_replicate,List.cons_append]
    rw [← List.append_assoc,← List.replicate_add,Nat.add_comm k n]
  have update : set (state w o k 0 0 0 n v) 1 (false::state w o k 0 0 0 n v 1)=
      state w (false::o) k 0 0 0 n v := by funext q; fin_cases q <;> rfl
  rw [update,bits] at e₃
  have e := exec_seq _ _ e₁ (exec_seq _ _ e₂ e₃)
  rw [show 5*n+4+(5*k+4+2)=5*n+5*k+10 by omega] at e
  exact e

private theorem emit_run (w : Word) (n v : ℕ) :
    Exec emit emit.start (state w [] (3*v) 0 0 0 n v) (45*v+10*n+24)
      (true,state w (header v n).reverse (3*v) 0 0 0 n v) := by
  let k := 3*v
  have p := add_buf 5 k w [] k n v (by decide) (by decide) rfl
  have q := put_counts w (unary k++[]) k n v
  have u := put_counts w ((SAT.writeNat (n+k)).reverse++(unary k++[])) k n v
  have e := exec_seq _ _ p (exec_seq _ _ q u)
  have bits : (SAT.writeNat (n+k)).reverse++((SAT.writeNat (n+k)).reverse++(unary k++[])) =
      (header v n).reverse := by
    simp only [header,List.reverse_append,List.append_nil]
    congr 1
    simp only [StackParse.writeNat_eq,List.reverse_append,List.reverse_replicate,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,unary]
    rw [← List.replicate_add,show n+k+k=n+6*v by dsimp [k]; omega]
  rw [bits,show 5*k+4+(5*n+5*k+10+(5*n+5*k+10))=45*v+10*n+24 by dsimp [k]; omega] at e
  exact e

/-- Reading the two terminated counts, preparing the first private index and emitting the header. -/
theorem header_run (v n : ℕ) (w : Word) :
    Exec writer writer.start (initial (SAT.writeNat v++(SAT.writeNat n++w))) (62*v+12*n+44)
      (true,state w (header v n).reverse (3*v) 0 0 0 n v) := by
  let i := initial (SAT.writeNat v++(SAT.writeNat n++w))
  have a := StackParse.exec_readUnary_encoded (k:=8) 0 7 (by decide) v (SAT.writeNat n++w) i rfl
  have a' : set (set i 0 (SAT.writeNat n++w)) 7 (List.replicate v true)=
      state (SAT.writeNat n++w) [] 0 0 0 0 0 v := by funext j; fin_cases j <;> rfl
  rw [a',show (i 7).length=0 by rfl] at a
  let s := state (SAT.writeNat n++w) [] 0 0 0 0 0 v
  have b := StackParse.exec_readUnary_encoded (k:=8) 0 6 (by decide) n w s rfl
  have b' : set (set s 0 w) 6 (List.replicate n true)=state w [] 0 0 0 0 n v := by funext j; fin_cases j <;> rfl
  rw [b',show (s 6).length=0 by rfl] at b
  have e := exec_seq _ _ a (exec_seq _ _ b (exec_seq _ _ (triple_run w [] n v) (emit_run w n v)))
  rw [show 0+2*v+4+(0+2*n+4+(15*v+12+(45*v+10*n+24)))=62*v+12*n+44 by omega] at e
  exact e

theorem first_truncated (q : ℕ) : ∃ r, Exec writer writer.start (initial (unary q)) (2*q+4) (false,r) := by
  have e := StackParse.exec_readUnary_malformed (k:=8) 0 7 (by decide) q (initial (unary q)) rfl
  rw [show ((initial (unary q)) 7).length=0 by rfl,Nat.zero_add] at e
  exact ⟨_, exec_seq_failure _ _ e⟩

theorem second_truncated (v q : ℕ) :
    ∃ r, Exec writer writer.start (initial (SAT.writeNat v++unary q)) (2*v+2*q+8) (false,r) := by
  let i := initial (SAT.writeNat v++unary q)
  let s := set (set i 0 (unary q)) 7 (unary v)
  have a := StackParse.exec_readUnary_encoded (k:=8) 0 7 (by decide) v (unary q) i rfl
  have b := StackParse.exec_readUnary_malformed (k:=8) 0 6 (by decide) q s rfl
  rw [show (i 7).length=0 by rfl,Nat.zero_add] at a
  rw [show (s 6).length=0 by rfl,Nat.zero_add] at b
  rw [show 2*v+2*q+8=(2*v+4)+(2*q+4) by omega]
  exact ⟨_,exec_seq _ _ a (exec_seq_failure _ _ b)⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisHeaderWriter
