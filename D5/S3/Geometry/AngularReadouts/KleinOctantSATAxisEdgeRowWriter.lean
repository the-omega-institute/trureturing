/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisEdgeRowWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisEdgeRowWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One graph edge is parsed from the raw input, emitted with a fresh vertex and tested for admissibility using a disposable vertex budget. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisEdgeGuard

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisEdgeRowWriter
open Complexity StackProgram KleinOctantSATAxisGraphWriter
open KleinOctantSATAxisCycleWriter (unary field fieldEncoding field_run)
open KleinOctantSATAxisEdgeGuard (regs)
open StackMachine (Registers set)
set_option autoImplicit false

/-- Registers 6 and 7 retain the outer row counter and the reusable vertex budget. -/
def state (w out : Word) (k a b v : ℕ) (r : Registers 8) : Registers 8 :=
  ![w,out,[],unary a,unary b,unary k,r 6,r 7,unary v]

def writer := seq (StackParse.readUnary (k:=8) 0 3) (seq (StackParse.readUnary 0 4)
  (seq (field 3) (seq (field 4) (seq (field 5) (seq (push 5 true) KleinOctantSATAxisEdgeGuard.guard)))))

def encoding := StackParse.readUnaryEncoding.sum (StackParse.readUnaryEncoding.sum
  (fieldEncoding.sum (fieldEncoding.sum (fieldEncoding.sum (Encoding.bool.sum KleinOctantSATAxisEdgeGuard.encoding)))))

private theorem take_left (a x y k v : ℕ) (rest out : Word) (r : Registers 8) :
    Exec (StackParse.readUnary (k:=8) 0 3) (.inl false) (state (SAT.writeNat a++rest) out k x y v r)
      (x+2*a+4) (true,state rest out k a y v r) := by
  have e := StackParse.exec_readUnary_encoded (k:=8) 0 3 (by decide) a rest
    (state (SAT.writeNat a++rest) out k x y v r) rfl
  have update : set (set (state (SAT.writeNat a++rest) out k x y v r) 0 rest) 3 (List.replicate a true)=state rest out k a y v r := by
    funext j; fin_cases j <;> rfl
  rw [show ((state (SAT.writeNat a++rest) out k x y v r) 3).length=x from List.length_replicate,update] at e
  exact e

private theorem take_right (b x y k v : ℕ) (rest out : Word) (r : Registers 8) :
    Exec (StackParse.readUnary (k:=8) 0 4) (.inl false) (state (SAT.writeNat b++rest) out k x y v r)
      (y+2*b+4) (true,state rest out k x b v r) := by
  have e := StackParse.exec_readUnary_encoded (k:=8) 0 4 (by decide) b rest
    (state (SAT.writeNat b++rest) out k x y v r) rfl
  have update : set (set (state (SAT.writeNat b++rest) out k x y v r) 0 rest) 4 (List.replicate b true)=state rest out k x b v r := by
    funext j; fin_cases j <;> rfl
  rw [show ((state (SAT.writeNat b++rest) out k x y v r) 4).length=y from List.length_replicate,update] at e
  exact e

private theorem emit (j : Fin 9) (n : ℕ) (w out : Word) (k a b v : ℕ) (r : Registers 8)
    (hj : j≠2) (ho : j≠1) (src : state w out k a b v r j=unary n) :
    Exec (field j) (field j).start (state w out k a b v r) (5*n+6)
      (true,state w ((SAT.writeNat n).reverse++out) k a b v r) := by
  have e := field_run j (state w out k a b v r) n hj ho src rfl
  have update : set (state w out k a b v r) 1 ((SAT.writeNat n).reverse++state w out k a b v r 1) =
      state w ((SAT.writeNat n).reverse++out) k a b v r := by funext q; fin_cases q <;> rfl
  rwa [update] at e

/-- A complete edge pair consumes exactly its two fields, even when the endpoints fail the guard. -/
theorem row_run (a b v k x y : ℕ) (rest out : Word) (r : Registers 8) :
    ∃ t a' b' v', t≤x+y+7*a+7*b+5*k+3*v+30 ∧ a'≤a ∧ b'≤b ∧ v'≤v ∧
      Exec writer writer.start (state (SAT.writeNat a++(SAT.writeNat b++rest)) out k x y v r) t
        (decide (a<v ∧ b<v ∧ a≠b), state rest ((triple a b k).reverse++out) (k+1) a' b' v' r) := by
  let o₁ := (SAT.writeNat a).reverse++out
  let o₂ := (SAT.writeNat b).reverse++o₁
  let o₃ := (SAT.writeNat k).reverse++o₂
  have left := take_left a x y k v (SAT.writeNat b++rest) out r
  have right := take_right b a y k v rest out r
  have f₁ := emit 3 a rest out k a b v r (by decide) (by decide) rfl
  have f₂ := emit 4 b rest o₁ k a b v r (by decide) (by decide) rfl
  have f₃ := emit 5 k rest o₂ k a b v r (by decide) (by decide) rfl
  have incr := exec_push (k:=8) 5 true (state rest o₃ k a b v r)
  have next : set (state rest o₃ k a b v r) 5 (true::state rest o₃ k a b v r 5)=
      state rest o₃ (k+1) a b v r := by funext q; fin_cases q <;> rfl
  rw [next] at incr
  obtain ⟨s,a',b',v',ht,ha,hb,hv,e⟩ := KleinOctantSATAxisEdgeGuard.guard_run v a b false
    (state rest o₃ (k+1) a b v r)
  have readable (i j l : ℕ) : regs i j l (state rest o₃ (k+1) a b v r)=state rest o₃ (k+1) i j l r := by
    funext q; fin_cases q <;> rfl
  rw [readable,readable] at e
  have all := exec_seq _ _ left (exec_seq _ _ right (exec_seq _ _ f₁
    (exec_seq _ _ f₂ (exec_seq _ _ f₃ (exec_seq _ _ incr e)))))
  refine ⟨x+2*a+4+(y+2*b+4+(5*a+6+(5*b+6+(5*k+6+(2+s))))),a',b',v',by omega,ha,hb,hv,?_⟩
  change Exec writer (.inl (.inl false)) _ _ _
  simpa [writer,o₃,o₂,o₁,triple,List.reverse_append,List.append_assoc] using all

/-- Without a first terminator the parser rejects before changing the output or the fresh index. -/
theorem first_truncated (q x y k v : ℕ) (out : Word) (r : Registers 8) :
    Exec writer writer.start (state (unary q) out k x y v r) (x+2*q+4)
      (false,state [] out k q y v r) := by
  have e := StackParse.exec_readUnary_malformed (k:=8) 0 3 (by decide) q
    (state (unary q) out k x y v r) rfl
  have update : set (set (state (unary q) out k x y v r) 0 []) 3 (List.replicate q true)=
      state [] out k q y v r := by funext j; fin_cases j <;> rfl
  rw [show ((state (unary q) out k x y v r) 3).length=x from List.length_replicate,update] at e
  exact exec_seq_failure _ _ e

/-- A truncated second endpoint also leaves the pre-row buffer and index intact. -/
theorem second_truncated (a q x y k v : ℕ) (out : Word) (r : Registers 8) :
    Exec writer writer.start (state (SAT.writeNat a++unary q) out k x y v r)
      (x+2*a+4+(y+2*q+4)) (false,state [] out k a q v r) := by
  have first := take_left a x y k v (unary q) out r
  have e := StackParse.exec_readUnary_malformed (k:=8) 0 4 (by decide) q
    (state (unary q) out k a y v r) rfl
  have update : set (set (state (unary q) out k a y v r) 0 []) 4 (List.replicate q true)=
      state [] out k a q v r := by funext j; fin_cases j <;> rfl
  rw [show ((state (unary q) out k a y v r) 4).length=y from List.length_replicate,update] at e
  exact exec_seq _ _ first (exec_seq_failure _ _ e)

/-- Compilation binds the output and instruction bound to the concrete finite-state machine. -/
theorem compiled_row (a b v k x y : ℕ) (rest out : Word) (r : Registers 8) :
    ∃ t a' b' v', t≤x+y+7*a+7*b+5*k+3*v+30 ∧ a'≤a ∧ b'≤b ∧ v'≤v ∧
      StackMachine.run (compile writer encoding) t
        ⟨encoding.encode writer.start,state (SAT.writeNat a++(SAT.writeNat b++rest)) out k x y v r⟩ =
        some (decide (a<v ∧ b<v ∧ a≠b),state rest ((triple a b k).reverse++out) (k+1) a' b' v' r) := by
  obtain ⟨t,c,d,e,ht,hc,hd,he,h⟩ := row_run a b v k x y rest out r
  exact ⟨t,c,d,e,ht,hc,hd,he,compile_exec encoding h⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisEdgeRowWriter
