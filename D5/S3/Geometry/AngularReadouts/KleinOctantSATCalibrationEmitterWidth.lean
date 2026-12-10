/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCalibrationEmitterWidth
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCalibrationEmitterWidth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each fixed clause program emits clauses of bounded width. The calibration clause grows with the verifier input, so a uniform writer for this literal encoding must also construct variable-length clauses. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATVerifierMajorityFile
import D5.S0.Computability.BinaryMachine.StackTableauEmitter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationEmitterWidth
open Complexity StackTableauEmitter
open KleinOctantSATMajorityCalibration (formula suffix)
open KleinOctantSATParsimoniousVerifier (steps width source)
open KleinOctantSATVerifierMajorityFile (atomCount word)
set_option autoImplicit false

/-- Loops can repeat a clause instruction but each literal list in the syntax is fixed. -/
def maxWidth {n : ℕ} : ClauseProgram n → ℕ
  | .clause ls => ls.length
  | .seq p q | .ifLe _ _ p q => max (maxWidth p) (maxWidth q)
  | .forDown _ p => maxWidth p
  | .ifInput _ p q r => max (maxWidth p) (max (maxWidth q) (maxWidth r))

theorem emitted_width {n : ℕ} (p : ClauseProgram n) (x : Word) (env : Env n)
    (c : SAT.Clause) (occurs : c ∈ p.emit x env) : c.length ≤ maxWidth p := by
  induction p with
  | clause ls =>
    simp only [ClauseProgram.emit_clause,List.mem_singleton] at occurs
    simp [occurs,maxWidth]
  | seq p q ihp ihq =>
    rcases List.mem_append.mp occurs with hp | hq
    · exact (ihp env hp).trans (Nat.le_max_left ..)
    · exact (ihq env hq).trans (Nat.le_max_right ..)
  | forDown bound p ih =>
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp occurs
    exact ih (extend i env) hi
  | ifLe a b p q ihp ihq =>
    simp only [ClauseProgram.emit] at occurs
    split at occurs
    · exact (ihp env occurs).trans (Nat.le_max_left ..)
    · exact (ihq env occurs).trans (Nat.le_max_right ..)
  | ifInput i p q r ihp ihq ihr =>
    simp only [ClauseProgram.emit] at occurs
    split at occurs
    · exact (ihp env occurs).trans (Nat.le_max_left ..)
    · exact (ihq env occurs).trans ((Nat.le_max_left ..).trans (Nat.le_max_right ..))
    · exact (ihr env occurs).trans ((Nat.le_max_right ..).trans (Nat.le_max_right ..))

theorem width_needed {n : ℕ} (p : ClauseProgram n) (x : Word) (env : Env n)
    (f : SAT.CNF) (k h : ℕ) (same : p.emit x env = formula f k h) : h+2 ≤ maxWidth p := by
  have occurs : (⟨0,false⟩::⟨1,false⟩::suffix k h)∈p.emit x env := by simp [same,formula]
  have bound := emitted_width p x env _ occurs
  simp only [suffix,List.length_cons,List.length_map,List.length_range] at bound
  omega

private theorem snoc_bits (c : SAT.Clause) (l : SAT.Literal) :
    (SAT.encodeClause (c++[l])).length=(SAT.encodeClause c).length+l.var+3 := by
  induction c with
  | nil => simp [SATBounds.encodeClause_cons_length]; omega
  | cons a c ih =>
    simp only [List.cons_append,SATBounds.encodeClause_cons_length,ih]
    omega

/-- Exact bit cost of the extra suffix in the unary-index CNF format, relative to the two-bit selector. -/
theorem calibration_bits (f : SAT.CNF) (k h : ℕ) :
    2*(SAT.encode (formula f k h)).length+h =
      2*(SAT.encode (KleinOctantSATMajoritySelector.formula f)).length+h*(2*k+10+h) := by
  induction h with
  | zero => simp [formula,suffix,KleinOctantSATMajoritySelector.formula]
  | succ h ih =>
    let z : SAT.Literal := ⟨k+h+2,true⟩
    have ext : suffix k (h+1)=suffix k h++[z] := by simp [suffix,List.range_succ,z]
    have size := snoc_bits (⟨0,false⟩::⟨1,false⟩::suffix k h) z
    rw [show (⟨0,false⟩::⟨1,false⟩::suffix k h)++[z]=⟨0,false⟩::⟨1,false⟩::suffix k (h+1) by rw [ext]; rfl] at size
    simp only [formula,SATBounds.encode_cons_length] at ih ⊢
    change _ = _+(k+h+2)+3 at size
    rw [size]
    nlinarith

/-- Even with input-dependent coin length, no fixed clause program emits this exact word for all inputs. -/
theorem no_exact_program (M : Machine) (c e : ℕ) (coins : Word → ℕ) (p : ClauseProgram 1) :
    ∃ x : Word, SAT.encode (p.emit x (fun _ => x.length)) ≠ word M c e x (coins x) := by
  let x : Word := List.replicate (maxWidth p) false
  let k := coins x
  have len : x.length=maxWidth p := by simp [x]
  have h₁ : 2*width c e x k+1≤(steps c e x k+1)*(2*width c e x k+1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : (steps c e x k+1)*(2*width c e x k+1)≤atomCount M c e x k :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hw : width c e x k=2*x.length+1+k+2*steps c e x k+1 := by simp [width]
  refine ⟨x,fun eq => ?_⟩
  have same := congrArg SAT.decode eq
  simp only [word,SAT.decode_encode,Option.some.injEq] at same
  have cap := width_needed p x (fun _ => x.length) (source M c e x k) k (atomCount M c e x k-k) same
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationEmitterWidth
