/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisGraphTransducer
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisGraphTransducer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A polynomial-time binary transducer maps every raw graph file to the exposed face instance, overwriting failed attempts with the fixed uncolourable fallback. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisWriterFinish
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFaceNP

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisGraphTransducer
open Complexity StackProgram
open KleinOctantSATAxisGraphWriter (attempt edges suffix stream stream_eq)
open KleinOctantSATAxisHeaderWriter (initial header)
open KleinOctantSATAxisEdgeSweep (state)
open StackMachine (Registers)
set_option autoImplicit false

private def main := seq (seq KleinOctantSATAxisHeaderWriter.writer KleinOctantSATAxisEdgeSweep.writer)
  KleinOctantSATAxisWriterFinish.writer
private def baseEncoding := KleinOctantSATAxisHeaderWriter.encoding.sum KleinOctantSATAxisEdgeSweep.encoding
private def mainEncoding := baseEncoding.sum KleinOctantSATAxisWriterFinish.encoding

private theorem init_eq (w : Word) : initial w=(fun j => if j=0 then w else []) := by
  funext j; fin_cases j <;> rfl

private theorem register_bound {L : Type} {p : Program 8 L} (enc : Encoding L) (w : Word)
    {t : ℕ} {result : Bool × Registers 8} (h : Exec p p.start (initial w) t result) (j : Fin 9) :
    (result.2 j).length≤w.length+t := by
  have e := compile_exec enc h
  apply StackMachine.run_length_le _ _ _ _ e w.length _ j
  intro q
  simp only [init_eq]
  split <;> simp

private def cap (L : ℕ) := 2000*(L+1)^2

private theorem main_run (w : Word) :
    ∃ t result, t≤cap w.length ∧ Exec main main.start (initial w) t result ∧
      match attempt w with
      | none => result.1=false
      | some bits => result.1=true ∧ result.2 0=bits := by
  cases h₁ : SAT.readNat w with
  | none =>
    obtain ⟨r,h⟩ := KleinOctantSATAxisHeaderWriter.first_truncated w.length
    change Exec _ _ (initial (List.replicate w.length true)) _ _ at h
    rw [← StackParse.readNat_none_eq h₁] at h
    refine ⟨_,_,?_,exec_seq_failure _ _ (exec_seq_failure _ _ h),by simp [attempt,h₁]⟩
    unfold cap; nlinarith
  | some p =>
    obtain ⟨v,s⟩ := p
    have word := SAT.readNat_eq_some h₁
    have len := congrArg List.length word
    simp only [List.length_append,SATBounds.writeNat_length] at len
    cases h₂ : SAT.readNat s with
    | none =>
      obtain ⟨r,h⟩ := KleinOctantSATAxisHeaderWriter.second_truncated v s.length
      change Exec _ _ (initial (SAT.writeNat v++List.replicate s.length true)) _ _ at h
      rw [← StackParse.readNat_none_eq h₂,← word] at h
      refine ⟨_,_,?_,exec_seq_failure _ _ (exec_seq_failure _ _ h),by simp [attempt,h₁,h₂]⟩
      unfold cap; nlinarith
    | some p =>
      obtain ⟨n,rest⟩ := p
      have tail := SAT.readNat_eq_some h₂
      have len' := congrArg List.length tail
      simp only [List.length_append,SATBounds.writeNat_length] at len'
      have L : w.length=(SAT.writeNat v++SAT.writeNat n++rest).length := by rw [word,tail,List.append_assoc]
      have start := KleinOctantSATAxisHeaderWriter.header_run v n rest
      rw [← tail,← word] at start
      obtain ⟨t,⟨ok,rs⟩,ht,loop,sem⟩ := KleinOctantSATAxisEdgeSweep.sweep_run v n (rest.length+3*v+n)
        (3*v) 0 0 0 rest (header v n).reverse (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have tb := ht.trans (KleinOctantSATAxisEdgeSweep.edge_time_in_bits v n rest)
      rw [← L] at tb
      have pre := exec_seq _ _ start loop
      cases he : edges v n (3*v) rest with
      | none =>
        have no : ok=false := by simpa only [he] using sem
        subst ok
        refine ⟨_,_,?_,exec_seq_failure _ _ pre,by simp [attempt,h₁,h₂,he]⟩
        unfold cap; nlinarith
      | some bits =>
        obtain ⟨x,y,z,ret⟩ := (show ∃ x y z, (ok,rs)=(true,state [] (bits.reverse++(header v n).reverse)
          (3*v+n) x y z 0 v) by simpa only [he] using sem)
        cases ret
        let out := bits.reverse++(header v n).reverse
        have bound := register_bound baseEncoding w pre
        have ux : x≤w.length+(62*v+12*n+44+t) := by
          have hx : (List.replicate x true).length≤_ := bound 3
          simpa using hx
        have uy : y≤w.length+(62*v+12*n+44+t) := by
          have hy : (List.replicate y true).length≤_ := bound 4
          simpa using hy
        have uout : out.length≤w.length+(62*v+12*n+44+t) := bound 1
        obtain ⟨r,finish,final⟩ := KleinOctantSATAxisWriterFinish.finish_run v n x y z out
        have suffixBound := KleinOctantSATAxisCycleWriter.suffix_length v n
        have prod := Nat.mul_le_mul (show v≤w.length by omega)
          (show 45*v+6*n+9≤51*w.length+9 by omega)
        refine ⟨_,_,?_,exec_seq _ _ pre finish,?_⟩
        · unfold cap KleinOctantSATAxisCycleWriter.steps
          nlinarith only [ux,uy,uout,tb,suffixBound,prod,len,len',Nat.zero_le rest.length]
        · simp [attempt,h₁,h₂,he,final,out,header,List.append_assoc]

private def replaceOutput (fallback : Word) := seq (StackWords.clear (k:=8) 0) (StackControl.write 0 fallback)

def writer (fallback : Word) := StackControl.choose main
  (StackControl.widenLeft (B:=Sum Bool (StackControl.WriteLabel fallback)) (stop 8 true))
  (StackControl.widenRight (replaceOutput fallback))

def encoding (fallback : Word) := StackControl.chooseEncoding mainEncoding
  (Encoding.unit.sum (Encoding.bool.sum (StackControl.writeEncoding fallback)))

def budget (fallback : Word) (L : ℕ) := 2*cap L+L+2*fallback.length+3

/-- One compiled transducer handles both successful encodings and arbitrarily late rejects. -/
theorem transducer_run (fallback w : Word) :
    ∃ t r, t≤budget fallback w.length ∧
      StackMachine.runInput (compile (writer fallback) (encoding fallback)) t w=some (true,r) ∧
      r 0=(attempt w).getD fallback := by
  obtain ⟨t,⟨ok,rs⟩,ht,e,spec⟩ := main_run w
  have init (t' : ℕ) (r : Registers 8)
      (h : Exec (writer fallback) (writer fallback).start (initial w) t' (true,r)) :
      StackMachine.runInput (compile (writer fallback) (encoding fallback)) t' w=some (true,r) := by
    have h' := compile_exec (encoding fallback) h
    rw [init_eq] at h'
    exact h'
  cases hp : attempt w with
  | none =>
    have no : ok=false := by simpa only [hp] using spec
    subst ok
    have c := StackWords.exec_clear (k:=8) 0 rs
    have put := StackControl.exec_write (k:=8) 0 fallback (StackMachine.set rs 0 [])
    have replace := exec_seq _ _ c put
    have he := StackControl.exec_choose _
      (StackControl.widenLeft (B:=Sum Bool (StackControl.WriteLabel fallback)) (stop 8 true))
      (StackControl.widenRight (replaceOutput fallback)) e (StackControl.exec_widenRight _ replace)
    have hlen := register_bound mainEncoding w e 0
    dsimp only at hlen
    refine ⟨_,_,by unfold budget; omega,init _ _ he,?_⟩
    change fallback++[]=fallback
    exact List.append_nil _
  | some bits =>
    obtain ⟨yes,value⟩ := (show ok=true ∧ rs 0=bits by simpa only [hp] using spec)
    subst ok
    have he := StackControl.exec_choose _
      (StackControl.widenLeft (B:=Sum Bool (StackControl.WriteLabel fallback)) (stop 8 true))
      (StackControl.widenRight (replaceOutput fallback)) e (StackControl.exec_widenLeft _ (exec_stop 8 true rs))
    exact ⟨_,rs,by unfold budget; omega,init _ rs he,value⟩

/-- Polynomial time on the repository's original single-tape word machine. -/
theorem reduce_polytime : PolyTime KleinOctantSATAxisColorReduction.reduce := by
  let fallback := KleinOctantSATAxisTableWords.file (KleinOctantSATAxisColorReduction.compile KleinOctantSATAxisColorReduction.clique)
  have hb : PolynomialBound (budget fallback) :=
    ((((PolynomialBound.constant 2).mul (PolynomialBound.power 2000 2)).add PolynomialBound.identity).add
      (PolynomialBound.constant (2*fallback.length))).add (PolynomialBound.constant 3)
  apply StackCompile.polyTime_of_stack (compile (writer fallback) (encoding fallback)) (budget fallback) hb
  intro w
  obtain ⟨t,r,ht,h,out⟩ := transducer_run fallback w
  exact ⟨t,r,ht,h,out.trans (stream_eq w)⟩

/-- The source language is the raw binary graph-three-colouring language, including invalid files. -/
theorem graph_to_faces : PolyRed KleinOctantSATAxisColorReduction.Source KleinOctantSATAxisFaceNP.faces := by
  refine ⟨KleinOctantSATAxisColorReduction.reduce,reduce_polytime,fun w => ?_⟩
  rw [KleinOctantSATAxisFaceNP.witness_iff,KleinOctantSATAxisColorReduction.word_reduction]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisGraphTransducer
