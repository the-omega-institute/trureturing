/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueRecordReader
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueRecordReader
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scan pairs of terminated unary fields until the occurrence counter is exhausted. Copy the two fields at the selected ordinal into the query buffer, charging every read and write. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueDirectoryLookup

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRecordReader
open Complexity StackProgram
open KleinOctantSATFirstTrueAddressFields (record)
open KleinOctantSATFirstTrueAddressSweep (pack)
open KleinOctantSATAxisCycleWriter (unary)
open StackMachine (Registers set)
set_option autoImplicit false

def bank (w buf : Word) (n : ℕ) : Registers 2 := ![w,buf,unary n]
theorem put0 (w buf t : Word) (n : ℕ) : set (bank w buf n) 0 t = bank t buf n := by
  funext i; fin_cases i <;> rfl
theorem put1 (w buf t : Word) (n : ℕ) : set (bank w buf n) 1 t = bank w t n := by
  funext i; fin_cases i <;> rfl
theorem put2 (w buf : Word) (n k : ℕ) : set (bank w buf n) 2 (unary k) = bank w buf k := by
  funext i; fin_cases i <;> rfl

/-- In copying mode, include the terminating zero in the reverse buffer. -/
def field (keep : Bool) : Program 2 (Fin 5) where
  start := 0
  code q := if q=0 then .pop 0 4 (if keep then 2 else 3) (if keep then 1 else 0)
    else if q=1 then .push 1 true 0 else if q=2 then .push 1 false 3 else .halt (decide (q=3))

private theorem skip_run (n : ℕ) (tail buf : Word) (k : ℕ) : Exec (field false) 0
    (bank (SAT.writeNat n ++ tail) buf k) (n+2) (true,bank tail buf k) := by
  induction n with
  | zero => exact .next (congrArg (fun r => Sum.inr ((3 : Fin 5),r)) (put0 ..)) (.halt rfl)
  | succ n ih => exact .next (congrArg (fun r => Sum.inr ((0 : Fin 5),r)) (put0 ..)) ih

theorem copy_run (n : ℕ) (tail buf : Word) (k : ℕ) : Exec (field true) 0
    (bank (SAT.writeNat n ++ tail) buf k) (2*n+3)
    (true,bank tail ((SAT.writeNat n).reverse++buf) k) := by
  induction n generalizing buf with
  | zero =>
    exact .next (congrArg (fun r => Sum.inr ((2 : Fin 5),r)) (put0 ..))
      (.next (congrArg (fun r => Sum.inr ((3 : Fin 5),r)) (put1 ..)) (.halt rfl))
  | succ n ih =>
    let w := SAT.writeNat n ++ tail
    have pop : step (field true) 0 (bank (true::w) buf k) = .inr (1,bank w buf k) :=
      congrArg (fun r => Sum.inr ((1 : Fin 5),r)) (put0 ..)
    have push : step (field true) 1 (bank w buf k) = .inr (0,bank w (true::buf) k) :=
      congrArg (fun r => Sum.inr ((0 : Fin 5),r)) (put1 ..)
    have e := Exec.next pop (.next push (ih (true::buf)))
    simpa only [w,SAT.writeNat,List.cons_append,List.reverse_cons,List.append_assoc,List.cons_append,
      List.nil_append,Nat.mul_succ,Nat.add_assoc] using e

private def skipPair := seq (field false) (field false)
private def skip := whileCounter (k:=2) 2 skipPair
def select := seq skip (seq (field true) (field true))
def encoding := (Encoding.bool.sum ((Encoding.fin 4).sum (Encoding.fin 4))).sum
  ((Encoding.fin 4).sum (Encoding.fin 4))

private theorem skip_rows (pre : List (ℕ × ℕ)) (tail buf : Word) :
    ∃ t ≤ 3*(pack pre).length+2, Exec skip skip.start (bank (pack pre ++ tail) buf pre.length) t
      (true,bank tail buf 0) := by
  induction pre with
  | nil => exact ⟨2,by simp [pack],exec_whileCounter_done 2 skipPair _ rfl⟩
  | cons p ps ih =>
    obtain ⟨t,ht,h⟩ := ih
    let w := pack ps ++ tail
    let second := SAT.writeNat p.2 ++ w
    let s := bank (SAT.writeNat p.1 ++ second) buf (ps.length+1)
    have pop : set s 2 (unary ps.length) = bank (SAT.writeNat p.1 ++ second) buf ps.length := put2 ..
    have bits := exec_seq _ _ (skip_run p.1 second buf ps.length) (skip_run p.2 w buf ps.length)
    have e := exec_whileCounter_next 2 skipPair (show s 2=true::unary ps.length from rfl)
      (by rw [pop]; exact bits) h
    refine ⟨p.1+2+(p.2+2)+t+1,?_,?_⟩
    · simp only [pack,List.flatMap_cons,record,List.length_append,SATBounds.writeNat_length] at ht ⊢
      omega
    · change Exec (whileCounter 2 skipPair) (.inl false) _ _ _
      simpa only [s,second,w,pack,List.flatMap_cons,record,List.append_assoc,List.length_cons] using e

theorem select_run (xs : List (ℕ × ℕ)) (i : ℕ) (a : ℕ × ℕ) (hit : xs[i]?=some a) (buf : Word) :
    ∃ t rest, t ≤ 3*(pack xs).length+4 ∧ Exec select select.start (bank (pack xs) buf i) t
      (true,bank rest ((record a.1 a.2).reverse++buf) 0) := by
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp hit
  let pre := xs.take i
  let rest := pack (xs.drop (i+1))
  have split : xs.take i ++ a :: xs.drop (i+1) = xs := by
    rw [←eq,←List.drop_eq_getElem_cons hi,List.take_append_drop]
  have raw := congrArg pack split
  change pack (pre ++ a :: _) = pack xs at raw
  simp only [pack,List.flatMap_append,List.flatMap_cons] at raw
  change pack pre ++ (record a.1 a.2 ++ rest) = pack xs at raw
  have plen : pre.length=i := by simp [pre,Nat.min_eq_left hi.le]
  obtain ⟨t,ht,hs⟩ := skip_rows pre (record a.1 a.2 ++ rest) buf
  rw [raw,plen] at hs
  have copy := exec_seq _ _ (copy_run a.1 (SAT.writeNat a.2++rest) buf 0)
    (copy_run a.2 rest ((SAT.writeNat a.1).reverse++buf) 0)
  have hc : Exec (seq (field true) (field true)) (.inl 0) (bank (record a.1 a.2++rest) buf 0) (2*a.1+3+(2*a.2+3))
      (true,bank rest ((record a.1 a.2).reverse++buf) 0) := by
    simpa only [record,List.append_assoc,List.reverse_append] using copy
  have final := exec_seq _ _ hs hc
  refine ⟨t+(2*a.1+3+(2*a.2+3)),rest,?_,?_⟩
  · have sz := congrArg List.length raw
    simp only [List.length_append,record,SATBounds.writeNat_length] at sz
    omega
  · change Exec (seq skip _) (.inl skip.start) _ _ _
    exact final

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRecordReader
