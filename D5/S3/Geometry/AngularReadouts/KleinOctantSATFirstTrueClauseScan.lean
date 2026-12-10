/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueClauseScan
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueClauseScan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scan the literal prefix of one clause and then its addressed occurrence. An earlier literal satisfied by the queried variable or a false addressed literal of that variable gives exactly a conflict. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueLiteralProbe

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueClauseScan
open Complexity StackProgram StackControl KleinOctantSATFirstTrueLiteralProbe
open StackMachine (Registers set)
set_option autoImplicit false

abbrev fields := SAT.writeValues SAT.encodeLiteral
def conflict (v : ℕ) (p : Bool) (pre : SAT.Clause) (l : SAT.Literal) :=
  (⟨v,p⟩ : SAT.Literal) ∈ pre ∨ l = ⟨v,!p⟩
instance (v : ℕ) (p : Bool) (pre : SAT.Clause) (l : SAT.Literal) : Decidable (conflict v p pre l) := by
  unfold conflict
  infer_instance

def earlier (p : Bool) := choose (probe p) (stop 3 false) (stop 3 true)
def prefixLoop (p : Bool) := whileCounter 2 (earlier p)
def scan (p : Bool) := choose (prefixLoop p) (widenLeft (probe (!p))) (widenRight (stop 3 true))

private theorem loop_start (p : Bool) : (prefixLoop p).start = .inl false := rfl
private theorem scan_start (p : Bool) : (scan p).start = .inl (prefixLoop p).start := rfl

private theorem earlier_run (v n : ℕ) (p : Bool) (l : SAT.Literal) (tail : Word) : ∃ t,
    t ≤ 5*l.var+6 ∧ Exec (earlier p) (earlier p).start (bank (SAT.encodeLiteral l ++ tail) v n 0) t
      (decide (l ≠ ⟨v,p⟩),bank tail v n 0) := by
  obtain ⟨t,ht,run⟩ := literal_run p v n l tail
  by_cases eq : l=⟨v,p⟩
  · rw [decide_eq_true eq] at run
    rw [decide_eq_false (not_not_intro eq)]
    exact ⟨t+1,by omega,exec_choose _ _ _ run (exec_stop 3 false _)⟩
  · rw [decide_eq_false eq] at run
    rw [decide_eq_true eq]
    exact ⟨t+1,by omega,exec_choose _ _ _ run (exec_stop 3 true _)⟩

private theorem prefix_run (v : ℕ) (p : Bool) (pre : SAT.Clause) (tail : Word) : ∃ t out,
    t ≤ 6*(fields pre).length+2 ∧
    Exec (prefixLoop p) (prefixLoop p).start (bank (fields pre ++ tail) v pre.length 0) t
      (decide ((⟨v,p⟩ : SAT.Literal) ∉ pre),out) ∧
    ((⟨v,p⟩ : SAT.Literal) ∉ pre → out = bank tail v 0 0) := by
  induction pre with
  | nil => exact ⟨2,_,by decide,exec_whileCounter_done 2 (earlier p) _ rfl,fun _ => rfl⟩
  | cons l ls ih =>
    let rest := fields ls ++ tail
    obtain ⟨u,ub,hr⟩ := earlier_run v ls.length p l rest
    have pop : bank (SAT.encodeLiteral l ++ rest) v (ls.length+1) 0 2 = true :: unary ls.length := rfl
    have body : Exec (earlier p) (earlier p).start
        (set (bank (SAT.encodeLiteral l ++ rest) v (ls.length+1) 0) 2 (unary ls.length)) u
        (decide (l ≠ ⟨v,p⟩),bank rest v ls.length 0) := by rw [put2]; exact hr
    have len : (fields (l::ls)).length = l.var+2+(fields ls).length := by
      simp [fields,SAT.writeValues,SAT.encodeLiteral]; omega
    change ∃ t out, t ≤ _ ∧ Exec _ _ (bank ((SAT.encodeLiteral l ++ fields ls) ++ tail) v (ls.length+1) 0) t _ ∧ _
    rw [List.append_assoc]
    by_cases eq : l=⟨v,p⟩
    · simp only [eq,ne_self_iff_false,decide_false] at body
      have run := exec_whileCounter_failure 2 (earlier p) (eq ▸ pop) body
      subst l
      exact ⟨u+1,_,by omega,by rw [loop_start]; simpa [prefixLoop,rest] using run,by simp⟩
    · rw [decide_eq_true eq] at body
      obtain ⟨t,out,ht,hr,hout⟩ := ih
      have run := exec_whileCounter_next 2 (earlier p) pop body hr
      exact ⟨u+t+1,out,by omega,by rw [loop_start]; simpa [prefixLoop,rest,Ne.symm eq] using run,fun h => hout (fun mem => h (List.mem_cons_of_mem _ mem))⟩

theorem scan_run (v : ℕ) (p : Bool) (pre : SAT.Clause) (l : SAT.Literal) (tail : Word) : ∃ t out,
    t ≤ 6*((fields pre).length+(SAT.encodeLiteral l).length)+3 ∧
    Exec (scan p) (scan p).start (bank (fields pre ++ (SAT.encodeLiteral l ++ tail)) v pre.length 0) t
      (decide (conflict v p pre l),out) := by
  obtain ⟨t,mid,ht,hr,hout⟩ := prefix_run v p pre (SAT.encodeLiteral l ++ tail)
  have len : (SAT.encodeLiteral l).length = l.var+2 := by simp [SAT.encodeLiteral]
  by_cases mem : (⟨v,p⟩ : SAT.Literal) ∈ pre
  · simp only [mem,not_true_eq_false,decide_false] at hr
    have e := exec_choose (prefixLoop p) (widenLeft (probe (!p))) (widenRight (stop 3 true)) hr
      (exec_widenRight (A:=Label) (stop 3 true) (exec_stop ..))
    exact ⟨t+1,mid,by omega,by rw [scan_start]; simpa [conflict,mem,scan] using e⟩
  · rw [hout mem] at hr
    simp only [mem,not_false_eq_true,decide_true] at hr
    obtain ⟨u,hu,last⟩ := literal_run (!p) v 0 l tail
    have e := exec_choose (prefixLoop p) (widenLeft (probe (!p))) (widenRight (stop 3 true)) hr
      (exec_widenLeft (B:=Unit) (probe (!p)) last)
    exact ⟨t+u,_,by omega,by rw [scan_start]; simpa [conflict,mem,scan] using e⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueClauseScan
