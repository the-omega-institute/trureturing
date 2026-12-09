/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantRowProbe
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantRowProbe
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One query on the original paired tape detects a failing local sum or a terminal overflow in any internal, interface, or terminal row of the fixed-width grid. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantRowColumnReader

namespace D5.S3.Geometry.AngularReadouts.KleinOctantRowProbe
set_option autoImplicit false

open Complexity StackTableauEmitter NumExpr
open KleinOctantRowColumnReader KleinOctantRowWindows KleinOctantPinQueries KleinOctantFrameProbe KleinOctantHeaderTags
open KleinOctantBinaryGrid KleinOctantUniformVerifier KleinOctantSynchronousRows KleinOctantThirdsLink
open TernaryCarryWindow TernarySupportTransfer

private def flag {n : ℕ} (passes : Bool) : ClauseProgram n := if passes then .skip else .clause []

private theorem hit_flag {n : ℕ} (passes : Bool) (xs : Word) (env : Env n) :
    (flag passes).emit xs env≠[] ↔ passes=false := by cases passes <;> simp [flag]

def probe {n : ℕ} (m b : NumExpr n) (cells : Fin 3 → NumExpr n) (k : NumExpr n) :=
  readPadded m b cells k fun u =>
  readPadded m b cells (add k (const 1)) fun v =>
  ClauseProgram.ifLe (add k (const 1)) b
    (readPadded m b cells (add k (const 2)) fun z => flag (decide (outgoing u v=required v z)))
    (flag (decide (high v+outgoing u v=0)))

def passes (x : ℕ → Col) (b k : ℕ) := if k<b then transition x k else terminal x b

theorem probe_hit {n : ℕ} (m b : NumExpr n) (cells : Fin 3 → NumExpr n) (k : NumExpr n)
    (a : File) (w : Witness a) (r : Row a.first) (env : Env n) (hm : m.eval env=a.first)
    (hb : b.eval env=a.second) (hc : ∀ j, (cells j).eval env=(cellIndex (lines r j)).val)
    (hk : k.eval env≤a.second) : (probe m b cells k).emit (tags 3 (packet a w)) env≠[] ↔
      ¬ passes (padded (columns a w r)) a.second (k.eval env) := by
  have first := read_padded m b cells k
  have next (d : ℕ) (f : Col → ClauseProgram n) (hd : k.eval env+d<a.second+2) :=
    read_padded m b cells (add k (const d)) f a w r env hm hb hc hd
  rw [probe,first _ a w r env hm hb hc (by omega),next 1 _ (by omega),ClauseProgram.emit]
  change (if k.eval env+1≤b.eval env then _ else _)≠[] ↔ _
  rw [hb]
  by_cases small : k.eval env<a.second
  · rw [ite_eq_left (by omega : k.eval env+1≤a.second),next 2 _ (by omega),hit_flag]
    simpa only [passes,ite_eq_left small,transition,NumExpr.eval] using (decide_eq_false_iff_not (p:=outgoing _ _=required _ _))
  · have last : k.eval env=a.second := by omega
    rw [ite_eq_right (by omega : ¬ k.eval env+1≤a.second),hit_flag]
    simp [passes,terminal,NumExpr.eval,last]

private def level : NumExpr 5 := var 1
private def height : NumExpr 5 := var 3
private def precision : NumExpr 5 := var 2
private def inspectRow (cells : Fin 3 → NumExpr 5) := probe height precision cells (var 0)

private def internal (row : Fin 83) := inspectRow fun j => coordinate level (rows row j).val
private def joinRow := inspectRow ![coordinate level (slack 47).val,
  coordinate (add level (const 1)) (coord 0 2).val, extraCell height false]
private def lastRow := inspectRow ![coordinate height (coord 0 2).val,
  coordinate height (coord 4 2).val, extraCell height true]

def rowFault : ClauseProgram 3 :=
  .forDown (add (var 1) (const 1)) (.forDown (add (var 1) (const 1))
    (.seq (each (List.finRange 83) internal) (.ifLe (add level (const 1)) height joinRow lastRow)))

private def atPosition (a : File) (w : Witness a) (i k : ℕ) :=
  extend k (extend i (envFor (packet a w) a.first a.second))

private theorem phys (a : File) (w : Witness a) (i : Fin (a.first+1)) (k : ℕ) (j : Fin 107) :
    (coordinate level j.val).eval (atPosition a w i.val k)=(cellIndex (physical i j)).val := by
  change 107*i.val+j.val=j.val+107*i.val
  omega

private theorem internal_hit (a : File) (w : Witness a) (i : Fin (a.first+1)) (k : ℕ)
    (hk : k≤a.second) (r : Fin 83) :
    (internal r).emit (tags 3 (packet a w)) (atPosition a w i.val k)≠[] ↔
    ¬passes (padded (columns a w (.inl (i,r)))) a.second k :=
  probe_hit _ _ _ _ a w (.inl (i,r)) _ rfl rfl (fun j => phys a w i k (rows r j)) hk

private theorem join_hit (a : File) (w : Witness a) (i : Fin a.first) (k : ℕ) (hk : k≤a.second) :
    joinRow.emit (tags 3 (packet a w)) (atPosition a w i.val k)≠[] ↔
    ¬passes (padded (columns a w (.inr (.inl i)))) a.second k := by
  apply probe_hit height precision _ (var 0) a w (.inr (.inl i)) (atPosition a w i.val k) rfl rfl _ hk
  intro j
  fin_cases j
  · exact phys a w i.castSucc k _
  · change 107*(i.val+1)+(coord 0 2).val=(coord 0 2).val+107*(i.val+1)
    omega
  · rfl

private theorem last_hit (a : File) (w : Witness a) (k : ℕ) (hk : k≤a.second) :
    lastRow.emit (tags 3 (packet a w)) (atPosition a w a.first k)≠[] ↔
    ¬passes (padded (columns a w (.inr (.inr ())))) a.second k := by
  apply probe_hit height precision _ (var 0) a w (.inr (.inr ())) (atPosition a w a.first k) rfl rfl _ hk
  intro j
  fin_cases j
  · exact phys a w (Fin.last _) k _
  · exact phys a w (Fin.last _) k _
  · rfl

private theorem all_pass {b : ℕ} (z : Fin b → Col) :
    (∀ k≤b, passes (padded z) b k) ↔ windowsAt z := by
  constructor
  · intro ok
    refine ⟨fun k hk => ?_,?_⟩
    · simpa [passes,hk] using ok k (by omega)
    · simpa [passes] using ok b (by omega)
  · rintro ⟨steps,finish⟩ k hk
    by_cases small : k<b
    · simpa [passes,small] using steps k small
    · have eq : k=b := by omega
      simpa [passes,eq] using finish

private theorem fault_iff (a : File) (w : Witness a) : hits rowFault a w ↔
    ∃ r k, k≤a.second ∧ ¬passes (padded (columns a w r)) a.second k := by
  have append_hit (p q : SAT.CNF) : p++q≠[] ↔ p≠[] ∨ q≠[] := by
    cases p <;> simp
  have shape : hits rowFault a w ↔ ∃ i<a.first+1, ∃ k<a.second+1,
      ((∃ r : Fin 83, (internal r).emit (tags 3 (packet a w)) (atPosition a w i k)≠[]) ∨
        (if i+1≤a.first then joinRow.emit (tags 3 (packet a w)) (atPosition a w i k)
          else lastRow.emit (tags 3 (packet a w)) (atPosition a w i k))≠[]) := by
    simp only [hits,rowFault,hit_loop,ClauseProgram.emit_seq,append_hit,hit_each,
      List.mem_finRange,true_and]
    rfl
  rw [shape]
  constructor
  · rintro ⟨i,hi,k,hk,h⟩
    rcases h with ⟨r,err⟩|err
    · exact ⟨.inl (⟨i,hi⟩,r),k,by omega,(internal_hit a w ⟨i,hi⟩ k (by omega) r).1 err⟩
    · by_cases middle : i<a.first
      · rw [ite_eq_left (by omega : i+1≤a.first)] at err
        exact ⟨.inr (.inl ⟨i,middle⟩),k,by omega,(join_hit a w ⟨i,middle⟩ k (by omega)).1 err⟩
      · have endIndex : i=a.first := by omega
        subst i
        rw [ite_eq_right (by omega : ¬a.first+1≤a.first)] at err
        exact ⟨.inr (.inr ()),k,by omega,(last_hit a w k (by omega)).1 err⟩
  · rintro ⟨r,k,hk,fail⟩
    rcases r with ⟨i,r⟩|i|⟨⟩
    · exact ⟨i.val,i.isLt,k,by omega,Or.inl ⟨r,(internal_hit a w i k hk r).2 fail⟩⟩
    · refine ⟨i.val,by have := i.isLt; omega,k,by omega,Or.inr ?_⟩
      rw [ite_eq_left (show i.val+1≤a.first from i.isLt)]
      exact (join_hit a w i k hk).2 fail
    · refine ⟨a.first,by omega,k,by omega,Or.inr ?_⟩
      rw [ite_eq_right (by omega : ¬a.first+1≤a.first)]
      exact (last_hit a w k hk).2 fail

theorem exact (a : File) (w : Witness a) : hits rowFault a w ↔
    ¬rowsMatch lines (den a) w (fun _ => 0) := by
  rw [fault_iff,←all_rows]
  simp only [←all_pass,not_forall,exists_prop]

def rowError (xs : Word) := inspect (fun a w => !rowCheck (den a) w) xs

theorem in_p : InP (fun xs => rowError xs=true) := by
  apply inspect_in_p rowFault
  intro a w
  rw [exact,←rows_exact]
  cases rowCheck (den a) w <;> decide


end D5.S3.Geometry.AngularReadouts.KleinOctantRowProbe
