/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueMarkerLayout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueMarkerLayout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Identify the compiled marker pass with the exact ordered suffix of the signed source file. Its cost counts unary endpoint output and the complete encoded input, including empty clauses. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMarkerSweep

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMarkerLayout
open Complexity StackProgram
open SAT (CNF encode encodeClause writeValues)
open KleinOctantSATFirstTrueMarkerCells (choiceRows pairRows choiceTime)
open KleinOctantSATFirstTrueMarkerSweep (payload occurrences ticks scanTime writer encoding)
open KleinOctantSATFirstTrueNumberedGraph (originalCount markerRows)
open KleinOctantSATFirstTrueVertexNumbers (nameList)
open KleinOctantSATFirstTrueEdgeEnumeration (focuses)
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATFormulaGraphWords (edgeBits)
set_option autoImplicit false

private theorem variableRows (x p d : ℕ) : choiceRows x p d=
    (List.range (2*d)).map (fun t => (x+t,p+t/2)) := by
  induction d generalizing x p with
  | zero => simp [choiceRows]
  | succ d ih =>
    rw [show 2*(d+1)=2+2*d by omega,List.range_add,List.map_append,List.map_map,choiceRows,ih]
    apply congrArg₂ List.append
    · simp [pairRows,show List.range 2=[0,1] by decide]
    · apply List.map_congr_left
      intro t _
      change (x+2+t,p+1+t/2)=(x+(2+t),p+(2+t)/2)
      congr 1 <;> omega

private theorem clauseRows (x p n : ℕ) : KleinOctantSATFirstTrueMarkerClause.rows x p n=
    (List.range n).map (fun t => (x+t,p)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [KleinOctantSATFirstTrueMarkerClause.rows,ih,List.range_succ_eq_map]
    simp [List.map_map,Function.comp_def,Nat.add_assoc,Nat.add_comm 1]

private def ids (r : ℕ) (f : CNF) := (focuses r f).map Prod.fst
private theorem ids_cons (r : ℕ) (c : SAT.Clause) (f : CNF) :
    ids r (c::f)=List.replicate c.length r++ids (r+1) f := by
  simp [ids,focuses,List.map_map,Function.comp_def]

private theorem literalRows (x base r : ℕ) (f : CNF) : occurrences x (base+r) f=
    (List.range f.flatten.length).map (fun t => (x+t,base+(ids r f)[t]?.getD 0)) := by
  induction f generalizing x r with
  | nil => rfl
  | cons c f ih =>
    rw [occurrences,clauseRows,show base+r+1=base+(r+1) by omega,ih,List.flatten_cons,List.length_append,
      List.range_add,List.map_append,List.map_map,ids_cons]
    apply congrArg₂ List.append
    · apply List.map_congr_left
      intro i hi
      have h := List.mem_range.mp hi
      simp [List.getElem?_append_left (by simpa using h : i<(List.replicate c.length r).length),h]
    · apply List.map_congr_left
      intro i _
      simp [List.getElem?_append_right,Nat.add_assoc]

theorem ordered (f : CNF) : payload (nameList f).length (originalCount f) f=markerRows f := by
  let d := (nameList f).length
  let w := originalCount f
  have occ := literalRows (2*d) (w+d) 0 f
  simp only [Nat.add_zero] at occ
  rw [payload,variableRows,occ]
  change _=(List.range (2*d+f.flatten.length)).map (fun i => (i,w+(if i<2*d then i/2 else d+(ids 0 f)[i-2*d]?.getD 0)))
  rw [List.range_add,List.map_append,List.map_map]
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro i hi
    simp [d,w,List.mem_range.mp hi]
  · apply List.map_congr_left
    intro i _
    simp [Nat.not_lt_of_ge (Nat.le_add_right ..),Nat.add_assoc]

theorem compiled_run (f : CNF) (tail out : Word) (saved : ℕ) : let d := (nameList f).length; let w := originalCount f
    StackMachine.run (compile writer encoding) (ticks d w f)
      ⟨encoding.encode writer.start,state (encode f++tail) out 0 w 0 d 0 saved⟩ =
      some (true,state tail (((markerRows f).flatMap edgeBits).reverse++out) (2*d+f.flatten.length) (w+d+f.length) 0 0 0 saved) := by
  simpa only [ordered] using compile_exec encoding (KleinOctantSATFirstTrueMarkerSweep.run f (nameList f).length (originalCount f) saved tail out)

private theorem choice_length (x p d : ℕ) : ((choiceRows x p d).flatMap edgeBits).length=
    d*(2*x+2*p+2)+3*d^2 := by
  induction d generalizing x p with
  | zero => simp [choiceRows]
  | succ d ih =>
    simp [choiceRows,pairRows,edgeBits,ih]
    ring

theorem exact_time (f : CNF) (d w : ℕ) : let D := ((payload d w f).flatMap edgeBits).length
    ticks d w f=5*D+3*(encode f).length+13*d+7*f.flatten.length+5*f.length+5 := by
  simp only [ticks,payload,List.flatMap_append,List.length_append,choice_length,choiceTime,scanTime,encode,
    SAT.writeList,SATBounds.writeNat_length]
  ring

theorem source_bound (f : CNF) : let L := (encode f).length
    ticks (nameList f).length (originalCount f) f≤150*(L+1)^2 := by
  let L := (encode f).length
  let d := (nameList f).length
  let w := originalCount f
  let T := KleinOctantSATFirstTrueSignedTable.table f
  have hT : T.vertices≤4*L := (KleinOctantSATFirstTrueSignedTable.bounds f).1
  have dn : d≤L := (List.length_filter_le ..).trans_eq List.length_range
  have counts := KleinOctantSATClauseQuotaReduction.counts f
  rw [KleinOctantSATFirstTrueVertexNumbers.flatten_count] at counts
  change f.length+f.flatten.length≤L at counts
  have wn : w≤3*L := by change 2*d+f.flatten.length≤_; omega
  have fit (e : ℕ × ℕ) (he : e∈markerRows f) : e.1<T.vertices ∧ e.2<T.vertices := by
    have mem : e∈KleinOctantSATFirstTrueNumberedGraph.rows f := List.mem_append_right _ he
    rw [KleinOctantSATFirstTrueNumberedGraph.row_list] at mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact ⟨(T.atIndex i 0).isLt,(T.atIndex i 1).isLt⟩
  have bitBound (rs : List (ℕ × ℕ)) (h : ∀ e∈rs, e.1<T.vertices ∧ e.2<T.vertices) :
      (rs.flatMap edgeBits).length≤rs.length*(8*L+2) := by
    induction rs with
    | nil => simp
    | cons e rs ih =>
      obtain ⟨ha,hb⟩ := h e (List.mem_cons_self ..)
      have rest := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      simp [edgeBits,Nat.add_mul] at *
      omega
  have bytes := bitBound _ fit
  rw [show (markerRows f).length=w by simp [markerRows,w]] at bytes
  have bound := bytes.trans (Nat.mul_le_mul_right _ wn)
  rw [exact_time,ordered]
  change 5*((markerRows f).flatMap edgeBits).length+3*L+13*d+7*f.flatten.length+5*f.length+5≤150*(L+1)^2
  nlinarith only [bound,counts,dn,Nat.zero_le L,Nat.zero_le (L^2),Nat.zero_le f.length]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMarkerLayout
