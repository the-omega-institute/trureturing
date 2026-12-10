/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueConflictSuffix
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueConflictSuffix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Split the canonical signed-source conflict edges into variable-led rows and the compiled same-clause occurrence suffix in their exact byte order. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictIntervals

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueConflictSuffix
open Complexity StackProgram
open SAT (CNF encode)
open KleinOctantSATFirstTrueVertexNumbers (decode decodeWith nameList)
open KleinOctantSATFirstTrueEdgeEnumeration (edgeAt edgeList rawEdge focuses Focus)
open KleinOctantSATClauseConflictIntervals (select clauseAt test)
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATFormulaGraphWords (edgeBits)
set_option autoImplicit false

abbrev cut (f : CNF) := 2*(nameList f).length
private def ok (f : CNF) (i j : ℕ) := decide (i<j) && edgeAt f i j
def variableRows (f : CNF) := select (ok f) (List.range (cut f)) (List.range (cut f+f.flatten.length))

private theorem focus (r : ℕ) (f : CNF) (i : ℕ) (hi : i<f.flatten.length) :
    ∃ a : Focus, (focuses r f)[i]?=some a ∧ a.1=r+clauseAt f i := by
  induction f generalizing r i with
  | nil => simp at hi
  | cons c f ih =>
    simp only [List.flatten_cons,List.length_append] at hi
    by_cases h : i<c.length
    · rw [focuses,List.getElem?_append_left (by simpa using h),List.getElem?_map]
      simp [clauseAt,h]
    · rw [focuses,List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map,List.length_zipIdx]
      obtain ⟨a,ha,ord⟩ := ih (r+1) (i-c.length) (by omega)
      exact ⟨a,ha,by simp [clauseAt,h,ord,Nat.add_assoc]⟩

private theorem occurs (f : CNF) (i j : ℕ) (hi : i∈List.range' (cut f) f.flatten.length)
    (hj : j∈List.range' (cut f) f.flatten.length) : ok f i j=test (cut f) f i j := by
  obtain ⟨ilo,ihi⟩ := List.mem_range'_1.mp hi
  obtain ⟨jlo,jhi⟩ := List.mem_range'_1.mp hj
  have di (v : ℕ) (h : cut f≤v) (h' : v<cut f+f.flatten.length) :
      decode f v=some (.inr (v-cut f)) := by
    unfold cut at h h' ⊢
    simp only [decode,decodeWith,ite_eq_right (Nat.not_lt_of_ge h),
      ite_eq_left (show v-2*(nameList f).length<f.flatten.length by omega)]
  obtain ⟨a,ha,ar⟩ := focus 0 f (i-cut f) (by omega)
  obtain ⟨b,hb,br⟩ := focus 0 f (j-cut f) (by omega)
  apply Bool.eq_iff_iff.mpr
  simp only [ok,edgeAt,di i ilo ihi,di j jlo jhi,Option.bind_some,Option.map_some,rawEdge,ha,hb,
    Option.getD_some,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,ar,br,Nat.zero_add,test]
  constructor
  · rintro ⟨lt,eq,_⟩; exact ⟨lt,eq⟩
  · rintro ⟨lt,eq⟩; exact ⟨lt,eq,by omega⟩

theorem layout (f : CNF) : edgeList f=variableRows f++KleinOctantSATClauseConflictSweep.rows (cut f) f := by
  let n := f.flatten.length
  let x := cut f
  let a := List.range x
  let b := List.range' x n
  have split : List.range (x+n)=a++b := by
    rw [List.range_eq_range']
    apply List.range'_eq_append_iff.mpr
    exact ⟨x,by omega,List.range_eq_range',by simp [b]⟩
  have search : edgeList f=select (ok f) (List.range (x+n)) (List.range (x+n)) := by
    simp only [edgeList,select,List.product,List.filter_flatMap,List.filter_map,Function.comp_def]
    rfl
  rw [search]
  change select (ok f) (List.range (x+n)) (List.range (x+n))=
    select (ok f) a (List.range (x+n))++_
  rw [split]
  change List.flatMap _ (a++b)=_
  rw [List.flatMap_append]
  apply congrArg (_++·)
  rw [←KleinOctantSATClauseConflictIntervals.ordered]
  have left := KleinOctantSATClauseConflictIntervals.drop_left (p:=ok f) b a b (by
    intro i hi j hj
    have lo := (List.mem_range'_1.mp hi).1
    have up := List.mem_range.mp hj
    simp [ok,show ¬i<j by omega])
  exact left.trans (KleinOctantSATClauseConflictIntervals.select_congr b b (fun i hi j hj => occurs f i j hi hj))

theorem compiled_suffix (f : CNF) (tail out : Word) :
    let x := cut f
    let ready := ((variableRows f).flatMap edgeBits).reverse++out
    StackMachine.run (compile KleinOctantSATClauseConflictSweep.writer KleinOctantSATClauseConflictSweep.encoding)
      (KleinOctantSATClauseConflictSweep.ticks x f)
      ⟨KleinOctantSATClauseConflictSweep.encoding.encode KleinOctantSATClauseConflictSweep.writer.start,
        state (encode f++tail) ready x 0 0 0 0 0⟩=
      some (true,state tail (((edgeList f).flatMap edgeBits).reverse++out) (x+f.flatten.length) 0 0 0 0 0) := by
  simp only [layout,List.flatMap_append,List.reverse_append,List.append_assoc]
  exact compile_exec _ (KleinOctantSATClauseConflictSweep.run ..)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueConflictSuffix
