/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueNumberedGraph
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueNumberedGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Generate the augmented graph in the signed projection's exact physical order. Original edges precede one marker edge per numbered vertex. Variable markers use a variable rank and occurrence markers use the original clause index, including skipped empty clauses. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueEdgeEnumeration
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSignedTable

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNumberedGraph
open Complexity.SAT
open KleinOctantSATClauseConflictGraph (positions row Occ)
open KleinOctantSATClauseFreeVariables (names Var)
open KleinOctantSATFirstTrueGraph (Vertex block)
open KleinOctantSATFirstTrueTable (width quota number edges)
open KleinOctantSATFirstTrueSignedTable (table original marker groupNumber)
open KleinOctantSATFirstTrueVertexNumbers (nameList choice_number occurrence_number)
open KleinOctantSATFirstTrueEdgeEnumeration (focuses focus_at edgeList enumeration)
set_option autoImplicit false

def originalCount (f : CNF) := 2*(nameList f).length+f.flatten.length
def vertexCount (f : CNF) := originalCount f+(nameList f).length+f.length
private theorem original_count (f : CNF) : originalCount f=width f := by
  simp [originalCount,width,KleinOctantSATFirstTrueVertexNumbers.sorted_names,
    KleinOctantSATFirstTrueVertexNumbers.flatten_count,Nat.mul_comm]
theorem vertex_count (f : CNF) : vertexCount f=(table f).vertices := by
  change originalCount f+(nameList f).length+f.length=width f+quota f
  simp [original_count,KleinOctantSATFirstTrueVertexNumbers.sorted_names,quota,Nat.add_assoc]

def markerRows (f : CNF) :=
  let d := (nameList f).length
  let w := originalCount f
  let clauseIndices := (focuses 0 f).map Prod.fst
  (List.range w).map fun i => (i,w+(if i<2*d then i/2 else d+clauseIndices[i-2*d]?.getD 0))

def rows (f : CNF) := edgeList f++markerRows f

private theorem original_number (f : CNF) (i : Fin (width f)) : (original f i).val=i.val := by
  change ((number f) ((number f).symm i)).val=_
  rw [Equiv.apply_symm_apply]

private theorem marker_number (f : CNF) (x : Vertex f) :
    let i := (number f x).val
    let d := (nameList f).length
    (marker f (block f x)).val=originalCount f+
      (if i<2*d then i/2 else d+((focuses 0 f)[i-2*d]?.map Prod.fst).getD 0) := by
  rcases x with ⟨v,b⟩ | j
  · let k := (((names f).orderIsoOfFin rfl).symm v).val
    have hk : k<(nameList f).length := by
      rw [KleinOctantSATFirstTrueVertexNumbers.sorted_names,Finset.length_sort]
      exact (((names f).orderIsoOfFin rfl).symm v).isLt
    have idx : (number f (.inl (v,b))).val=2*k+b.toNat := by
      change (finTwoEquiv.symm b).val+2*k=_
      cases b <;> simp [finTwoEquiv,Nat.add_comm]
    change width f+k=originalCount f+ (if _ then _ else _)
    rw [original_count,idx]
    have hb : b.toNat≤1 := by cases b <;> decide
    rw [ite_eq_left (by omega)]
    congr 1; omega
  · change width f+((names f).card+(row f j).val)=originalCount f+(if _ then _ else _)
    rw [original_count,occurrence_number]
    simp only [KleinOctantSATFirstTrueVertexNumbers.occurrenceIndex,Nat.not_lt_of_ge (Nat.le_add_right ..),
      ite_false,Nat.add_sub_cancel_left,focus_at,Option.map_some,Option.getD_some,
      KleinOctantSATFirstTrueVertexNumbers.sorted_names,Finset.length_sort]

abbrev endpoints (f : CNF) (i : Fin (table f).rows) : ℕ × ℕ :=
  ((table f).atIndex i 0 |>.val,(table f).atIndex i 1 |>.val)

private theorem markers (f : CNF) : markerRows f=List.ofFn (fun i : Fin (width f) =>
    ((original f i).val,(marker f (block f ((number f).symm i))).val)) := by
  apply List.ext_getElem (by simp [markerRows,original_count])
  intro i _ hi
  have lt : i<width f := by simpa only [List.length_ofFn] using hi
  let j : Fin (width f) := ⟨i,lt⟩
  have eq := marker_number f ((number f).symm j)
  dsimp only at eq
  rw [Equiv.apply_symm_apply] at eq
  simp only [markerRows,List.getElem_map,List.getElem_range,List.getElem_ofFn,List.getElem?_map,original_number]
  exact Prod.ext rfl eq.symm

theorem row_list (f : CNF) : rows f=List.ofFn (endpoints f) := by
  let atRow : Fin ((edges f).length+width f) → ℕ × ℕ := fun i => endpoints f i
  change _=List.ofFn atRow
  rw [List.ofFn_add,rows,enumeration,markers]
  congr 1
  · rw [←List.ofFn_getElem_eq_map (edges f) (fun p => (p.1.val,p.2.val))]
    apply congrArg List.ofFn; funext i
    have h := KleinOctantSATFirstTrueSignedTable.row f (.inl i)
    have e := congrArg (fun (z : Fin (width f+quota f) × Fin (width f+quota f)) => (z.1.val,z.2.val)) h
    let z := (edges f).get i
    change endpoints f (Fin.castAdd (width f) i)=((original f z.1).val,(original f z.2).val) at e
    rw [original_number,original_number] at e
    exact e.symm
  · apply congrArg List.ofFn; funext i
    have h := KleinOctantSATFirstTrueSignedTable.row f (.inr i)
    exact (congrArg (fun (z : Fin (width f+quota f) × Fin (width f+quota f)) => (z.1.val,z.2.val)) h).symm

theorem row_count (f : CNF) : (rows f).length=(table f).rows := by rw [row_list,List.length_ofFn]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNumberedGraph
