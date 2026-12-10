/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueVertexNumbers
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueVertexNumbers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Enumerate the occurring source variable names in their numerical order and decode a flat graph vertex number into a source name and sign or a global literal ordinal. Out-of-range numbers are rejected. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTable

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueVertexNumbers
open Complexity.SAT KleinOctantSATClauseConflictGraph KleinOctantSATClauseFreeVariables
open KleinOctantSATFirstTrueGraph KleinOctantSATFirstTrueTable
set_option autoImplicit false

def occursName (f : CNF) (n : ℕ) := f.any (fun c => c.any (fun l => l.var==n))
def nameList (f : CNF) := (List.range (Complexity.SAT.encode f).length).filter (occursName f)

theorem occurs_iff (f : CNF) (n : ℕ) : occursName f n=true ↔ n∈names f := by
  simp only [occursName,List.any_eq_true,beq_iff_eq,names,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨c,hc,l,hl,eq⟩
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp hc
    obtain ⟨j,_,hj⟩ := KleinOctantSATClauseConflictGraph.occurs f hl
    exact ⟨j,(congrArg Literal.var hj).trans eq⟩
  · rintro ⟨i,rfl⟩
    exact ⟨f.get (row f i),List.get_mem _ _,lit f i,literal_mem f i,rfl⟩

theorem sorted_names (f : CNF) : nameList f=(names f).sort := by
  have h : (nameList f).SortedLT := (List.pairwise_lt_range.filter _).sortedLT
  apply h.eq_of_mem_iff (names f).sortedLT_sort
  · intro n
    simp only [nameList,List.mem_filter,List.mem_range,occurs_iff,Finset.mem_sort]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact KleinOctantLiteralListReduction.index_lt (List.get_mem _ _) (literal_mem f j)

def choiceIndex (f : CNF) (v : ℕ) (b : Bool) := 2*(nameList f).idxOf v + b.toNat
def occurrenceIndex (f : CNF) (i : ℕ) := 2*(nameList f).length+i

theorem choice_number (f : CNF) (v : Var f) (b : Bool) :
    (number f (.inl (v,b))).val=choiceIndex f v.val b := by
  change (finTwoEquiv.symm b).val + 2*(((names f).orderIsoOfFin rfl).symm v).val = _
  rw [Finset.orderIsoOfFin_symm_apply,choiceIndex,sorted_names]
  cases b <;> simp [finTwoEquiv,Nat.add_comm]

theorem occurrence_number (f : CNF) (i : Occ f) : (number f (.inr i)).val=occurrenceIndex f i.val := by
  change (names f).card*2+i.val=_
  simp [occurrenceIndex,sorted_names,Nat.mul_comm]

abbrev Raw := (ℕ × Bool) ⊕ ℕ
def raw {f : CNF} : Vertex f → Raw
  | .inl (v,b) => .inl (v.val,b)
  | .inr i => .inr i.val

def decodeWith (vs : List ℕ) (occurrences n : ℕ) : Option Raw :=
  if n < 2*vs.length then vs[n/2]?.map (fun v => .inl (v,decide (n%2=1)))
  else if n-2*vs.length < occurrences then some (.inr (n-2*vs.length)) else none

def decode (f : CNF) := decodeWith (nameList f) f.flatten.length

theorem flatten_count (f : CNF) : (positions f).length=f.flatten.length := by
  rw [positions,List.length_flatMap,List.length_flatten]
  simp only [List.length_map]
  have e := congrArg (List.map List.length) (List.map_get_finRange f)
  exact congrArg List.sum (by simpa only [List.map_map,Function.comp_def] using e)

theorem decode_number (f : CNF) (x : Vertex f) : decode f (number f x).val = some (raw x) := by
  cases x with
  | inr i =>
    rw [occurrence_number]
    have hi : i.val < f.flatten.length := (flatten_count f) ▸ i.isLt
    simp only [List.length_flatten] at hi
    simp [decode,decodeWith,occurrenceIndex,raw,hi]
  | inl x =>
    obtain ⟨v,b⟩ := x
    let vs := nameList f
    have mem : v.val∈vs := by simp [vs,sorted_names]
    have h := List.idxOf_lt_length_of_mem mem
    have found := List.getElem_idxOf h
    rw [choice_number]
    change (if 2*vs.idxOf v.val+b.toNat<2*vs.length then
        vs[(2*vs.idxOf v.val+b.toNat)/2]?.map (fun n => Sum.inl (n,decide ((2*vs.idxOf v.val+b.toNat)%2=1)))
      else _) = some (Sum.inl (v.val,b))
    let k := vs.idxOf v.val
    have hk : k<vs.length := h
    have get : vs[k]?=some v.val := (List.getElem?_eq_getElem hk).trans (congrArg some found)
    change (if 2*k+b.toNat<2*vs.length then _ else _) = _
    have small : 2*k+b.toNat<2*vs.length := by cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
    simp only [small,ite_true]
    change (vs[(2*k+b.toNat)/2]?).map (fun n => Sum.inl (n,decide ((2*k+b.toNat)%2=1))) = _
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;>
      simp [show (2*k+1)/2=k by omega,get]

theorem decode_outside (f : CNF) (n : ℕ) (h : width f ≤ n) : decode f n=none := by
  have count := flatten_count f
  have vs : (nameList f).length=(names f).card := by simp [sorted_names]
  unfold width at h
  unfold decode decodeWith
  split_ifs <;> first | rfl | omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueVertexNumbers
