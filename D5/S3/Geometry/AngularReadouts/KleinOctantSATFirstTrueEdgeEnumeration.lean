/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueEdgeEnumeration
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueEdgeEnumeration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Enumerate the numbered edges from parsed source rows, retaining the literal prefix at each occurrence. All three adjacency cases use raw source names and ordinals; the resulting ordered list agrees with the canonical graph. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueVertexNumbers
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueDirectoryLookup

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueEdgeEnumeration
open Complexity.SAT KleinOctantSATClauseConflictGraph KleinOctantSATClauseFreeVariables
open KleinOctantSATFirstTrueGraph KleinOctantSATFirstTrueVertexNumbers
open KleinOctantSATFirstTrueSourceAddress (prior)
set_option autoImplicit false

abbrev Focus := ℕ × Clause × Literal
def focuses : ℕ → CNF → List Focus
  | _,[] => []
  | r,c::cs => (c.zipIdx.map fun (l,j) => (r,c.take j,l)) ++ focuses (r+1) cs

private theorem atRow (pre : CNF) (c : Clause) (tail : CNF) (j r : ℕ) (hj : j<c.length) :
    (focuses r (pre++c::tail))[pre.flatten.length+j]? = some (r+pre.length,c.take j,c.get ⟨j,hj⟩) := by
  induction pre generalizing r with
  | nil =>
    simp only [List.nil_append,List.flatten_nil,List.length_nil,Nat.zero_add,Nat.add_zero,focuses]
    rw [List.getElem?_append_left (by simpa only [List.length_map,List.length_zipIdx] using hj)]
    simp [List.getElem?_map,List.getElem?_eq_getElem (by simpa only [List.length_zipIdx] using hj : j<c.zipIdx.length)]
  | cons a pre ih =>
    simp only [List.cons_append,focuses,List.flatten_cons,List.length_append,List.length_cons]
    rw [List.getElem?_append_right (by simp [List.length_zipIdx]; omega)]
    simp only [List.length_map,List.length_zipIdx]
    rw [show a.length+pre.flatten.length+j-a.length=pre.flatten.length+j by omega,ih]
    rw [show r+1+pre.length=r+(pre.length+1) by omega]

theorem focus_at (f : CNF) (i : Occ f) :
    (focuses 0 f)[i.val]? = some ((row f i).val,prior f i,lit f i) := by
  let r := row f i
  let c := f.get r
  let p := prior f i
  have cut : f.take r.val ++ c :: f.drop (r.val+1) = f := by
    change f.take r.val ++ f[r.val] :: f.drop (r.val+1) = f
    rw [←List.drop_eq_getElem_cons r.isLt,List.take_append_drop]
  obtain ⟨rest,split⟩ : ∃ rest,c=p++lit f i::rest := ⟨_,KleinOctantSATFirstTrueSourceAddress.row_split f i⟩
  have j : p.length<c.length := by rw [split]; simp
  have e := atRow (f.take r.val) c (f.drop (r.val+1)) p.length 0 j
  have len : (f.take r.val).length=r.val := by simp
  rw [cut,←KleinOctantSATFirstTrueDirectoryLookup.occurrence_rank,len,Nat.zero_add] at e
  have first : c.take p.length=p := by rw [split,List.take_append_length]
  have here : c.get ⟨p.length,j⟩=lit f i := by simp [split]
  simpa only [first,here] using e

def mixed (v : ℕ) (b : Bool) (x : Focus) : Bool :=
  decide ((⟨v,b⟩ : Literal) ∈ x.2.1 ∨ x.2.2=⟨v,!b⟩)

def rawEdge (xs : List Focus) : Raw → Raw → Bool
  | .inl (v,b),.inl (u,c) => v==u && b != c
  | .inr i,.inr j => ((xs[i]?).bind fun x => (xs[j]?).map fun y => x.1==y.1 && i != j).getD false
  | .inl (v,b),.inr i | .inr i,.inl (v,b) => ((xs[i]?).map (mixed v b)).getD false

theorem raw_correct (f : CNF) (x y : Vertex f) :
    rawEdge (focuses 0 f) (raw x) (raw y)=true ↔ adjacent f x y := by
  cases x with
  | inl x =>
    obtain ⟨v,b⟩ := x
    cases y with
    | inl y =>
      obtain ⟨u,c⟩ := y
      change (v.val==u.val && b != c)=true ↔ v=u ∧ b≠c
      simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Subtype.ext_iff]
    | inr i =>
      simpa only [raw,rawEdge,focus_at,Option.map_some,Option.getD_some,mixed,KleinOctantSATFirstTrueClauseScan.conflict,decide_eq_true_eq] using
        KleinOctantSATFirstTrueSourceAddress.local_iff f v b i
  | inr i =>
    cases y with
    | inl y =>
      obtain ⟨v,b⟩ := y
      simpa only [raw,rawEdge,focus_at,Option.map_some,Option.getD_some,mixed,KleinOctantSATFirstTrueClauseScan.conflict,decide_eq_true_eq,adjacent] using
        KleinOctantSATFirstTrueSourceAddress.local_iff f v b i
    | inr j =>
      simp [raw,rawEdge,focus_at,adjacent,Fin.ext_iff]

def edgeAt (f : CNF) (i j : ℕ) : Bool :=
  ((decode f i).bind fun x => (decode f j).map fun y => rawEdge (focuses 0 f) x y).getD false

theorem numbered (f : CNF) (i j : Fin (KleinOctantSATFirstTrueTable.width f)) :
    edgeAt f i.val j.val=true ↔ adjacent f ((KleinOctantSATFirstTrueTable.number f).symm i)
      ((KleinOctantSATFirstTrueTable.number f).symm j) := by
  obtain ⟨x,rfl⟩ := (KleinOctantSATFirstTrueTable.number f).surjective i
  obtain ⟨y,rfl⟩ := (KleinOctantSATFirstTrueTable.number f).surjective j
  simpa only [edgeAt,decode_number,Option.bind_some,Option.map_some,Option.getD_some,Equiv.symm_apply_apply]
    using raw_correct f x y

def edgeList (f : CNF) :=
  let vs := nameList f
  let n := f.flatten.length
  let xs := focuses 0 f
  let ids := List.range (2*vs.length+n)
  (ids.product ids).filter fun (i,j) => decide (i<j) &&
    ((decodeWith vs n i).bind fun x => (decodeWith vs n j).map fun y => rawEdge xs x y).getD false

theorem enumeration (f : CNF) : edgeList f =
    (KleinOctantSATFirstTrueTable.edges f).map (fun (i,j) => (i.val,j.val)) := by
  let W := KleinOctantSATFirstTrueTable.width f
  let nums := List.finRange W
  have all : (2*(nameList f).length+f.flatten.length)=W := by
    rw [sorted_names,Finset.length_sort]
    have h := flatten_count f
    simp only [W,KleinOctantSATFirstTrueTable.width,h,Nat.mul_comm]
  have ids : nums.map Fin.val=List.range W := by simp [nums]
  have pairs : (nums.product nums).map (fun (i,j) => (i.val,j.val)) = (List.range W).product (List.range W) := by
    rw [←ids]
    simp [List.product,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  simp only [edgeList,all,←pairs,List.filter_map]
  change List.map _ (List.filter _ (nums.product nums)) = List.map _ (List.filter _ (nums.product nums))
  congr 1
  apply List.filter_congr
  rintro ⟨i,j⟩ _
  apply Bool.eq_iff_iff.mpr
  change (decide (i.val<j.val) && edgeAt f i.val j.val)=true ↔ _
  simp [numbered]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueEdgeEnumeration
