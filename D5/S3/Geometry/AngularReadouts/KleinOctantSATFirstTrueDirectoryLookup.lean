/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueDirectoryLookup
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueDirectoryLookup
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Identify every record of the physical directory, by its global occurrence number, with the two address fields in the mixed-edge decision machine. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueAddressMachine
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSourceAddress

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueDirectoryLookup
open Complexity SAT KleinOctantSATClauseConflictGraph KleinOctantSATFirstTrueSourceAddress
open KleinOctantSATFirstTrueAddressSweep
set_option autoImplicit false

private theorem at_clause (pre : CNF) (c : Clause) (tail : CNF) (j b : ℕ) (hj : j<c.length) :
    (addresses b (pre ++ c::tail))[pre.flatten.length+j]? =
      some (j,b+(contents pre).length+c.length+1) := by
  induction pre generalizing b with
  | nil =>
    simp only [List.nil_append,List.flatten_nil,List.length_nil,Nat.zero_add,addresses]
    rw [List.getElem?_append_left (by simpa [rowRecords] using hj)]
    simp [rowRecords,List.getElem?_map,List.getElem?_range' hj,contents,SAT.writeValues]
  | cons a pre ih =>
    simp only [List.cons_append,addresses,List.flatten_cons,List.length_append]
    rw [List.getElem?_append_right (by simp [rowRecords]; omega)]
    simp only [rowRecords,List.length_map,List.length_range']
    rw [show a.length+pre.flatten.length+j-a.length = pre.flatten.length+j by omega,ih]
    simp [contents,SAT.writeValues,Nat.add_assoc]

private def tagged (f : CNF) (rs : List (Fin f.length)) :=
  rs.flatMap fun r => (f.get r).map fun l => (r,l)

private theorem tags {f : CNF} {rs : List (Fin f.length)} {x : Fin f.length × Literal}
    (h : x ∈ tagged f rs) : x.1 ∈ rs := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
  exact hr

theorem occurrence_rank (f : CNF) (i : Occ f) :
    i.val = (f.take (row f i).val).flatten.length + (prior f i).length := by
  let r := row f i
  let rs := List.finRange f.length
  let lo := tagged f (rs.take r.val)
  let mid := (f.get r).map fun l => (r,l)
  let hi := tagged f (rs.drop (r.val+1))
  let x := (positions f).get i
  have rx : x.1=r := rfl
  have splitRows : rs.take r.val ++ r :: rs.drop (r.val+1) = rs := by
    have hr : r.val < rs.length := by simp [rs]
    have e : rs[r.val] = r := by simp [rs]
    have h := List.drop_eq_getElem_cons (l:=rs) hr
    rw [e] at h
    rw [←h,List.take_append_drop]
  have splitPos : positions f = lo ++ (mid ++ hi) := by
    change tagged f rs = _
    conv_lhs => rw [←splitRows]
    simp [tagged,lo,mid,hi]
  have earlier (p : Fin f.length × Literal) (hp : p∈lo) : p.1≠r := by
    obtain ⟨j,hj,he⟩ := List.mem_take_iff_getElem.mp (tags hp)
    have := congrArg Fin.val he
    simp only [rs,List.getElem_finRange,Fin.val_cast] at this
    exact fun e => by have := congrArg Fin.val e; omega
  have later (p : Fin f.length × Literal) (hp : p∈hi) : p.1≠r := by
    obtain ⟨j,_,he⟩ := List.mem_drop_iff_getElem.mp (tags hp)
    have := congrArg Fin.val he
    simp only [rs,List.getElem_finRange,Fin.val_cast] at this
    exact fun e => by have := congrArg Fin.val e; omega
  have focused : (lo ++ (mid ++ hi))[i.val]? = some x := by
    rw [←splitPos]; exact List.getElem?_eq_getElem i.isLt
  have ge : lo.length ≤ i.val := by
    by_contra! lt
    rw [List.getElem?_append_left lt] at focused
    exact earlier x (List.mem_of_getElem? focused) rx
  have lt : i.val-lo.length < mid.length := by
    by_contra! ge'
    rw [List.getElem?_append_right ge,List.getElem?_append_right ge'] at focused
    exact later x (List.mem_of_getElem? focused) rx
  let pick (p : Fin f.length × Literal) := if p.1=r then some p.2 else none
  have noneBefore : lo.filterMap pick = [] := List.filterMap_eq_nil_iff.mpr
    (fun p hp => by simp [pick,earlier p hp])
  have cols : (prior f i).length = i.val-lo.length := by
    change (((positions f).take i.val).filterMap pick).length = _
    simp only [splitPos]
    rw [List.take_append,List.take_of_length_le ge,List.take_append_of_le_length lt.le,
      List.filterMap_append,noneBefore,List.nil_append]
    change ((((f.get r).map _).take _).filterMap pick).length = _
    rw [←List.map_take,List.filterMap_map]
    have bound : i.val-lo.length ≤ (f.get r).length := by simpa only [mid,List.length_map] using lt.le
    simpa [pick] using (show min (i.val-lo.length) (f.get r).length = i.val-lo.length from Nat.min_eq_left bound)
  have pre : (rs.take r.val).map f.get = f.take r.val := by
    rw [List.map_take,List.map_get_finRange]
  have len : lo.length = (f.take r.val).flatten.length := by
    rw [←pre,List.length_flatten,List.map_map]
    simp [lo,tagged,List.length_flatMap,Function.comp_def]
  change i.val = (f.take r.val).flatten.length + (prior f i).length
  omega

theorem lookup (f : CNF) (i : Occ f) :
    (addresses (f.length+1) f)[i.val]? =
      some ((prior f i).length,(before f (row f i)).length) := by
  let r := row f i
  have cut : f.take r.val ++ f.get r :: f.drop (r.val+1) = f := by
    simp only [List.get_eq_getElem]
    rw [←List.drop_eq_getElem_cons r.isLt,List.take_append_drop]
  have hc := congrArg List.length (row_split f i)
  simp only [List.length_append,List.length_cons] at hc
  have j : (prior f i).length < (f.get r).length := by change _ < (f.get (row f i)).length; omega
  have e := at_clause (f.take r.val) (f.get r) (f.drop (r.val+1)) _ (f.length+1) j
  rw [cut,←occurrence_rank] at e
  simpa only [before,List.length_append,SATBounds.writeNat_length,contents,r,Nat.add_assoc] using e

theorem ordered (f : CNF) : addresses (f.length+1) f =
    List.ofFn fun i : Occ f => ((prior f i).length,(before f (row f i)).length) := by
  have countRows (g : CNF) (b : ℕ) : (addresses b g).length = g.flatten.length := by
    induction g generalizing b with
    | nil => rfl
    | cons c g ih => simp [addresses,rowRecords,ih]
  have countPos : (positions f).length = f.flatten.length := by
    rw [positions,List.length_flatMap,List.length_flatten]
    simp only [List.length_map]
    have e := congrArg (List.map List.length) (List.map_get_finRange f)
    exact congrArg List.sum (by simpa only [List.map_map,Function.comp_def] using e)
  apply List.ext_getElem (by rw [List.length_ofFn,countRows,countPos])
  intro j ha hb
  have h : j < (positions f).length := by simpa only [List.length_ofFn] using hb
  have e := lookup f ⟨j,h⟩
  change (addresses (f.length+1) f)[j]? = _ at e
  rw [List.getElem?_eq_getElem ha] at e
  simpa only [List.getElem_ofFn] using Option.some.inj e

theorem tape_output (f : CNF) : let L := (SAT.encode f).length
    ∃ t tape, t ≤ 1400000*(L+1)^4 ∧
      Complexity.runInput (StackCompile.compile KleinOctantSATFirstTrueAddressMachine.machine)
        t (SAT.encode f) = some (true,tape) ∧ tape.output =
        pack (List.ofFn fun i : Occ f => ((prior f i).length,(before f (row f i)).length)) := by
  simpa only [directory,ordered] using KleinOctantSATFirstTrueAddressMachine.tape_run f

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueDirectoryLookup
