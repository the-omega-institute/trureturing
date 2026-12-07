/- GID: D5/S3/Geometry/AngularReadouts/ConcentricOptimalProgram
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ConcentricOptimalProgram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For every shell coloring and order, the least rational ordered program width is the largest product of local ranks over its prefix cuts. -/
import D5.S3.Geometry.AngularReadouts.OrderedSlotRealization
import D5.S3.Geometry.AngularReadouts.ConcentricCutWidth
import D5.S3.Geometry.AngularReadouts.ConcentricSlotRank

namespace D5.S3.Geometry.AngularReadouts.ConcentricOptimalProgram
open ConcentricSlotWindows ConcentricCutRank ReachableSlotProfiles FreeSlotPolynomial OrderedSlotCoordinates
open OrderedSlotProgram (Program order run)
set_option autoImplicit false
variable {k d : ℕ} (cs : Fin k → Fin 3) (e : Fin (Length k) ≃ Fin (Length k))

def weight (w : Word (Length k)) : ℚ := if ConcentricSlotFormula.accepts cs w then 1 else 0

noncomputable def widthAt (t : Fin (Length k+1)) :=
  ∏ j, (localTable (cs j) (Count (cut e t) true j) (Count (cut e t) false j)).rank

theorem rank_at (t : Fin (Length k+1)) : (table (weight cs) e t).rank = widthAt cs e t := by
  classical
  let m := cut e t
  let res (b : Bool) (w : Word (Length k)) (i : Side m b) := w i.val
  have big : table (weight cs) e t = (flatten cs m).submatrix (res true) (res false) := by
    ext l r
    have word : join m (res true l) (res false r) = fun j => if cut e t j then l j else r j := by
      funext j; by_cases h : m j=true <;> simp [join,res,←show m=cut e t from rfl,h]
    simp only [table,weight,Matrix.of_apply,Matrix.submatrix_apply,flatten,SingleWindowFactors.select_record,
      ←ConcentricSlotFormula.spec,word]
  let extWord (b : Bool) (w : Side m b → Name) (j : Fin (Length k)) :=
    if h : (if b then m j=true else ¬m j=true) then w ⟨j,h⟩ else ⟨(0,0),by decide⟩
  have restored (b : Bool) (w : Side m b → Name) : res b (extWord b w)=w := by
    funext j; exact dite_eq_left j.property
  have small : (table (weight cs) e t).submatrix (extWord true) (extWord false)=flatten cs m := by
    rw [big]; ext l r; simp only [Matrix.submatrix_apply,restored]
  change _ = ∏ j, (localTable (cs j) (Count m true j) (Count m false j)).rank
  rw [←ConcentricCutRank.rank]
  exact Nat.le_antisymm (big ▸ (flatten cs m).rank_submatrix_le _ _)
    (small ▸ (table (weight cs) e t).rank_submatrix_le _ _)

private theorem weighted_polynomial :
    OrderedSlotRealization.polynomial (weight cs) = unrestricted (Length k) (windows cs) := by
  rw [LaminarSlotPolynomial.visible_of_test _ _ (ConcentricSlotFormula.accepts cs) (ConcentricSlotFormula.spec cs)]
  apply Finset.sum_congr rfl
  intro w _
  cases h : ConcentricSlotFormula.accepts cs w <;> simp [weight,h]

def Computes (d : ℕ) := ∃ (p : Program (Fin (Length k)) d) (a b : Fin d),
  order p=List.ofFn e ∧ run p a b=unrestricted (Length k) (windows cs)

theorem lower (ok : Computes cs e d) (t : Fin (Length k+1)) : widthAt cs e t ≤ d := by
  obtain ⟨p,a,b,reads,result⟩ := ok
  let seq := List.ofFn e
  apply ConcentricCutWidth.lower cs (cut e t) p (seq.take t.val) (seq.drop t.val)
    (reads.trans (List.take_append_drop ..).symm) _ _ a b result
  · intro j hj
    obtain ⟨v,hv,rfl⟩ := List.mem_take_iff_getElem.mp hj
    have lt := Nat.lt_of_lt_of_le hv (min_le_left ..)
    simpa [seq,cut] using lt
  · intro j hj
    obtain ⟨v,_,rfl⟩ := List.mem_drop_iff_getElem.mp hj
    simp [seq,cut]

theorem upper (a : Fin d) (bounds : ∀ t, widthAt cs e t ≤ d) : Computes cs e d := by
  let f := factors (weight cs) e (fun t => (rank_at cs e t).le.trans (bounds t))
  exact ⟨OrderedSlotRealization.program f,a,a,OrderedSlotRealization.reads f,
    (OrderedSlotRealization.computes f a a).trans (weighted_polynomial cs)⟩

noncomputable def peak := Finset.univ.sup (widthAt cs e)

private theorem positive : 0 < peak cs e := by
  let w := Fin.append (ConcentricSlotRank.drawLeft (fun _ : Fin k => 26))
    (ConcentricSlotRank.drawRight (fun _ : Fin k => 26))
  have hit : ∀ c : Fin 3, SingleWindowRank.table (NestedWindowRank.residue c) 26 26=1 := by decide
  have live : weight cs w=1 := by
    simpa only [weight,w,hit,Finset.prod_const_one] using
      ConcentricSlotRank.realises cs (fun _ => 26) (fun _ => 26)
  have ne : table (weight cs) e 0 ≠ 0 := by
    intro eq
    have h := congrArg (fun a : Matrix (Word (Length k)) (Word (Length k)) ℚ => a w w) eq
    simp [table,cut,live] at h
  have pos : 0 < (table (weight cs) e 0).rank := by
    by_contra! h
    obtain ⟨q,b,eq⟩ := coordinates _ h
    apply ne
    rw [←eq]
    ext u v
    simp [Matrix.mul_apply]
  exact pos.trans_le ((rank_at cs e 0).le.trans (Finset.le_sup (Finset.mem_univ _)))

theorem least : IsLeast {d | Computes cs e d} (peak cs e) :=
  ⟨upper cs e ⟨0,positive cs e⟩ (fun t => Finset.le_sup (Finset.mem_univ t)),
    fun _ ok => Finset.sup_le (fun t _ => lower cs e ok t)⟩

end D5.S3.Geometry.AngularReadouts.ConcentricOptimalProgram
