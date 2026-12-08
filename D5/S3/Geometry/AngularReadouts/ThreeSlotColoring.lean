/- GID: D5/S3/Geometry/AngularReadouts/ThreeSlotColoring
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeSlotColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A uniform three-slot restriction on one guarded period counts proper graph colorings with an explicit positive multiplier over the rationals. -/
import D5.S3.Geometry.AngularReadouts.SharedVisibleReduction

namespace D5.S3.Geometry.AngularReadouts.ThreeSlotColoring
open IntervalTape IntervalSlotReader FreeSlotPolynomial FreeSlotPrefixSum DiagonalSlotBlocks
open DiagonalSlotTransfer DiagonalSlotWiring SlotVisibleFrame RawGateColorCount VisibleGateResidue
open VisibleGraphWalk SharedColorConnector RawThreeColorPalette MvPolynomial
set_option autoImplicit false
variable {n m : ℕ}

def keep (s : Name) : Bool := decide (s.val.1=0 ∧ (s.val.2=1 ∨ s.val.2=2 ∨ s.val.2=4))
def mask (p : Fin n × Name) : ℚ := if keep p.2 then 1 else 0
theorem slots : (Finset.univ.filter (fun s => keep s=true)).card=3 := by decide

def edge (a b : Fin 9) : ℕ := if residue3 a=residue3 b then 0 else 1

private theorem local_count : ∀ a b : Fin 9,
    (Finset.univ.filter (fun g : Gate => accumulate a g=b ∧ keep (name (slot g))=true)).card=edge a b := by
  decide +kernel

private theorem eval_step (p : Path n) (i : Fin n) :
    aeval mask (stepWeight (fun j g => X (R:=ℚ) (j,name (slot g))) p i) =
      (edge (p i.castSucc) (p i.succ) : ℚ) := by
  let a := p i.castSucc
  let b := p i.succ
  have single (g : Gate) : (if accumulate a g=b then mask (i,name (slot g)) else 0) =
      if accumulate a g=b ∧ keep (name (slot g))=true then (1:ℚ) else 0 := by
    simp only [mask]; split_ifs <;> simp_all
  simp only [stepWeight,map_sum,apply_ite,aeval_X,map_zero]
  change (∑ g : Gate, if accumulate a g=b then mask (i,name (slot g)) else 0) = _
  simp only [single,Finset.sum_boole,local_count]
  rfl

theorem paths (m : ℕ) (ws : List Window) :
    aeval mask (unrestricted (3*m) (compile m ws)) =
      ((∑ c : Path m, if allowed c ws then ∏ i : Fin m, edge (c i.castSucc) (c i.succ) else 0 : ℕ) : ℚ) := by
  classical
  rw [FreeSlotPrefixSum.polynomial,map_sum]
  trans ((∑ p : Path (3*m), if allowed p (compile m ws) then
    ∏ j : Fin (3*m), edge (p j.castSucc) (p j.succ) else 0 : ℕ) : ℚ)
  · push_cast
    apply Finset.sum_congr rfl
    intro p _
    unfold score allowed
    split_ifs <;> simp [map_prod,eval_step]
  · rw [sum_guarded]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    split
    · rw [frame_product (fun j => edge (expand c j.castSucc) (expand c j.succ))]
      apply Finset.prod_congr rfl
      intro i _
      have h : ∀ a b : Fin 9, edge a b * edge b (a+6) * edge (a+6) b=edge a b := by decide
      simpa only [Fin.prod_univ_three,(payload c i).1,(payload c i).2,(helpers c i).1,
        (helpers c i).2.1,(helpers c i).2.2.1,(helpers c i).2.2.2,mul_assoc] using
        (show edge (c i.castSucc) (c i.succ) * edge (c i.succ) (c i.castSucc+6) *
          edge (c i.castSucc+6) (c i.succ)=_ from h ..)
    · rfl

def windows (es : Edges n) := ties (timeline (pos es) (walk es) 1)
  (firstVisit (walk es) (covers es) (show 0<1 by decide))
abbrev logical (es : Edges n) := 1*period es
def checks (es : Edges n) := compile (logical es) (windows es)
noncomputable def value (es : Edges n) := aeval mask (unrestricted (3*logical es) (checks es))

theorem resources (es : Edges n) :
    3*logical es=36*(1+n+es.length) ∧ (checks es).length=3*logical es+1 := by
  constructor
  · rw [logical,period,size]; ring
  · rw [checks,window_count,windows,tie_count]; unfold logical; omega

theorem evaluation (es : Edges n) : value es = ((2*Nat.card (Three es))*3^(1+3*n) : ℕ) := by
  classical
  rw [← SharedVisibleReduction.rooted_count, value,checks,paths]
  congr 1
  let seq := timeline (pos es) (walk es) 1
  let anchor := firstVisit (walk es) (covers es) (show 0<1 by decide)
  have rep := first_rep (pos es) (walk es) (covers es) (show 0<1 by decide)
  have contract := contract_weight seq anchor rep [] (fun p =>
    ∏ i : Fin (logical es), edge (p i.castSucc) (p i.succ))
  simp only [List.append_nil] at contract
  rw [windows,contract]
  have counts : Nat.card (Rooted (pos es) (walk es)) = ∑ c : Sites n → Fin 9,
      if c (visit (pos es) (walk es) 0)=1 ∧ Good (pos es) (walk es) c then 1 else 0 := by
    simp [Rooted,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole]
  rw [counts]
  apply Finset.sum_congr rfl
  intro c _
  simp only [allowed,List.not_mem_nil,false_implies,implies_true,and_true,Function.comp_apply,seq,periods,pow_one]
  change (if c (visit (pos es) (walk es) 0)=1 then _ else _) =
    if c (visit (pos es) (walk es) 0)=1 ∧ Good (pos es) (walk es) c then 1 else 0
  rw [reciprocal_good _ _ (SharedColorConnector.reciprocal es)]
  by_cases root : c (visit (pos es) (walk es) 0)=1
  · simp only [root,ite_true,true_and]
    split
    · rename_i valid
      simp [edge,valid]
    · rename_i bad
      obtain ⟨i,hi⟩ := not_forall.mp bad
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [edge,not_ne_iff.mp hi]
  · simp [root]

theorem positive (es : Edges n) : 0<value es ↔ Nonempty (Three es) := by
  classical
  rw [evaluation,Nat.cast_pos,Nat.mul_pos_iff_of_pos_right (by positivity),
    Nat.mul_pos_iff_of_pos_left (by decide),Nat.card_eq_fintype_card,Fintype.card_pos_iff]

end D5.S3.Geometry.AngularReadouts.ThreeSlotColoring
