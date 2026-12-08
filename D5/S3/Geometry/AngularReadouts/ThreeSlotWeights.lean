/- GID: D5/S3/Geometry/AngularReadouts/ThreeSlotWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeSlotWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform weights on the three retained slot names produce a single monomial times the original graph coloring count. -/
import D5.S3.Geometry.AngularReadouts.ThreeSlotColoring

namespace D5.S3.Geometry.AngularReadouts.ThreeSlotWeights
open IntervalTape IntervalSlotReader FreeSlotPolynomial FreeSlotPrefixSum DiagonalSlotBlocks
open DiagonalSlotTransfer DiagonalSlotWiring SlotVisibleFrame RawGateColorCount VisibleGateResidue
open VisibleGraphWalk SharedColorConnector RawThreeColorPalette MvPolynomial
set_option autoImplicit false
variable {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

private def slotIndex (s : Name) : Fin 3 := if s.val.2=1 then 0 else if s.val.2=2 then 1 else 2
def digit (a b : Fin 9) : Fin 3 := ![0,0,1,0,2,2,0,1,0] (b-a)

def assign (W : Fin 3 → R) (p : Fin n × Name) : R :=
  if ThreeSlotColoring.keep p.2 then W (slotIndex p.2) else 0

def weight (W : Fin 3 → R) (a b : Fin 9) : R :=
  if residue3 a=residue3 b then 0 else W (digit a b)

def atFrame (U : Fin n → Fin 3 → R) (p : Fin n × Name) := assign (U p.1) p

private theorem eval_step (U : Fin n → Fin 3 → R) (p : Path n) (i : Fin n) :
    aeval (atFrame U) (stepWeight (fun j g => X (R:=ℚ) (j,name (slot g))) p i) =
      weight (U i) (p i.castSucc) (p i.succ) := by
  let W := U i
  let a := p i.castSucc
  let b := p i.succ
  have matchSlot : ∀ x y : Fin 9, ∀ g : Gate, accumulate x g=y →
      ThreeSlotColoring.keep (name (slot g))=true → slotIndex (name (slot g))=digit x y := by decide +kernel
  have single (g : Gate) : (if accumulate a g=b then assign W (i,name (slot g)) else 0) =
      if accumulate a g=b ∧ ThreeSlotColoring.keep (name (slot g))=true then W (digit a b) else 0 := by
    by_cases e : accumulate a g=b <;> by_cases h : ThreeSlotColoring.keep (name (slot g))=true <;>
      simp [e,h,assign]
    exact congrArg W (matchSlot _ _ _ e h)
  simp only [stepWeight,map_sum,apply_ite,aeval_X,map_zero]
  change (∑ g : Gate, if accumulate a g=b then assign W (i,name (slot g)) else 0) = weight W a b
  simp only [single,← Finset.sum_filter,Finset.sum_const,ThreeSlotColoring.local_count]
  by_cases e : residue3 a=residue3 b <;> simp [weight,ThreeSlotColoring.edge,e]

def triple (W : Fin 3 → R) (a b : Fin 9) := weight W a b * weight W b (a+6) * weight W (a+6) b

omit [Algebra ℚ R] in
theorem pair (W : Fin 3 → R) (a b : Fin 9) (good : residue3 a ≠ residue3 b) :
    triple W a b * triple W b a=(W 0*W 1*W 2)^2 := by
  have shift : ∀ x : Fin 9, residue3 (x+6)=residue3 x := by decide
  have perm : ∀ x y : Fin 9, residue3 x≠residue3 y →
      [digit x y,digit y (x+6),digit (x+6) y,digit y x,digit x (y+6),digit (y+6) x].Perm
        [0,0,1,1,2,2] := by decide +kernel
  have eq := ((perm a b good).map W).prod_eq
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at eq
  simp only [triple,weight,shift,good,Ne.symm good,ite_false]
  simp only [mul_assoc]
  rw [eq]
  ring

def interaction {m : ℕ} (U : Fin (3*m) → Fin 3 → R) (i : Fin m) (a b : Fin 9) :=
  weight (U (frame i 0)) a b * weight (U (frame i 1)) b (a+6) * weight (U (frame i 2)) (a+6) b

theorem frames (m : ℕ) (U : Fin (3*m) → Fin 3 → R) (ws : List Window) :
    aeval (atFrame U) (unrestricted (3*m) (compile m ws)) =
      ∑ c : Path m, if allowed c ws then ∏ i : Fin m, interaction U i (c i.castSucc) (c i.succ) else 0 := by
  classical
  rw [FreeSlotPrefixSum.polynomial,map_sum]
  trans ∑ p : Path (3*m), if allowed p (compile m ws) then
    ∏ j : Fin (3*m), weight (U j) (p j.castSucc) (p j.succ) else 0
  · apply Finset.sum_congr rfl
    intro p _
    unfold score allowed
    split_ifs <;> simp [map_prod,eval_step]
  · rw [sum_guarded]
    apply Finset.sum_congr rfl
    intro c _
    split
    · rw [frame_product (fun j => weight (U j) (expand c j.castSucc) (expand c j.succ))]
      apply Finset.prod_congr rfl
      intro i _
      simp only [Fin.prod_univ_three,(payload c i).1,(payload c i).2,(helpers c i).1,
        (helpers c i).2.1,(helpers c i).2.2.1,(helpers c i).2.2.2,interaction,mul_assoc]
    · rfl

theorem paths (W : Fin 3 → R) (m : ℕ) (ws : List Window) :
    aeval (assign W) (unrestricted (3*m) (compile m ws)) =
      ∑ c : Path m, if allowed c ws then ∏ i : Fin m, triple W (c i.castSucc) (c i.succ) else 0 :=
  frames m (fun _ => W) ws

theorem evaluation (W : Fin 3 → R) (es : Edges n) :
    aeval (assign W) (unrestricted (3*ThreeSlotColoring.logical es) (ThreeSlotColoring.checks es)) =
      ((2*Nat.card (Three es))*3^(1+3*n) : ℕ) * (W 0*W 1*W 2)^(12*(1+n+es.length)) := by
  classical
  rw [← SharedVisibleReduction.rooted_count,ThreeSlotColoring.checks,paths]
  let seq := timeline (pos es) (walk es) 1
  let anchor := firstVisit (walk es) (covers es) (show 0<1 by decide)
  have rep := first_rep (pos es) (walk es) (covers es) (show 0<1 by decide)
  have contract := contract_weight seq anchor rep [] (fun p =>
    ∏ i : Fin (ThreeSlotColoring.logical es), triple W (p i.castSucc) (p i.succ))
  simp only [List.append_nil] at contract
  rw [ThreeSlotColoring.windows,contract]
  have counts : (Nat.card (Rooted (pos es) (walk es)) : R) = ∑ c : Sites n → Fin 9,
      if c (visit (pos es) (walk es) 0)=1 ∧ Good (pos es) (walk es) c then 1 else 0 := by
    simp [Rooted,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole]
  rw [counts,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  simp only [allowed,List.not_mem_nil,false_implies,implies_true,and_true,Function.comp_apply,seq,periods,pow_one]
  change (if c (visit (pos es) (walk es) 0)=1 then _ else _) =
    (if c (visit (pos es) (walk es) 0)=1 ∧ Good (pos es) (walk es) c then 1 else 0)*_
  rw [reciprocal_good _ _ (SharedColorConnector.reciprocal es)]
  by_cases root : c (visit (pos es) (walk es) 0)=1
  · simp only [root,ite_true,true_and]
    split
    · rename_i good
      rw [one_mul]
      let f := fun (u v : VisibleColorConnector.Vertex n) => triple W (c (merge u)) (c (merge v))
      have paired := paired_product es f ((W 0*W 1*W 2)^2) (fun j => pair W _ _ (good j))
      change (∏ i : Fin (period es), f (visit (pos es) (tour es) i.val)
        (visit (pos es) (tour es) (i.val+1)))=_
      rw [paired,← pow_mul,size,← Nat.mul_assoc]
    · rename_i bad
      obtain ⟨j,hj⟩ := not_forall.mp bad
      rw [zero_mul]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [triple,weight,not_ne_iff.mp hj]
  · simp [root]

theorem symbolic (es : Edges n) :
    aeval (assign (X (R:=ℚ))) (unrestricted (3*ThreeSlotColoring.logical es) (ThreeSlotColoring.checks es)) =
      (↑((2*Nat.card (Three es))*3^(1+3*n)) : MvPolynomial (Fin 3) ℚ) *
        (X 0*X 1*X 2)^(12*(1+n+es.length)) := evaluation X es

end D5.S3.Geometry.AngularReadouts.ThreeSlotWeights
