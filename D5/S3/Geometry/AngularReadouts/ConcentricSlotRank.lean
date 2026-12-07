/- GID: D5/S3/Geometry/AngularReadouts/ConcentricSlotRank
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ConcentricSlotRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Across the central cut the minimum number of rational separated products is the product of the single-shell ranks, giving 25 to the number of shells at target zero. -/
import D5.S3.Geometry.AngularReadouts.ConcentricSlotFormula
import D5.S3.Geometry.AngularReadouts.SlotCutFactors

namespace D5.S3.Geometry.AngularReadouts.ConcentricSlotRank
open ConcentricSlotWindows FreeSlotPolynomial PartialSlotFeasibility
open SingleWindowRank SingleWindowStates
open NestedWindowRank (residue)
open SlotCutFactors (Separated)
set_option autoImplicit false

abbrev Index {k : ℕ} (cs : Fin k → Fin 3) := (j : Fin k) → Fin (width (cs j))
def count {k : ℕ} (cs : Fin k → Fin 3) := ∏ j, width (cs j)

private theorem card {k : ℕ} (cs : Fin k → Fin 3) : Fintype.card (Index cs)=count cs := by
  simp [Index,count,Fintype.card_pi]

private def localLeft {k : ℕ} (cs : Fin k → Fin 3) (s : Fin (Half k) → Name) (j : Fin k) :=
  classify 0 (localWindow (cs j)) (List.ofFn fun t => s (left j t))

private def localRight {k : ℕ} (cs : Fin k → Fin 3) (s : Fin (Half k) → Name) (j : Fin k) :=
  classify 4 (localWindow (cs j)) (List.ofFn fun t => s (right j t))

private theorem entry {k : ℕ} (cs : Fin k → Fin 3) (l r : Fin (Half k) → Name) :
    (if ConcentricSlotFormula.accepts cs (Fin.append l r) then (1:ℚ) else 0)=
      ∏ j, table (residue (cs j)) (localLeft cs l j) (localRight cs r j) := by
  simp only [ConcentricSlotFormula.accepts,decide_eq_true_eq,ConcentricSlotFormula.test,
    SingleWindowFactors.accepts,position_left,position_right,Fin.append_left,Fin.append_right,
    table,Fintype.prod_ite_zero,Finset.prod_const_one]
  rfl

theorem upper {k : ℕ} (cs : Fin k → Fin 3) :
    Separated (Half k) (Half k) (count cs) (windows cs) := by
  classical
  let e := Fintype.equivFinOfCardEq (card cs)
  let L (l : Fin (Half k) → Name) (b : Index cs) := ∏ j, leftFactor (cs j) (localLeft cs l j) (b j)
  let R (b : Index cs) (r : Fin (Half k) → Name) := ∏ j, rightFactor (cs j) (b j) (localRight cs r j)
  apply SlotCutFactors.lift _ _ (ConcentricSlotFormula.spec cs) (fun l i => L l (e.symm i))
    (fun i r => R (e.symm i) r)
  intro l r
  rw [entry,e.symm.sum_comp (fun b => L l b*R b r)]
  simp only [residue,SingleWindowRank.separated,Fintype.prod_sum,L,R,Finset.prod_mul_distrib]

private def drawLeft {k : ℕ} (s : Fin k → State) (i : Fin (Half k)) :=
  let p := finProdFinEquiv.symm i
  representative (s p.1) p.2

private def drawRight {k : ℕ} (s : Fin k → State) (i : Fin (Half k)) :=
  let p := finProdFinEquiv.symm i
  representative (s p.1.rev) p.2

private theorem realises {k : ℕ} (cs : Fin k → Fin 3) (s u : Fin k → State) :
    (if ConcentricSlotFormula.accepts cs (Fin.append (drawLeft s) (drawRight u)) then (1:ℚ) else 0)=
      ∏ j, table (residue (cs j)) (s j) (u j) := by
  have atLeft : ∀ c : Fin 3, ∀ q : State, classify 0 (localWindow c) (List.ofFn (representative q))=q := by decide
  have atRight : ∀ c : Fin 3, ∀ q : State, classify 4 (localWindow c) (List.ofFn (representative q))=q := by decide
  rw [entry]
  simp only [localLeft,localRight,left,right,drawLeft,drawRight,Equiv.symm_apply_apply,Fin.rev_rev,
    atLeft,atRight]

theorem lower {k d : ℕ} (cs : Fin k → Fin 3)
    (h : Separated (Half k) (Half k) d (windows cs)) : count cs ≤ d := by
  classical
  choose p inv ok using (fun j : Fin k => native_minor (cs j))
  let chooseState (b : Index cs) (j : Fin k) := p j (b j)
  let m : Matrix (Index cs) (Index cs) ℚ := Matrix.of fun a b =>
    ∏ j, table (residue (cs j)) (p j (a j)) (p j (b j))
  let v : Matrix (Index cs) (Index cs) ℚ := Matrix.of fun a b => ∏ j, inv j (a j) (b j)
  have leftInv : v*m=1 := by
    ext a b
    change (∑ i : Index cs, (∏ j, inv j (a j) (i j)) *
      ∏ j, table (residue (cs j)) (p j (i j)) (p j (b j)))=_
    simp_rw [←Finset.prod_mul_distrib]
    rw [←Fintype.prod_sum (fun (j : Fin k) (i : Fin (width (cs j))) =>
      inv j (a j) i * table (residue (cs j)) (p j i) (p j (b j)))]
    have each (j : Fin k) : (∑ i, inv j (a j) i * table (residue (cs j)) (p j i) (p j (b j))) =
        if a j=b j then 1 else 0 := by
      exact congrArg (fun M : Matrix (Fin (width (cs j))) (Fin (width (cs j))) ℚ => M (a j) (b j)) (ok j)
    simp_rw [each]
    rw [Fintype.prod_ite_zero,Finset.prod_const_one,Matrix.one_apply]
    simp only [funext_iff]
    by_cases same : ∀ j, a j=b j <;> simp [same]
  have le := SlotCutFactors.sample (windows cs) (fun a => drawLeft (chooseState a))
    (fun b => drawRight (chooseState b)) m (by
      intro a b
      rw [←ConcentricSlotFormula.spec]
      have eq := (realises cs (chooseState a) (chooseState b)).symm
      cases accept : ConcentricSlotFormula.accepts cs (Fin.append (drawLeft (chooseState a)) (drawRight (chooseState b))) <;>
        simpa only [accept,Bool.false_eq_true,ite_false,ite_true,m,chooseState,Matrix.of_apply] using eq) h
  have bound := (Matrix.rank_mul_le_right v m).trans le
  simpa only [leftInv,Matrix.rank_one,card] using bound

theorem zero_count (k : ℕ) : count (fun _ : Fin k => 0)=25^k := by simp [count,width]

end D5.S3.Geometry.AngularReadouts.ConcentricSlotRank
