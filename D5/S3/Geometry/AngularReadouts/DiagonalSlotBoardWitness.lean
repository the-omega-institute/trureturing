/- GID: D5/S3/Geometry/AngularReadouts/DiagonalSlotBoardWitness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/DiagonalSlotBoardWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A Boolean sum of division-free formulas on just the diagonal frame variables equals the same family projecting to the permanent. -/
import D5.S3.Geometry.AngularReadouts.DiagonalSlotBoard
import D5.S3.Geometry.AngularReadouts.FreeSlotBooleanWitness

namespace D5.S3.Geometry.AngularReadouts.DiagonalSlotBoardWitness
open BooleanLookupFormula FreeSlotPolynomial FreeSlotBooleanWitness IntervalTape
open MvPolynomial (X C aeval)
set_option autoImplicit false
variable {n : ℕ}

private abbrev Input (n : ℕ) := Fin n ⊕ Bits n
private def leaf : ((Fin n × Name) ⊕ Bits n) → Formula (Input n)
  | .inl (i,s) => if s=name (0,0) then .var (.inl i) else .scalar 1
  | .inr b => .var (.inr b)

private def restrictFormula : Expr n → Formula (Input n)
  | .var i => leaf i
  | .scalar q => .scalar q
  | .add a b => .add (restrictFormula a) (restrictFormula b)
  | .sub a b => .sub (restrictFormula a) (restrictFormula b)
  | .mul a b => .mul (restrictFormula a) (restrictFormula b)

private theorem bounds (f : Expr n) :
    (restrictFormula f).gates=f.gates ∧ (restrictFormula f).degree≤f.degree := by
  induction f with
  | var i =>
    rcases i with ⟨i,s⟩|b
    · by_cases h : s=name (0,0) <;> simp [restrictFormula,leaf,h,Formula.gates,Formula.degree]
    · exact ⟨rfl,le_rfl⟩
  | scalar q => exact ⟨rfl,le_rfl⟩
  | add a b ha hb | sub a b ha hb =>
    exact ⟨by simp [restrictFormula,Formula.gates,ha.1,hb.1], max_le_max ha.2 hb.2⟩
  | mul a b ha hb =>
    exact ⟨by simp [restrictFormula,Formula.gates,ha.1,hb.1], Nat.add_le_add ha.2 hb.2⟩

noncomputable def inputs (b : Bits n → Bool) : Input n → MvPolynomial (Fin n) ℚ :=
  Sum.elim X (fun k => if b k then 1 else 0)

private theorem interpreted (b : Bits n → Bool) (f : Expr n) :
    (restrictFormula f).eval C (inputs b)=
    aeval (DiagonalSlotPolynomial.assign X) (f.eval C (FreeSlotBooleanWitness.inputs b)) := by
  induction f with
  | var i =>
    rcases i with ⟨i,s⟩|bit
    · by_cases h : s=name (0,0) <;>
        simp [restrictFormula,leaf,Formula.eval,inputs,FreeSlotBooleanWitness.inputs,DiagonalSlotPolynomial.assign,h]
    · cases h : b bit <;> simp [restrictFormula,leaf,Formula.eval,inputs,FreeSlotBooleanWitness.inputs,h]
  | scalar q => simp [restrictFormula,Formula.eval]
  | add a b ha hb | sub a b ha hb | mul a b ha hb => simp [restrictFormula,Formula.eval,ha,hb]

def witness (n : ℕ) (ws : List Window) := restrictFormula (FreeSlotBooleanWitness.verifier n ws)

theorem boolean_sum (m : ℕ) (ws : List Window) :
    DiagonalSlotPolynomial.marked (3*m) (SlotVisibleFrame.compile m ws) =
      ∑ b : Bits (3*m) → Bool, (witness (3*m) (SlotVisibleFrame.compile m ws)).eval C (inputs b) := by
  unfold DiagonalSlotPolynomial.marked witness
  rw [FreeSlotBooleanWitness.boolean_sum,map_sum]
  exact Finset.sum_congr rfl (fun b _ => (interpreted b _).symm)

theorem family_witness (k : ℕ) :
    let n := 3*(2*DiagonalSlotBoard.interactions k)
    let ws := DiagonalSlotBoard.rawWindows k
    let f := witness n ws
    DiagonalSlotBoard.family k=(∑ b : Bits n → Bool, f.eval C (inputs b)) ∧
      Fintype.card (Bits n)=4*(n+1) ∧ f.gates≤17466*n+1021*ws.length+63 ∧
      f.degree≤13*n+8*ws.length+4 := by
  dsimp only
  refine ⟨boolean_sum _ _,witness_bits _,?_,?_⟩
  · exact (bounds _).1.le.trans (cost _ _).1
  · exact (bounds _).2.trans (cost _ _).2

end D5.S3.Geometry.AngularReadouts.DiagonalSlotBoardWitness
