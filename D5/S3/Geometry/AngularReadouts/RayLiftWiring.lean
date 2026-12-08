/- GID: D5/S3/Geometry/AngularReadouts/RayLiftWiring
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RayLiftWiring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Primitive lift formulas read bounded-width coordinate and carry bits directly from the rectangular witness, including parity selection and overflow. -/
import D5.S3.Geometry.AngularReadouts.RayColumnFormula
import D5.S3.Geometry.AngularReadouts.RayTableauBits

namespace D5.S3.Geometry.AngularReadouts.RayLiftWiring
open BlueprintRayAddress BinaryLiftTrace RayTableauBits PrimitiveLiftParity BooleanLookupFormula
set_option autoImplicit false
variable {n : ℕ} {R : Type*} [CommRing R]

abbrev Expr (n : ℕ) := Formula (Index n)
def assign (b : Index n → Bool) (i : Index n) : R := if b i then 1 else 0

def field (i : Fin (3*n+1)) (a : Fin 3) (j : ℕ) : Expr n :=
  if h : j<3*n+2 then .var (.inr (.inl (i,a,⟨j,h⟩))) else .scalar 0

theorem field_eval (b : Index n → Bool) (c : ℚ →+* R) (i : Fin (3*n+1)) (a : Fin 3) (j : ℕ) :
    (field i a j).eval c (assign b)=if ((readState b i a).val.testBit j) then 1 else 0 := by
  by_cases h : j<3*n+2
  · have e := congrFun (unpacked (fun u => b (.inr (.inl (i,a,u))))) ⟨j,h⟩
    change (readState b i a).val.testBit j=_ at e
    simp [field,h,Formula.eval,assign,e]
  · have bound := (readState b i a).isLt.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt h))
    simp [field,h,Formula.eval,Nat.testBit_lt_two_pow bound]

private def source (d : Fin 4) (a k : Fin 3) : Option (Fin 3) :=
  match coord (operands d (1,2,3) a) k with
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2
  | _ => none

private theorem source_spec (d : Fin 4) (p : Ray) (a k : Fin 3) :
    coord (operands d p a) k=((source d a k).map (coord p)).getD 0 := by
  fin_cases d <;> fin_cases a <;> fin_cases k <;> rfl

private def operand (i : Fin (3*n)) (d : Fin 4) (a k : Fin 3) (j : ℕ) : Expr n :=
  ((source d a k).map (fun u => field i.succ u j)).getD (.scalar 0)

private theorem operand_eval (b : Index n → Bool) (c : ℚ →+* R) (i : Fin (3*n))
    (d : Fin 4) (a k : Fin 3) (j : ℕ) :
    (operand i d a k j).eval c (assign b)=
      if (coord (operands d (ray (readState b i.succ)) a) k).testBit j then 1 else 0 := by
  rw [source_spec]
  cases h : source d a k with
  | none => simp [operand,h,Formula.eval]
  | some u => simpa [operand,h,coord_ray] using field_eval b c i.succ u j

private def resultBit (i : Fin (3*n)) (a : Fin 3) : Bool → ℕ → Expr n
  | false,j => field i.castSucc a j
  | true,0 => .scalar 0
  | true,j+1 => field i.castSucc a j

private theorem result_eval (b : Index n → Bool) (c : ℚ →+* R) (i : Fin (3*n))
    (a : Fin 3) (h : Bool) (j : ℕ) :
    (resultBit i a h j).eval c (assign b)=
      if (((if h then 2 else 1)*(readState b i.castSucc a).val).testBit j) then 1 else 0 := by
  cases h
  · simpa [resultBit] using field_eval b c i.castSucc a j
  · cases j with
    | zero => simp [resultBit,Formula.eval,Nat.testBit_eq_decide_div_mod_eq]
    | succ j => simpa [resultBit,Nat.testBit_succ] using field_eval b c i.castSucc a j

private def carryLeaf (i : Fin (3*n)) (a : Fin 3) (k : Fin (3*n+4)) (j : Fin 2) : Expr n :=
  .var (.inr (.inr ((i,a,k),j)))

private theorem carry_eval (b : Index n → Bool) (ok : regular b) (c : ℚ →+* R)
    (i : Fin (3*n)) (a : Fin 3) (k : Fin (3*n+4)) (j : Fin 2) :
    (carryLeaf i a k j).eval c (assign b)=
      if (readCarries b i a k).val.testBit j then 1 else 0 := by
  have e := congrFun (canonical_bits b ok) (.inr (.inr ((i,a,k),j)))
  change (readCarries b i a k).val.testBit j=_ at e
  simp [carryLeaf,Formula.eval,assign,e]

private def wires (i : Fin (3*n)) (d : Fin 4) (half : Bool) (a : Fin 3)
    (j : Fin (3*n+3)) : Fin 8 → Expr n :=
  ![operand i d a 0 j,operand i d a 1 j,operand i d a 2 j,resultBit i a half j,
    carryLeaf i a j.castSucc 0,carryLeaf i a j.castSucc 1,carryLeaf i a j.succ 0,carryLeaf i a j.succ 1]

private theorem wired (b : Index n → Bool) (ok : regular b) (c : ℚ →+* R) (i : Fin (3*n))
    (d : Fin 4) (half : Bool) (a : Fin 3) (j : Fin (3*n+3)) (k : Fin 8) :
    let p := operands d (ray (readState b i.succ)) a
    ((wires i d half a j k).eval c (assign b)) =
      if RayColumnFormula.sample p.1 p.2.1 p.2.2
        ((if half then 2 else 1)*(readState b i.castSucc a).val) (readCarries b i a) j k then 1 else 0 := by
  fin_cases k
  · exact operand_eval b c i d a 0 j
  · exact operand_eval b c i d a 1 j
  · exact operand_eval b c i d a 2 j
  · exact result_eval b c i a half j
  all_goals exact carry_eval b ok c i a _ _

private def parity (d : Fin 4) (x : Fin 3 → Bool) :=
  decide (d=0 ∧ x 0=x 1 ∧ x 1=x 2)

private theorem low_bit (a b : ℕ) : a.testBit 0=b.testBit 0 ↔ a%2=b%2 := by
  simp only [Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,decide_eq_decide]
  omega

private theorem parity_spec (d : Fin 4) (p : Ray) :
    parity d (fun a => (coord p a).testBit 0)=halve d p := by
  apply Bool.eq_iff_iff.mpr
  simp only [parity,halve,decide_eq_true_eq,low_bit]
  rfl

def row (i : Fin (3*n)) (d : Fin 4) (a : Fin 3) : Expr n :=
  Formula.lookup 3 (fun u => field i.succ u 0)
    (fun x => RayColumnFormula.addCheck (3*n+2) (wires i d (parity d x) a))

open scoped Classical in
theorem row_eval (b : Index n → Bool) (ok : regular b) (c : ℚ →+* R)
    (i : Fin (3*n)) (d : Fin 4) (a : Fin 3) :
    let p := ray (readState b i.succ)
    let v := operands d p a
    (row i d a).eval c (assign b)=if RayBinaryColumns.Columns (3*n+3) v.1 v.2.1 v.2.2
      ((if halve d p then 2 else 1)*(readState b i.castSucc a).val) (readCarries b i a) then 1 else 0 := by
  dsimp only
  let p := ray (readState b i.succ)
  rw [row,Formula.eval_lookup _ _ _ _ _ (fun u => (coord p u).testBit 0)
    (fun u => by simpa [p,coord_ray] using field_eval b c i.succ u 0),parity_spec]
  exact RayColumnFormula.correct _ _ _ _ _ _ _ _ _ (wired b ok c i d _ a)

private def Leaf (f : Expr n) := f.gates=0 ∧ f.degree≤1
private theorem field_leaf (i : Fin (3*n+1)) (a : Fin 3) (j : ℕ) : Leaf (field i a j) := by
  unfold field; split <;> exact ⟨rfl,by first | exact le_rfl | exact Nat.zero_le _⟩
private theorem operand_leaf (i : Fin (3*n)) (d : Fin 4) (a k : Fin 3) (j : ℕ) :
    Leaf (operand i d a k j) := by
  cases h : source d a k <;> simp only [operand,h,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some]
  · exact ⟨rfl,Nat.zero_le _⟩
  · exact field_leaf ..
private theorem result_leaf (i : Fin (3*n)) (a : Fin 3) (half : Bool) (j : ℕ) : Leaf (resultBit i a half j) := by
  cases half <;> cases j <;> first | exact field_leaf .. | exact ⟨rfl,Nat.zero_le _⟩

theorem row_bounds (i : Fin (3*n)) (d : Fin 4) (a : Fin 3) :
    (row i d a).gates≤8200*(3*n+3) ∧ (row i d a).degree≤8*(3*n+3)+3 := by
  have leaves (h : Bool) (j : Fin (3*n+3)) (k : Fin 8) : Leaf (wires i d h a j k) := by
    fin_cases k <;> first | exact operand_leaf .. | exact result_leaf .. | exact ⟨rfl,le_rfl⟩
  have small (x : Fin 3 → Bool) := RayColumnFormula.bounds _ (wires i d (parity d x) a) (leaves _)
  have bound := Formula.lookup_bounds 3 (fun u => field i.succ u 0)
    (fun x => RayColumnFormula.addCheck (3*n+2) (wires i d (parity d x) a)) _ _
    (fun u => field_leaf ..) small
  exact ⟨by unfold row; omega,by unfold row; omega⟩

end D5.S3.Geometry.AngularReadouts.RayLiftWiring
