/- GID: D5/S3/Geometry/AngularReadouts/GridBooleanWitness
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/GridBooleanWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A bounded division-free formula on edge variables and Boolean vertex bits sums to the actual angular edge polynomial. -/
import D5.S3.Geometry.AngularReadouts.BooleanLookupFormula
import D5.S3.Geometry.AngularReadouts.GridEdgeProjection
import Mathlib.Algebra.MvPolynomial.CommRing

namespace D5.S3.Geometry.AngularReadouts.GridBooleanWitness
open D5.S3.Geometry.AngularReadouts
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open GridPortPartition GridEdgeProjection GridIncidence BooleanLookupFormula MvPolynomial
open scoped Classical
set_option autoImplicit false
variable {n : ℕ}

abbrev Bits (n : ℕ) := Active n × Fin 6
abbrev Input (n : ℕ) := EdgeId n ⊕ Bits n

private noncomputable def bit (v : VertexName n) (k : Fin 6) : Formula (Input n) :=
  match coordinate v with
  | some s => .var (.inr (s,k))
  | none => .scalar (if addressBits 0 k then 1 else 0)

private def kernel (i j : Address) := coupling 2 i j - 1

private noncomputable def table (l r : VertexName n) : Formula (Input n) :=
  Formula.lookup 6 (bit l) fun u => Formula.lookup 6 (bit r) fun v =>
    .scalar (kernel (addressBits.symm u) (addressBits.symm v))

private noncomputable def factor (e : EdgeId n) : Formula (Input n) :=
  .add (.scalar 1) (.mul (.sub (.var (.inl e)) (.scalar 1)) (table (recordEnds e).1 (recordEnds e).2))

noncomputable def witness (n : ℕ) : Formula (Input n) :=
  Formula.product (Finset.univ.toList.map (@factor n))

private theorem bit_bounds (v : VertexName n) (k : Fin 6) :
    (bit v k).gates = 0 ∧ (bit v k).degree ≤ 1 := by
  unfold bit
  cases coordinate v <;> simp [Formula.gates,Formula.degree]

private theorem factor_bounds (e : EdgeId n) : (factor e).gates ≤ 16383 ∧ (factor e).degree ≤ 13 := by
  let l := (recordEnds e).1
  let r := (recordEnds e).2
  let row (u v : Fin 6 → Bool) : Formula (Input n) := .scalar (kernel (addressBits.symm u) (addressBits.symm v))
  have inner u := Formula.lookup_bounds 6 (bit r) (row u) 0 0 (bit_bounds r) (fun _ => ⟨by rfl,by rfl⟩)
  have top := Formula.lookup_bounds 6 (bit l) (fun u => Formula.lookup 6 (bit r) (row u)) 252 6
    (bit_bounds l) (fun u => by have h := inner u; constructor <;> omega)
  change (table l r).gates + 4 ≤ 64*(252+4) ∧ (table l r).degree ≤ 6+6 at top
  change 0 + ((0+0+1)+(table l r).gates+1)+1 ≤ 16383 ∧ max 0 (max 1 0 + (table l r).degree) ≤ 13
  omega

theorem witness_bounds (n : ℕ) : (witness n).gates ≤ 16384*Fintype.card (EdgeId n) ∧
    (witness n).degree ≤ 13*Fintype.card (EdgeId n) := by
  classical
  let es := (Finset.univ : Finset (EdgeId n)).toList
  have ok (f : Formula (Input n)) (hf : f ∈ es.map factor) : f.gates ≤ 16383 ∧ f.degree ≤ 13 := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hf
    exact factor_bounds e
  simpa only [witness,es,List.length_map,Finset.length_toList,Finset.card_univ] using
    Formula.product_bounds (es.map factor) 16383 13 ok

private theorem interpreted_degree {σ : Type*} (f : Formula σ) :
    (f.eval (C : ℚ →+* MvPolynomial σ ℚ) X).totalDegree ≤ f.degree := by
  induction f with
  | scalar q => simp [Formula.eval,Formula.degree]
  | var i => simp [Formula.eval,Formula.degree]
  | add a b ha hb => exact (totalDegree_add _ _).trans (max_le_max ha hb)
  | sub a b ha hb => exact (totalDegree_sub _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact (totalDegree_mul _ _).trans (Nat.add_le_add ha hb)

theorem polynomial_degree (n : ℕ) :
    ((witness n).eval (C : ℚ →+* MvPolynomial (Input n) ℚ) X).totalDegree ≤ 13*Fintype.card (EdgeId n) :=
  (interpreted_degree _).trans (witness_bounds n).2

/-- Edge variables stay symbolic when a Boolean witness is supplied. -/
noncomputable def inputs (b : Bits n → Bool) : Input n → MvPolynomial (EdgeId n) ℚ :=
  Sum.elim X (fun k => if b k then 1 else 0)

private noncomputable def encode (h : Active n → Address) (s : Bits n) : Bool := addressBits (h s.1) s.2

private theorem eval_bit (h : Active n → Address) (v : VertexName n) (k : Fin 6) :
    (bit v k).eval C (inputs (encode h)) = if addressBits (addressAt h v) k then 1 else 0 := by
  rw [addressAt_coordinate]
  unfold bit
  cases hv : coordinate v with
  | none => cases hb : addressBits 0 k <;> simp [Formula.eval,hb]
  | some s => rfl

theorem eval_witness (h : Active n → Address) :
    (witness n).eval C (inputs (encode h)) = ∏ e : EdgeId n, (1+
      (X e-1)*C (kernel (addressAt h (recordEnds e).1) (addressAt h (recordEnds e).2))) := by
  rw [witness,Formula.eval_product,List.map_map,Finset.prod_map_toList]
  apply Finset.prod_congr rfl
  intro e _
  simp only [Function.comp_apply,factor,Formula.eval,inputs,Sum.elim_inl,map_one]
  congr 2
  change (table (recordEnds e).1 (recordEnds e).2).eval C (inputs (encode h)) = _
  unfold table
  rw [Formula.eval_lookup _ _ _ _ _ _ (eval_bit h (recordEnds e).1)]
  rw [Formula.eval_lookup _ _ _ _ _ _ (eval_bit h (recordEnds e).2)]
  simp [Formula.eval]

theorem sum_boolean (n : ℕ) : (∑ b : Bits n → Bool, (witness n).eval C (inputs b)) =
    GridEdgeProjection.polynomial n := by
  let E := ((Equiv.refl (Active n)).arrowCongr addressBits).trans (Equiv.curry _ _ _).symm
  apply Eq.symm
  apply Fintype.sum_equiv E
  intro h
  exact (eval_witness h).symm

end D5.S3.Geometry.AngularReadouts.GridBooleanWitness
