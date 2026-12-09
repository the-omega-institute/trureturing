/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCoordinateWitness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCoordinateWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A Boolean sum of division-free rational formulas equals the cleared coordinate polynomial. The verifier has polynomial gate count and degree and its specialized sum is exactly the permanent. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateFormula
import D5.S3.Geometry.AngularReadouts.GridBooleanWitness

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateWitness
set_option autoImplicit false

open TwoSquareTransfer GridIncidence GridPortPartition GridEdgeProjection BooleanLookupFormula
open KleinOctantSATCoordinateClearing KleinOctantSATCoordinateFormula MvPolynomial
open scoped Classical
variable {q : ℕ}

abbrev Bits (q : ℕ) := GridBooleanWitness.Bits q
abbrev Input (q : ℕ) := Physical q ⊕ Bits q

noncomputable def selectBit {σ : Type} (v : VertexName q) (k : Fin 6) : Formula (σ ⊕ Bits q) :=
  match coordinate v with
  | some s => .var (.inr (s,k))
  | none => .scalar (if addressBits 0 k then 1 else 0)

private def coordinateVar (e : EdgeId q) (b : Bool) (i : Address) (k : Fin 3) : Input q :=
  .inl (.inr (e,b,i,k))

private noncomputable def factor (e : EdgeId q) : Formula (Input q) :=
  Formula.lookup 6 (selectBit (recordEnds e).1) fun u =>
    Formula.lookup 6 (selectBit (recordEnds e).2) fun v =>
      localEntry (.inl (.inl e)) (coordinateVar e false) (coordinateVar e true)
        (addressBits.symm u) (addressBits.symm v)

noncomputable def verifier (q : ℕ) : Formula (Input q) :=
  Formula.product (Finset.univ.toList.map (@factor q))

theorem bit_bounds {σ : Type} (v : VertexName q) (k : Fin 6) :
    (selectBit (σ:=σ) v k).gates=0 ∧ (selectBit (σ:=σ) v k).degree≤1 := by
  unfold selectBit
  cases coordinate v <;> simp [Formula.gates,Formula.degree]

private theorem factor_bounds (e : EdgeId q) : (factor e).gates≤3293180 ∧ (factor e).degree≤269 := by
  let row (u v : Fin 6 → Bool) := localEntry (.inl (.inl e)) (coordinateVar e false) (coordinateVar e true)
    (addressBits.symm u) (addressBits.symm v)
  have inner u := Formula.lookup_bounds 6 (selectBit (recordEnds e).2) (row u) 800 257
    (bit_bounds _) (fun _ => local_bounds ..)
  have h := Formula.lookup_bounds 6 (selectBit (recordEnds e).1)
    (fun u => Formula.lookup 6 (selectBit (recordEnds e).2) (row u)) 51452 263
    (bit_bounds _) (fun u => by have h := inner u; constructor <;> omega)
  change (factor e).gates + 4 ≤ 64*(51452+4) ∧ (factor e).degree ≤ 269 at h
  omega

theorem verifier_bounds (q : ℕ) : (verifier q).gates≤3293181*Fintype.card (EdgeId q) ∧
    (verifier q).degree≤269*Fintype.card (EdgeId q) := by
  have h := Formula.product_bounds (Finset.univ.toList.map (@factor q)) 3293180 269 (by
    intro f hf
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hf
    exact factor_bounds e)
  simpa only [verifier,List.length_map,Finset.length_toList,Finset.card_univ] using h

noncomputable def assignment {σ : Type} (b : Bits q → Bool) : σ ⊕ Bits q → MvPolynomial σ ℚ :=
  Sum.elim X (fun k => if b k then 1 else 0)

noncomputable def values (b : Bits q → Bool) : Input q → MvPolynomial (Physical q) ℚ := assignment b

noncomputable def encode (h : Active q → Address) (s : Bits q) : Bool := addressBits (h s.1) s.2

theorem eval_bit {σ : Type} (h : Active q → Address) (v : VertexName q) (k : Fin 6) :
    (selectBit (σ:=σ) v k).eval C (assignment (encode h)) = if addressBits (addressAt h v) k then 1 else 0 := by
  rw [addressAt_coordinate]
  unfold selectBit
  cases hv : coordinate v with
  | none => cases hb : addressBits 0 k <;> simp [Formula.eval,hb]
  | some s => rfl

theorem sum_boolean (q : ℕ) : (∑ b : Bits q → Bool, (verifier q).eval C (values b)) = KleinOctantSATCoordinateClearing.polynomial q := by
  let E := ((Equiv.refl (Active q)).arrowCongr addressBits).trans (Equiv.curry _ _ _).symm
  apply Eq.symm
  apply Fintype.sum_equiv E
  intro h
  change _ = (verifier q).eval C (values (encode h))
  rw [verifier,Formula.eval_product,List.map_map,Finset.prod_map_toList]
  apply Finset.prod_congr rfl
  intro e _
  simp only [Function.comp_apply,factor,values]
  rw [Formula.eval_lookup _ _ _ _ _ _ (eval_bit h (recordEnds e).1)]
  rw [Formula.eval_lookup _ _ _ _ _ _ (eval_bit h (recordEnds e).2),local_eval]
  simp only [Equiv.symm_apply_apply]
  rfl

theorem input_count (q : ℕ) : Fintype.card (Physical q)=385*Fintype.card (EdgeId q) := by
  simp only [Physical,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Address,Fintype.card_fin]
  omega


end D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateWitness
