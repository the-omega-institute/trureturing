/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronWitness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six shared length variables and the edge scalars admit a Boolean witness with at most 7389181 binary gates and formal degree 141 per edge. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronFormula

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronWitness
set_option autoImplicit false

open TwoSquareTransfer GridIncidence GridPortPartition GridEdgeProjection BooleanLookupFormula
open KleinOctantSATTetrahedronPolynomial MvPolynomial
open KleinOctantSATCoordinateWitness (Bits selectBit encode bit_bounds eval_bit assignment)
open scoped Classical
variable {q : ℕ}

abbrev Input (q : ℕ) := Inputs q ⊕ KleinOctantSATCoordinateWitness.Bits q
private def lengthVar (k : Fin 6) : Input q := .inl (.inr k)

private noncomputable def factor (e : EdgeId q) : Formula (Input q) :=
  Formula.lookup 6 (selectBit (recordEnds e).1) fun u =>
    Formula.lookup 6 (selectBit (recordEnds e).2) fun v =>
      KleinOctantSATTetrahedronFormula.factor lengthVar (.inl (.inl e))
        (addressBits.symm u) (addressBits.symm v)

noncomputable def verifier (q : ℕ) : Formula (Input q) :=
  Formula.product (Finset.univ.toList.map (@factor q))

private theorem factor_bounds (e : EdgeId q) : (factor e).gates≤7389180 ∧ (factor e).degree≤141 := by
  let row (u v : Fin 6 → Bool) := KleinOctantSATTetrahedronFormula.factor lengthVar (.inl (.inl e))
    (addressBits.symm u) (addressBits.symm v)
  have inner u := Formula.lookup_bounds 6 (selectBit (recordEnds e).2) (row u) 1800 129
    (bit_bounds _) (fun _ => KleinOctantSATTetrahedronFormula.bounds ..)
  have h := Formula.lookup_bounds 6 (selectBit (recordEnds e).1)
    (fun u => Formula.lookup 6 (selectBit (recordEnds e).2) (row u)) 115452 135
    (bit_bounds _) (fun u => by have h := inner u; constructor <;> omega)
  change (factor e).gates + 4 ≤ 64*(115452+4) ∧ (factor e).degree ≤ 141 at h
  omega

theorem verifier_bounds (q : ℕ) : (verifier q).gates≤7389181*Fintype.card (EdgeId q) ∧
    (verifier q).degree≤141*Fintype.card (EdgeId q) := by
  have h := Formula.product_bounds (Finset.univ.toList.map (@factor q)) 7389180 141 (by
    intro f hf
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hf
    exact factor_bounds e)
  simpa only [verifier,List.length_map,Finset.length_toList,Finset.card_univ] using h

theorem sum_boolean (q : ℕ) : (∑ b : Bits q → Bool, (verifier q).eval C (assignment b)) = KleinOctantSATTetrahedronPolynomial.polynomial q := by
  let E := ((Equiv.refl (Active q)).arrowCongr addressBits).trans (Equiv.curry _ _ _).symm
  apply Eq.symm
  apply Fintype.sum_equiv E
  intro h
  change _ = (verifier q).eval C (assignment (encode h))
  rw [verifier,Formula.eval_product,List.map_map,Finset.prod_map_toList]
  apply Finset.prod_congr rfl
  intro e _
  simp only [Function.comp_apply,factor]
  rw [Formula.eval_lookup _ _ _ _ _ _ (eval_bit h (recordEnds e).1)]
  rw [Formula.eval_lookup _ _ _ _ _ _ (eval_bit h (recordEnds e).2),KleinOctantSATTetrahedronFormula.eval_factor]
  simp only [Equiv.symm_apply_apply]
  rfl



end D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronWitness
