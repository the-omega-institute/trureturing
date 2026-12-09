/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronVNP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronVNP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The grid family parameterized by six squared lengths of a single tetrahedron and one scalar per edge lies in rational VNP with the same Boolean address certificate. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronWitness

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronVNP
set_option autoImplicit false

open GridIncidence GridPortPartition GridEdgeProjection MvPolynomial
open KleinOctantSATTetrahedronWitness KleinOctantSATTetrahedronPolynomial
open KleinOctantSATCoordinateWitness (Bits)

private noncomputable def relabel (q : ℕ) : Input q → Inputs q ⊕ Fin (Fintype.card (Bits q)) :=
  Sum.map id (Fintype.equivFin (Bits q))

noncomputable def summand (q : ℕ) : MvPolynomial (Inputs q ⊕ Fin (Fintype.card (Bits q))) ℚ :=
  (verifier q).eval C (X ∘ relabel q)

theorem summand_size (q : ℕ) :
    Nc.CSize (summand q) (4*(7389181*Fintype.card (EdgeId q))+1) (141*Fintype.card (EdgeId q)) := by
  obtain ⟨g,d⟩ := verifier_bounds q
  exact (SlotCircuitVNP.formula_size (verifier q) (relabel q)).mono (by omega) d

theorem sum_fin (q : ℕ) : family.poly q=∑ b : Fin (Fintype.card (Bits q)) → Bool,
    aeval (Sum.elim X (fun j => if b j then 1 else 0)) (summand q) := by
  classical
  change KleinOctantSATTetrahedronPolynomial.polynomial q=_
  rw [←sum_boolean]
  let f := Fintype.equivFin (Bits q)
  apply Fintype.sum_equiv (f.arrowCongr (Equiv.refl Bool))
  intro b
  rw [summand,SlotCircuitVNP.formula_subst]
  apply congrArg ((verifier q).eval C)
  funext a
  cases a with
  | inl t => rfl
  | inr t =>
    change (if b t then 1 else 0)=(if b (f.symm (f t)) then 1 else 0)
    rw [f.symm_apply_apply]

theorem member : family ∈ Statement.VNP ℚ := by
  refine ⟨fun q => Fintype.card (Bits q),summand,⟨4000000000000000,?_⟩,sum_fin⟩
  intro q
  have edges := edge_bound q
  have bits := witness_length q
  change Fintype.card (Bits q) ≤ _ at bits
  have lim := KleinOctantSATCoordinateVNP.quadratic_budget q
  ring_nf at lim edges bits
  have sz := summand_size q
  refine ⟨?_,sz.2.trans (by omega),sz.1.mono (by omega)⟩
  change Fintype.card (Inputs q ⊕ Fin (Fintype.card (Bits q)))≤_
  rw [Fintype.card_sum,Fintype.card_fin,show Fintype.card (Inputs q)=Fintype.card (EdgeId q)+6 from Fintype.card_sum.trans (by rw [Fintype.card_fin])]
  omega



end D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronVNP
