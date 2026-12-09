/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCoordinateVNP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCoordinateVNP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The calibrated Cartesian family belongs to rational VNP in the division-free circuit model. Variable-or-constant specialization transfers any circuit for it to the permanent at the same size. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateWitness
import D5.S3.Geometry.AngularReadouts.SlotCircuitVNP
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateVNP
set_option autoImplicit false

open TwoSquareTransfer GridIncidence GridPortPartition GridEdgeProjection
open KleinOctantSATCoordinateClearing KleinOctantSATCoordinateWitness MvPolynomial
noncomputable def family : Statement.Family ℚ where
  vars := Physical
  fin q := inferInstanceAs (Fintype (Physical q))
  poly := KleinOctantSATCoordinateClearing.polynomial

private noncomputable def relabel (q : ℕ) : Input q → Physical q ⊕ Fin (Fintype.card (Bits q)) :=
  Sum.map id (Fintype.equivFin (Bits q))

noncomputable def summand (q : ℕ) : MvPolynomial (Physical q ⊕ Fin (Fintype.card (Bits q))) ℚ :=
  (verifier q).eval C (X ∘ relabel q)

theorem summand_size (q : ℕ) :
    Nc.CSize (summand q) (4*(3293181*Fintype.card (EdgeId q))+1) (269*Fintype.card (EdgeId q)) := by
  obtain ⟨g,d⟩ := verifier_bounds q
  exact (SlotCircuitVNP.formula_size (verifier q) (relabel q)).mono (by omega) d

theorem sum_fin (q : ℕ) : family.poly q=∑ b : Fin (Fintype.card (Bits q)) → Bool,
    aeval (Sum.elim X (fun j => if b j then 1 else 0)) (summand q) := by
  classical
  change KleinOctantSATCoordinateClearing.polynomial q=_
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

theorem quadratic_budget (q : ℕ) : 10^15*(q+1)^2 ≤ q^(4*10^15)+4*10^15 := by
  by_cases h : q≤1
  · exact (show 10^15*(q+1)^2≤4*10^15 by interval_cases q <;> decide).trans (Nat.le_add_left ..)
  · have coeff : 4*10^15≤q^52 := (show 4*10^15≤2^52 by decide).trans (Nat.pow_le_pow_left (by omega) _)
    calc
      _ ≤ (4*10^15)*q^2 := by nlinarith [Nat.mul_le_mul (show q+1≤2*q by omega) (show q+1≤2*q by omega)]
      _ ≤ q^52*q^2 := Nat.mul_le_mul_right _ coeff
      _ = q^(52+2) := (pow_add ..).symm
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (show 52+2≤4*10^15 by decide)).trans (Nat.le_add_right ..)

theorem member : family ∈ Statement.VNP ℚ := by
  refine ⟨fun q => Fintype.card (Bits q),summand,⟨4000000000000000,?_⟩,sum_fin⟩
  intro q
  have edges := edge_bound q
  have bits := witness_length q
  change Fintype.card (Bits q) ≤ _ at bits
  have vars := input_count q
  have lim := quadratic_budget q
  ring_nf at lim edges bits
  have sz := summand_size q
  refine ⟨?_,sz.2.trans (by omega),sz.1.mono (by omega)⟩
  change Fintype.card (Physical q ⊕ Fin (Fintype.card (Bits q)))≤_
  rw [Fintype.card_sum,Fintype.card_fin,vars]
  omega

def leaves (q : ℕ) : Physical q → Cell q ⊕ ℚ :=
  Sum.elim (fun e => (label e).swap) (fun (_,_,i,k) => .inr (KleinOctantSATPivotCoordinates.native i k))

theorem size_transfer {q s : ℕ} (h : Statement.Computes (family.poly q) s) :
    Statement.Computes (Statement.perm ℚ q) s := by
  have image : OmegaMatching.leaf ∘ leaves q = project (q:=q) := by
    funext a
    rcases a with e|⟨e,b,i,k⟩
    · simp only [Function.comp_apply,leaves,project,GridEdgeProjection.substitution,Sum.elim_inl]
      cases label e <;> rfl
    · rfl
  have t := OmegaMatching.computes_project (leaves q) h
  rw [image,←aeval_eq_bind₁] at t
  change Statement.Computes (eval₂Hom C project (KleinOctantSATCoordinateClearing.polynomial q)) s at t
  rw [project_permanent] at t
  simpa only [Statement.perm,Matrix.permanent,Matrix.of_apply] using t


end D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateVNP
