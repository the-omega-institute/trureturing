/- GID: D5/S3/Geometry/AngularReadouts/BicliqueUnlistedPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliqueUnlistedPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The generic permanent projects from the same list-free reference windows using unit weights and matrix variables off the reference, with nine zero substitutions confined to the reference. -/
import D5.S3.Geometry.AngularReadouts.BicliqueUnlistedSAT
import D5.S3.Geometry.AngularReadouts.BicliqueReferenceWeights

namespace D5.S3.Geometry.AngularReadouts.BicliqueUnlistedPermanent
open BicliqueReferenceWindows BicliqueSupportWindows UnitBicliqueWindows BicliqueUnlistedSAT
open BicliqueClauseSelectors ThreeLiteralWireContraction ThreeLiteralPositiveRook MvPolynomial
open NineResidueReference StarQuotientWeights
set_option autoImplicit false
variable {n m d : ℕ} {R : Type} [CommSemiring R] [Algebra ℚ R]

def mark (w : Fin n → R) : Vertex (n+m) (m*6) → Z → R
  | .inl i,x => Sum.elim (fun v => if x=2 then w v else 1) (fun _ => 1) (finSumFinEquiv.symm i)
  | .inr _,_ => 1

open scoped Classical in
omit [Algebra ℚ R] in
private theorem old_entry (F : Formula n m) (w : Fin n → R) (i : Vertex (n+m) (m*6)) (x : Z) :
    BicliquePairPorts.assignment (columns F) (leafWeight w) (i,x) =
      if (palette F i).admits x then mark w i x else 0 := by
  classical
  simp only [palette_exact]
  cases i with
  | inr => rfl
  | inl i =>
    obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
    cases s <;> simp [BicliquePairPorts.assignment,leafWeight,mark,BicliquePositivePermanent.listed,BicliqueSelectorPorts.weight]
    split_ifs <;> simp_all

theorem polynomial (F : Formula n m) (w : Fin n → R) :
    aeval (BicliqueReferenceWeights.assignment (mark (m:=m) w)) (StarResiduePolynomial.polynomial (windows (instanceLabels F))) =
      aeval w (ThreeLiteralWitnessPolynomial.witnesses F) := by
  classical
  rw [← BicliqueClauseSelectors.polynomial,instanceLabels,BicliqueReferenceWeights.evaluate]
  simp only [StarResiduePolynomial.polynomial,map_sum,map_prod,aeval_X,old_entry,Finset.prod_ite_zero,Finset.mem_univ,true_implies]
  rw [← Finset.sum_filter]
  symm
  exact Finset.sum_subtype _ (fun _ => by simp) _

theorem permanent (A : Matrix (Fin d) (Fin d) R) :
    aeval (BicliqueReferenceWeights.assignment (mark (m:=Count d) (inputWeight A)))
      (StarResiduePolynomial.polynomial (windows (instanceLabels (formula d)))) = A.permanent :=
  (polynomial _ _).trans (positive_permanent A)

theorem generic_projection (d : ℕ) :
    let A := Matrix.of (fun i j : Fin d => (X (i,j) : MvPolynomial _ ℚ))
    let σ := BicliqueReferenceWeights.assignment (mark (m:=Count d) (inputWeight A))
    (∀ p, σ p=0 ∨ σ p=1 ∨ ∃ ij, σ p=X ij) ∧
      (Finset.univ.filter (fun p => σ p=0)).card=9 ∧
      aeval σ (StarResiduePolynomial.polynomial (windows (instanceLabels (formula d)))) = A.permanent := by
  classical
  dsimp only
  let A := Matrix.of (fun i j : Fin d => (X (i,j) : MvPolynomial _ ℚ))
  let σ := BicliqueReferenceWeights.assignment (mark (m:=Count d) (inputWeight A))
  have orig (i : Vertex (Vars d+Count d) (Count d*6)) (x : Z) :
      mark (inputWeight A) i x=1 ∨ ∃ ij, mark (inputWeight A) i x=X ij := by
    cases i with
    | inr => exact Or.inl rfl
    | inl i =>
      obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
      cases s with
      | inr => exact Or.inl (by simp [mark])
      | inl v =>
        simp only [mark,Equiv.symm_apply_apply,Sum.elim_inl]
        split
        · unfold inputWeight
          cases finSumFinEquiv.symm v with
          | inl t => exact Or.inr ⟨finProdFinEquiv.symm t,rfl⟩
          | inr => exact Or.inl rfl
        · exact Or.inl rfl
  have nz (i : Vertex (Vars d+Count d) (Count d*6)) (x : Z) : mark (inputWeight A) i x≠0 := by
    rcases orig i x with h|⟨ij,h⟩ <;> simp [h]
  have size : (Finset.univ.filter (fun p => σ p=0)).card=9 := by
    simp only [Finset.card_filter,Fintype.sum_prod_type,Fintype.sum_sum_type]
    rw [← finSumFinEquiv.sum_comp (fun i => ∑ x, if σ (.inl i,x)=0 then 1 else 0),
      ← finSumFinEquiv.sum_comp (fun j => ∑ x, if σ (.inr j,x)=0 then 1 else 0)]
    simp only [Fintype.sum_sum_type,σ,BicliqueReferenceWeights.assignment,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
      nz,one_ne_zero,ite_false,Finset.sum_const_zero,zero_add,add_zero]
    change (∑ k : Z, ∑ x : Z, if (if BicliqueReferenceWeights.enabled k x then (1 : MvPolynomial (Fin d × Fin d) ℚ) else 0)=0 then (1:ℕ) else 0)=9
    have per (b : Bool) : (if (if b then (1 : MvPolynomial (Fin d × Fin d) ℚ) else 0)=0 then (1:ℕ) else 0)=if !b then 1 else 0 := by cases b <;> simp
    simp only [per]
    exact (by decide : (∑ k : Z, ∑ x : Z, if !BicliqueReferenceWeights.enabled k x then (1:ℕ) else 0)=9)
  refine ⟨?_,size,permanent A⟩
  · rintro ⟨i|j,x⟩
    · obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
      cases s with
      | inl v => exact Or.inr (by simpa [BicliqueReferenceWeights.assignment] using orig (.inl v) x)
      | inr k => simp only [BicliqueReferenceWeights.assignment,Equiv.symm_apply_apply,Sum.elim_inr]; split <;> tauto
    · obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective j
      cases s with
      | inl v => exact Or.inr (by simpa [BicliqueReferenceWeights.assignment] using orig (.inr v) x)
      | inr k => exact Or.inr (Or.inl (by simp [BicliqueReferenceWeights.assignment]))

end D5.S3.Geometry.AngularReadouts.BicliqueUnlistedPermanent
