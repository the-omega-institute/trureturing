/- GID: D5/S3/Geometry/AngularReadouts/RootedSingleZeroPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RootedSingleZeroPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With the origin physically pinned, a single zero suffices for the rational zero-one-variable projection to the generic permanent. -/
import D5.S3.Geometry.AngularReadouts.BicliqueRootedPermanent

namespace D5.S3.Geometry.AngularReadouts.RootedSingleZeroPermanent
open NineResidueReference BicliqueReferenceWindows UnitBicliqueWindows BicliqueSupportWindows
open BicliqueUnlistedSAT BicliqueRootedSAT ThreeLiteralWireContraction ThreeLiteralPositiveRook MvPolynomial
set_option autoImplicit false
variable {n m d : ℕ} {R : Type} [CommSemiring R] [Algebra ℚ R]

/-- The physical root already enforces all eight prohibitions at leaf zero. -/
def assignment (w : Fin n → R) (p : Vertex (n+m+9) (m*6+9) × Z) : R :=
  if p.1=left (.inr 0) then 1 else BicliqueReferenceWeights.assignment (BicliqueUnlistedPermanent.mark w) p

omit [Algebra ℚ R] in
private theorem mass (w : Fin n → R) (c : Vertex (n+m) (m*6) → Z) (b : Bool) :
    (∏ i, assignment w (i,lift (0,b) c i)) =
    if b=true then ∏ i, BicliqueUnlistedPermanent.mark w i (c i) else 0 := by
  have point (i : Vertex (n+m+9) (m*6+9)) :
      assignment w (i,lift (0,b) c i) =
      BicliqueReferenceWeights.assignment (BicliqueUnlistedPermanent.mark w) (i,lift (0,b) c i) := by
    by_cases e : i = left (.inr 0)
    · subst i
      cases b <;> simp [assignment, BicliqueReferenceWeights.assignment, left, lift, act, BicliqueReferenceWeights.enabled]
    · simp [assignment,e]
  simp_rw [point]
  rw [BicliqueReferenceWeights.mass]
  simp

theorem polynomial (F : Formula n m) (w : Fin n → R) :
    aeval (assignment (m:=m) w) (StarResiduePolynomial.polynomial (rowsFor F)) =
      aeval w (ThreeLiteralWitnessPolynomial.witnesses F) := by
  classical
  rw [← BicliqueUnlistedPermanent.polynomial,instanceLabels,BicliqueReferenceWeights.evaluate]
  simp only [StarResiduePolynomial.polynomial,map_sum,map_prod,aeval_X]
  rw [rowsFor,← (orientations (BicliquePairPorts.labels (BicliqueClauseSelectors.columns F)) (palette F)).sum_comp,Fintype.sum_prod_type]
  change (∑ b : Bool, ∑ c : Listed _ (palette F), ∏ i, assignment w (i,lift (0,b) c.val.val i))=_
  simp only [mass,Fintype.sum_bool]
  simp

theorem generic_projection (d : ℕ) :
    let A := Matrix.of (fun i j : Fin d => (X (i,j) : MvPolynomial _ ℚ))
    let σ := assignment (m:=Count d) (inputWeight A)
    (∀ p, σ p=0 ↔ p=(left (.inr 1),8)) ∧
    (∀ p, σ p=0 ∨ σ p=1 ∨ ∃ ij, σ p=X ij) ∧
    aeval σ (StarResiduePolynomial.polynomial (rowsFor (formula d))) = A.permanent := by
  dsimp only
  let A := Matrix.of (fun i j : Fin d => (X (i,j) : MvPolynomial _ ℚ))
  have form := (BicliqueUnlistedPermanent.generic_projection d).1
  have nonzero (i : Vertex (Vars d+Count d) (Count d*6)) (x : Z) :
      BicliqueUnlistedPermanent.mark (inputWeight A) i x ≠ 0 := by
    cases i with
    | inr => exact one_ne_zero
    | inl i =>
      obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
      cases s with
      | inr => simp [BicliqueUnlistedPermanent.mark]
      | inl v =>
        simp only [BicliqueUnlistedPermanent.mark, Equiv.symm_apply_apply, Sum.elim_inl]
        split
        · unfold inputWeight
          cases finSumFinEquiv.symm v <;> simp [A]
        · exact one_ne_zero
  refine ⟨?_,?_,(polynomial _ _).trans (positive_permanent A)⟩
  · rintro ⟨i|j,x⟩
    · obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
      cases s with
      | inl a =>
        have disjoint (k : Z) : finSumFinEquiv (.inl a : Fin (Vars d+Count d) ⊕ Z) ≠ finSumFinEquiv (.inr k) :=
          fun h => by cases finSumFinEquiv.injective h
        simp only [assignment,left,Sum.inl.injEq,disjoint,ite_false,BicliqueReferenceWeights.assignment,
          Equiv.symm_apply_apply,Sum.elim_inl,Prod.mk.injEq,false_and,iff_false]
        exact nonzero (.inl a) x
      | inr k =>
        simp [assignment,left,BicliqueReferenceWeights.assignment,BicliqueReferenceWeights.enabled]
        split_ifs <;> simp_all
        tauto
    · obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective j
      cases s with
      | inl v => simpa only [assignment, left, reduceCtorEq, ite_false, BicliqueReferenceWeights.assignment, Equiv.symm_apply_apply, Sum.elim_inl, Prod.mk.injEq, false_and, iff_false] using nonzero (.inr v) x
      | inr k => simp [assignment,left,BicliqueReferenceWeights.assignment]
  · intro p
    unfold assignment
    split
    · exact Or.inr (Or.inl rfl)
    · exact form p

end D5.S3.Geometry.AngularReadouts.RootedSingleZeroPermanent
