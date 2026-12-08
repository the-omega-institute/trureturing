/- GID: D5/S3/Geometry/AngularReadouts/BicliqueRootedPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliqueRootedPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Marking both reflected true residues and assigning one half to the fixed origin yields the generic permanent with only positive rational constants and matrix variables. -/
import D5.S3.Geometry.AngularReadouts.BicliqueRootedSAT
import D5.S3.Geometry.AngularReadouts.BicliqueUnlistedPermanent

namespace D5.S3.Geometry.AngularReadouts.BicliqueRootedPermanent
open NineResidueReference BicliqueReferenceWindows UnitBicliqueWindows BicliqueSupportWindows
open BicliqueUnlistedSAT BicliqueRootedSAT ThreeLiteralWireContraction ThreeLiteralPositiveRook MvPolynomial
set_option autoImplicit false
variable {n m d : ℕ} {R : Type} [CommSemiring R] [Algebra ℚ R]

def orbitMark (w : Fin n → R) : Vertex (n+m) (m*6) → Z → R
  | .inl i,x => Sum.elim (fun v => if x=2 ∨ x=7 then w v else 1) (fun _ => 1) (finSumFinEquiv.symm i)
  | .inr _,_ => 1

def assignment (w : Fin n → R) : Vertex (n+m+9) (m*6+9) × Z → R
  | (.inl i,x) => Sum.elim (fun a => orbitMark w (.inl a) x)
      (fun k => if k=0 ∧ x=0 then algebraMap ℚ R (1/2) else 1) (finSumFinEquiv.symm i)
  | (.inr j,x) => Sum.elim (fun b => orbitMark w (.inr b) x) (fun _ => 1) (finSumFinEquiv.symm j)

omit [Algebra ℚ R] in
private theorem marker (F : Formula n m) (w : Fin n → R)
    (c : Listed (BicliquePairPorts.labels (BicliqueClauseSelectors.columns F)) (palette F)) (b : Bool) (i : Vertex (n+m) (m*6)) :
    orbitMark w i (act (0,b) (c.val.val i)) = BicliqueUnlistedPermanent.mark w i (c.val.val i) := by
  cases i with
  | inr => rfl
  | inl i =>
    obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inr => simp [orbitMark,BicliqueUnlistedPermanent.mark]
    | inl v =>
      have h := c.property (.inl (finSumFinEquiv (.inl v)))
      simp only [palette,Equiv.symm_apply_apply,Sum.elim_inl,pair_exact] at h
      simp only [orbitMark,BicliqueUnlistedPermanent.mark,Equiv.symm_apply_apply,Sum.elim_inl]
      have truth : ∀ (r : Z) (s : Bool), r=0 ∨ r=2 → ((act (0,s) r=2 ∨ act (0,s) r=7) ↔ r=2) := by decide
      exact if_congr (truth _ b h) rfl rfl

private theorem mass (F : Formula n m) (w : Fin n → R)
    (c : Listed (BicliquePairPorts.labels (BicliqueClauseSelectors.columns F)) (palette F)) (b : Bool) :
    (∏ i, assignment w (i,lift (0,b) c.val.val i)) =
    algebraMap ℚ R (1/2) * ∏ i, BicliqueUnlistedPermanent.mark w i (c.val.val i) := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  rw [← finSumFinEquiv.prod_comp (fun i => assignment w (.inl i,lift (0,b) c.val.val (.inl i))),
    ← finSumFinEquiv.prod_comp (fun j => assignment w (.inr j,lift (0,b) c.val.val (.inr j)))]
  simp only [Fintype.prod_sum_type,assignment,lift,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,id_eq,
    Finset.prod_const_one,mul_one]
  have per (k : Z) : (k=0 ∧ act (0,b) k=0) ↔ k=0 := by
    constructor
    · exact And.left
    · rintro rfl; cases b <;> simp [act]
  simp only [per,Finset.prod_ite_eq',Finset.mem_univ,ite_true,marker]
  ac_rfl

theorem polynomial (F : Formula n m) (w : Fin n → R) :
    aeval (assignment (m:=m) w) (StarResiduePolynomial.polynomial (rowsFor F)) =
      aeval w (ThreeLiteralWitnessPolynomial.witnesses F) := by
  classical
  rw [← BicliqueUnlistedPermanent.polynomial,instanceLabels,BicliqueReferenceWeights.evaluate]
  simp only [StarResiduePolynomial.polynomial,map_sum,map_prod,aeval_X]
  rw [rowsFor,← (orientations (BicliquePairPorts.labels (BicliqueClauseSelectors.columns F)) (palette F)).sum_comp,Fintype.sum_prod_type]
  change (∑ b : Bool, ∑ c : Listed _ (palette F), ∏ i, assignment w (i,lift (0,b) c.val.val i))=_
  simp only [mass,← Finset.mul_sum,Fintype.sum_bool]
  rw [mul_add,← add_mul,← map_add,show (1/2:ℚ)+1/2=1 by norm_num,map_one,one_mul]

theorem permanent (A : Matrix (Fin d) (Fin d) R) :
    aeval (assignment (m:=Count d) (inputWeight A)) (StarResiduePolynomial.polynomial (rowsFor (formula d))) = A.permanent :=
  (polynomial _ _).trans (positive_permanent A)

theorem generic_projection (d : ℕ) :
    let A := Matrix.of (fun i j : Fin d => (X (i,j) : MvPolynomial _ ℚ))
    let σ := assignment (m:=Count d) (inputWeight A)
    (∀ p, σ p=1 ∨ σ p=C (1/2) ∨ ∃ ij, σ p=X ij) ∧
      aeval σ (StarResiduePolynomial.polynomial (rowsFor (formula d))) = A.permanent := by
  dsimp only
  let A := Matrix.of (fun i j : Fin d => (X (i,j) : MvPolynomial _ ℚ))
  refine ⟨?_,permanent A⟩
  rintro ⟨i|j,x⟩
  · obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inr k =>
      simp only [assignment,Equiv.symm_apply_apply,Sum.elim_inr]
      split <;> tauto
    | inl v =>
      obtain ⟨t,rfl⟩ := finSumFinEquiv.surjective v
      cases t with
      | inr => exact Or.inl (by simp [assignment,orbitMark])
      | inl a =>
        simp only [assignment,orbitMark,Equiv.symm_apply_apply,Sum.elim_inl]
        split
        · unfold inputWeight
          cases finSumFinEquiv.symm a with
          | inl k => exact Or.inr (Or.inr ⟨finProdFinEquiv.symm k,rfl⟩)
          | inr => exact Or.inl rfl
        · exact Or.inl rfl
  · obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective j
    cases s <;> exact Or.inl (by simp [assignment,orbitMark])

end D5.S3.Geometry.AngularReadouts.BicliqueRootedPermanent
