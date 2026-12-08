/- GID: D5/S3/Geometry/AngularReadouts/BicliquePositivePermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliquePositivePermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The permanent is a zero-one projection of original residue-witness polynomials; with explicitly listed allowed residues the same construction preserves the number of satisfying assignments of a three-literal CNF. -/
import D5.S3.Geometry.AngularReadouts.BicliqueClauseSelectors
import D5.S3.Geometry.AngularReadouts.ThreeLiteralPositiveRook

namespace D5.S3.Geometry.AngularReadouts.BicliquePositivePermanent
open BicliquePairPorts BicliqueSelectorPorts BicliqueSupportWindows UnitBicliqueWindows BicliqueClauseSelectors
open ThreeLiteralWireContraction ThreeLiteralPositiveRook StarQuotientWeights MvPolynomial
set_option autoImplicit false
variable {n m d : ℕ} {R : Type} [CommSemiring R] [Algebra ℚ R]

def listed (F : Formula n m) (v : Vertex (n+m) (m*6)) (x : Z) : Bool :=
  match v with
  | .inr j => (columns F j).keep x
  | .inl i => Sum.elim (fun _ => decide (x=0 ∨ x=2)) (fun _ => decide (x.val<3)) (finSumFinEquiv.symm i)

open scoped Classical in
abbrev Supported (F : Formula n m) :=
  {c : Original (windows (labels (columns F))) // ∀ i, listed F i (c.val i)=true}

open scoped Classical in
theorem count (F : Formula n m) : Fintype.card (Supported F) =
    Fintype.card {a : Assignment n // (toCNF F).eval a=true} := by
  have point (v : Vertex (n+m) (m*6)) (x : Z) :
      assignment (columns F) (leafWeight (fun _ => (1:ℚ))) (v,x) = if listed F v x then 1 else 0 := by
    cases v with
    | inr => rfl
    | inl i =>
      obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
      cases s <;> simp [assignment,leafWeight,listed,weight]
      split_ifs <;> simp_all
  have eq := polynomial F (fun _ => (1:ℚ))
  simp only [StarResiduePolynomial.polynomial,map_sum,map_prod,aeval_X,point,Finset.prod_ite_zero,Finset.prod_const_one,
    Finset.mem_univ,true_implies,ThreeLiteralWitnessPolynomial.eval_witness,ite_self] at eq
  have card : (∑ c : Original (windows (labels (columns F))),
      if ∀ i, listed F i (c.val i)=true then (1:ℚ) else 0) = Fintype.card (Supported F) := by
    trans ∑ _c : Supported F, (1:ℚ)
    · rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun _ => by simp) (fun _ => 1)
    · simp
  rw [card] at eq
  simpa using eq

theorem satisfiable (F : Formula n m) :
    Nonempty (Supported F) ↔ ∃ a : Assignment n, (toCNF F).eval a=true := by
  classical
  rw [← Fintype.card_pos_iff,count,Fintype.card_pos_iff,nonempty_subtype]

theorem permanent (A : Matrix (Fin d) (Fin d) R) :
    let F := formula d
    aeval (assignment (columns F) (leafWeight (inputWeight A))) (StarResiduePolynomial.polynomial (windows (labels (columns F)))) =
      A.permanent := (polynomial _ _).trans (positive_permanent A)

theorem generic_projection (d : ℕ) :
    let F := formula d
    let A := Matrix.of (fun i j : Fin d => (X (i,j) : MvPolynomial _ ℚ))
    ∃ σ : Vertex (Vars d+Count d) (Count d*6) × Z → MvPolynomial (Fin d × Fin d) ℚ,
      (∀ p, σ p=0 ∨ σ p=1 ∨ ∃ ij, σ p=X ij) ∧
      aeval σ (StarResiduePolynomial.polynomial (windows (labels (columns F)))) = A.permanent := by
  dsimp only
  let A := Matrix.of (fun i j : Fin d => (X (i,j) : MvPolynomial _ ℚ))
  refine ⟨assignment (columns (formula d)) (leafWeight (inputWeight A)),?_,permanent A⟩
  rintro ⟨i|j,x⟩
  · obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl i =>
      simp only [assignment,leafWeight,Equiv.symm_apply_apply,Sum.elim_inl,weight]
      split
      · exact Or.inr (Or.inl rfl)
      split
      · unfold inputWeight
        cases finSumFinEquiv.symm i with
        | inl c => exact Or.inr (Or.inr ⟨finProdFinEquiv.symm c,rfl⟩)
        | inr t => exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    | inr c =>
      simp only [assignment,leafWeight,Equiv.symm_apply_apply,Sum.elim_inr]
      split <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
  · simp only [assignment]
    split <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)

theorem frames (n m : ℕ) :
    3*((GapStarEdges.spokes (edges (n+m) (m*6))).map MixedStarGaps.ends).length = 36*(n+m)*m := by
  simp [GapStarEdges.spokes,edges]
  ring

end D5.S3.Geometry.AngularReadouts.BicliquePositivePermanent
