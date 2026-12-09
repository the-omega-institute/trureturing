/- GID: D5/S3/Geometry/AngularReadouts/ExactOnePermanentProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOnePermanentProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Projection of the single-use-cell coordinate polynomial of an explicit quadratic exact-one formula gives the permanent in every dimension. The substitution preserves division-free circuit size. -/
import D5.S3.Geometry.AngularReadouts.ExactOnePermutationFormula
import D5.S3.Geometry.AngularReadouts.ExactOneDisjointWeights
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.ExactOnePermanentProjection
open ExactOnePermutationFormula ExactOneDisjointWeights MvPolynomial
open scoped Classical
set_option autoImplicit false

def entry {n : ℕ} {R : Type*} [One R] (A : Matrix (Fin n) (Fin n) R) : Var n → R
  | .inr (.inl (i,j)) => A i j
  | _ => 1

theorem permutation_weight {n : ℕ} {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R)
    (σ : Equiv.Perm (Fin n)) :
    (∏ x, if (assignments n σ).val x then (entry A ∘ (varIndex n).symm) x else 1) = ∏ j, A (σ j) j := by
  change (∏ i, if assign σ ((varIndex n).symm i) then entry A ((varIndex n).symm i) else 1)=_
  rw [←(varIndex n).prod_comp]
  simp only [Equiv.symm_apply_apply,Fintype.prod_sum_type]
  simp only [entry,assign,ite_self,Finset.prod_const_one,one_mul,mul_one,Fintype.prod_prod_type,decide_eq_true_eq]
  rw [Finset.prod_comm]
  simp

theorem permanent {n : ℕ} {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R) :
    coordinateSum (formula n) (entry A ∘ (varIndex n).symm) = A.permanent := by
  classical
  let := ExactOneDisjointWeights.satType (formula n)
  rw [weighted,←(assignments n).sum_comp]
  apply Finset.sum_congr rfl
  intro σ _
  exact permutation_weight A σ

noncomputable def family : Statement.Family ℚ where
  vars n := Fin (varCount n)
  poly n := coordinateSum (formula n) (fun i => X (R:=ℚ) i)

def substitution (n : ℕ) (i : Fin (varCount n)) : Cell n ⊕ ℚ :=
  match (varIndex n).symm i with
  | .inr (.inl p) => .inl p
  | _ => .inr 1

theorem project (n : ℕ) :
    bind₁ (OmegaMatching.leaf ∘ substitution n) (family.poly n) = Statement.perm ℚ n := by
  classical
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Cell n) ℚ) := fun i j => X (i,j)
  have leaf (i : Fin (varCount n)) : OmegaMatching.leaf (substitution n i)=entry A ((varIndex n).symm i) := by
    unfold substitution
    rcases (varIndex n).symm i with b|⟨r,c⟩|s <;> simp [entry,A,OmegaMatching.leaf]
  change bind₁ _ (coordinateSum _ _) = A.permanent
  rw [←permanent A]
  unfold coordinateSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp [Function.comp_def,leaf]

theorem size_transfer {n s : ℕ} (c : Statement.Computes (family.poly n) s) :
    Statement.Computes (Statement.perm ℚ n) s := by
  simpa only [project] using OmegaMatching.computes_project (substitution n) c

/-- Transport the repository's rational permanent bound at the same dimension and gate budget. -/
theorem lower_bound : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s : ℕ,
    Statement.Computes (family.poly n) s → Statement.Beyond (1 / 1600 ^ 2) n s := by
  obtain ⟨n₀,bound⟩ := OmegaMatching.rationalPermanentFixed
  exact ⟨n₀,fun n hn s ok => bound n hn s (size_transfer ok)⟩

theorem resources (n : ℕ) :
    varCount n=5*n^2+4*n+2 ∧ clauses n=4*n^2+6*n+1 ∧
    ExactOneDisjointCells.order (varCount n) (clauses n)=26*n^2+32*n+8 := by
  unfold varCount clauses ExactOneDisjointCells.order
  exact ⟨by ring,by ring,by ring⟩

end D5.S3.Geometry.AngularReadouts.ExactOnePermanentProjection
