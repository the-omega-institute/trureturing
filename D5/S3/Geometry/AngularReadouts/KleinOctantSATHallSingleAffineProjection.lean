/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallSingleAffineProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallSingleAffineProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One full Hall polynomial specializes to the generic permanent over Q with no output correction. Each substituted coordinate is either a rational constant or one minus a single input variable. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPermanentQuery

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSingleAffineProjection
set_option autoImplicit false

open Finset Equiv MvPolynomial KleinOctantSATBalancedCellPacking KleinOctantSATHallThreshold
open KleinOctantSATHallPermanentQuery (query size)
open scoped Classical
variable {n : ℕ}
abbrev Board (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

private theorem wt (i : Fin (ExactOnePermutationFormula.varCount n+1)) (b : Bool) :
    (∀ A : Board n,KleinOctantSATHallSignedDifference.signed (KleinOctantSATHallPermanentQuery.weight A) i b =
      KleinOctantSATHallSignedDifference.signed (KleinOctantSATHallPermanentQuery.weight 0) i b) ∨
    ∃ u : Cell n,∀ A : Board n,
      KleinOctantSATHallSignedDifference.signed (KleinOctantSATHallPermanentQuery.weight A) i b=A u.1 u.2 := by
  induction i using Fin.cases with
  | zero => exact Or.inl (fun _ => rfl)
  | succ i =>
    obtain ⟨v,rfl⟩ := (ExactOnePermutationFormula.varIndex n).surjective i
    rcases v with aux|(⟨j,k⟩|aux)
    · left; intro A; simp [KleinOctantSATHallSignedDifference.signed,KleinOctantSATHallPermanentQuery.weight,ExactOnePermanentProjection.entry]
    · cases b
      · exact Or.inl (fun _ => rfl)
      · right; exact ⟨(j,k),fun A => by simp [KleinOctantSATHallSignedDifference.signed,KleinOctantSATHallPermanentQuery.weight,ExactOnePermanentProjection.entry]⟩
    · left; intro A; simp [KleinOctantSATHallSignedDifference.signed,KleinOctantSATHallPermanentQuery.weight,ExactOnePermanentProjection.entry]

theorem entry_form (p : Cell (size n)) :
    (∀ A : Board n,query A p=query 0 p) ∨
    ∃ u : Cell n,∀ A : Board n,query A p=1-A u.1 u.2 := by
  obtain ⟨i,j⟩ := p
  induction i using Fin.cases with
  | zero => exact Or.inl (fun _ => rfl)
  | succ i =>
    induction j using Fin.cases with
    | succ j => exact Or.inl (fun _ => rfl)
    | zero =>
      obtain ⟨s,rfl⟩ := (KleinOctantSATHallClauseChecks.index _ _ _).surjective i
      rcases s with lit|check
      · obtain ⟨(v|v),rfl⟩ := finSumFinEquiv.surjective lit <;>
          simp only [query,KleinOctantSATHallWeightedCNF.encoded,KleinOctantSATHallWeightedClauses.weighted,
            KleinOctantSATHallImplications.matrix,KleinOctantSATHallImplications.factor,Fin.cases_succ,Fin.cases_zero,
            KleinOctantSATHallClauseChecks.yes,Function.comp_apply,Equiv.symm_apply_apply,
            KleinOctantSATHallClauseChecks.positiveWeight,one_mul,KleinOctantSATHallWeightedClauses.weight,
            Sum.elim_inl,KleinOctantSATHallWeightedCNF.literalWeight,Sum.elim_inr]
        · rcases wt v true with h|⟨u,h⟩
          · exact Or.inl (fun A => by rw [h A])
          · exact Or.inr ⟨u,fun A => by rw [h A]⟩
        · rcases wt v false with h|⟨u,h⟩
          · exact Or.inl (fun A => by rw [h A])
          · exact Or.inr ⟨u,fun A => by rw [h A]⟩
      · left; intro A
        simp only [query,KleinOctantSATHallWeightedCNF.encoded,KleinOctantSATHallWeightedClauses.weighted,
          KleinOctantSATHallImplications.matrix,KleinOctantSATHallImplications.factor,Fin.cases_succ,Fin.cases_zero,
          KleinOctantSATHallWeightedClauses.weight,Equiv.symm_apply_apply,Sum.elim_inr]

def probe (u : Cell n) : Board n := Matrix.of fun i j => if u=(i,j) then 1 else 0

noncomputable def leaf (p : Cell (size n)) : MvPolynomial (Cell n) ℚ :=
  C (query 0 p) + ∑ u : Cell n,C (query (probe u) p-query 0 p)*X u

theorem leaf_form (p : Cell (size n)) :
    ((leaf p=C (query 0 p)) ∧ ∀ A : Board n, query A p=query 0 p) ∨
    ∃ u : Cell n,leaf p=1-X u ∧ ∀ A : Board n,query A p=1-A u.1 u.2 := by
  rcases entry_form p with h|⟨u,h⟩
  · left; exact ⟨by simp [leaf,h],h⟩
  · right; refine ⟨u,?_,h⟩
    simp only [leaf,h,Matrix.zero_apply,sub_zero,map_one,probe,Matrix.of_apply,Prod.mk.eta]
    simp [sub_eq_add_neg]

theorem permanent (n : ℕ) :
    aeval leaf (polynomial (bank (size n) (size n))) =
      (Matrix.of fun i j : Fin n => (X (i,j) : MvPolynomial (Cell n) ℚ)).permanent := by
  let : Infinite ℚ := Infinite.of_injective (fun k : ℕ => (k:ℚ)) Nat.cast_injective
  apply MvPolynomial.funext
  intro v
  let A : Board n := Matrix.of fun i j => v (i,j)
  have entries (p : Cell (size n)) : eval v (leaf p)=query A p := by
    rcases leaf_form p with ⟨f,h⟩|⟨u,f,h⟩
    · rw [f,eval_C,h A]
    · simp [f,h A,A]
  calc
    _ = aeval (query A) (polynomial (bank (size n) (size n))) := by
      change aeval v (aeval leaf _) = _
      rw [MvPolynomial.comp_aeval_apply]
      exact congrArg (fun f : Cell (size n) → ℚ => aeval f (polynomial (bank (size n) (size n)))) (funext entries)
    _ = A.permanent := KleinOctantSATHallPermanentQuery.single A
    _ = _ := by simp only [Matrix.permanent,Matrix.of_apply,map_sum,map_prod,eval_X,A]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSingleAffineProjection
