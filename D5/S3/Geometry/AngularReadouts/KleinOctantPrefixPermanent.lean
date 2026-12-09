/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPrefixPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPrefixPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Using the row and column prefix formula in identical five-port charts gives one configuration per permutation. Only matrix entries and the unit are needed in the root-weight projection, over every commutative semiring. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantUniformFormula
import D5.S3.Geometry.AngularReadouts.ExactOnePermanentClasses

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPrefixPermanent
open ExactOnePermutationFormula ExactOnePermanentProjection MvPolynomial
set_option autoImplicit false

noncomputable def configurations (n : ℕ) :
    Equiv.Perm (Fin n) ≃ KleinOctantUniformFormula.Config (formula n) :=
  (ExactOnePermutationFormula.assignments n).trans (KleinOctantUniformFormula.assignments (formula n))

def weight {n : ℕ} {R : Type*} [One R] (A : Matrix (Fin n) (Fin n) R) (i : Fin (varCount n)) (b : Bool) :=
  if b then entry A ((varIndex n).symm i) else 1

theorem monomial {n : ℕ} {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R) (σ : Equiv.Perm (Fin n)) :
    let z := configurations n σ
    (∏ i, weight A i (KleinOctantFormulaSignals.read (formula n)
      (KleinOctantUniformFormula.data (formula n) z.val) i))=∏ j, A (σ j) j :=
  permutation_weight A σ

theorem projection {n : ℕ} {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R) :
    KleinOctantUniformFormula.value (formula n) (weight A)=A.permanent := by
  rw [←permanent A,KleinOctantUniformFormula.weighted,ExactOneDisjointWeights.weighted]
  rfl

noncomputable def rootFamily : Statement.Family ℚ where
  vars n := Fin (varCount n)
  poly n := KleinOctantUniformFormula.value (formula n) (fun i b => if b then X i else 1)

theorem family_eq : rootFamily=ExactOnePermanentProjection.family := by
  let mk (g : ∀ n, MvPolynomial (Fin (varCount n)) ℚ) : Statement.Family ℚ :=
    {vars := fun n => Fin (varCount n),poly := g}
  apply congrArg mk
  funext n
  rw [KleinOctantUniformFormula.weighted,ExactOneDisjointWeights.weighted]

theorem project (n : ℕ) :
    bind₁ (OmegaMatching.leaf ∘ substitution n) (rootFamily.poly n)=Statement.perm ℚ n := by
  have eq : rootFamily.poly n=ExactOnePermanentProjection.family.poly n := by
    change KleinOctantUniformFormula.value _ (fun i b => if b then X (R:=ℚ) i else 1)=ExactOneDisjointWeights.coordinateSum _ _
    rw [KleinOctantUniformFormula.weighted,ExactOneDisjointWeights.weighted]
  rw [eq]
  exact ExactOnePermanentProjection.project n

theorem classification : rootFamily ∈ Statement.VNP ℚ ∧ rootFamily ∉ Statement.VP ℚ := by
  rw [family_eq]
  exact ExactOnePermanentClasses.classification

theorem chart_count (n : ℕ) :
    14*clauses n+4*varCount n=76*n^2+100*n+22 := by
  obtain ⟨v,m,_⟩ := resources n
  rw [v,m]
  ring

end D5.S3.Geometry.AngularReadouts.KleinOctantPrefixPermanent
