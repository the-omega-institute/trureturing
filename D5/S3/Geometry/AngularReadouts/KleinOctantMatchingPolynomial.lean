/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantMatchingPolynomial
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantMatchingPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Computing weights on the actual column ports of the compiled seam table gives the masked permanent, including isolated vertices, the empty mask, and the full oriented projection. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantMatchingWiring
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedCircuitClasses

namespace D5.S3.Geometry.AngularReadouts.KleinOctantMatchingPolynomial
open Finset Equiv KleinOctantExactOne KleinOctantPortNetwork KleinOctantMatchingWiring
open ExactOneOrientedTripleCover ExactOneOrientedTripleProjection ExactOneSingleVertexChoice
open ExactOneMatchingSupport (Edges Supported)
set_option autoImplicit false
variable {n q : ℕ} {R : Type*} [CommSemiring R]

abbrev Config (E : Edges n) (d : bounded E) :=
  {v : Bits (Fin n) (Fin n) × Charts (Fin n) (Fin n) // FitsNetwork (compile E d) v.1 v.2}

noncomputable def matchingCharts (E : Edges n) (d : bounded E) : Matching E ≃ Config E d :=
  (signalsEquiv E d).trans (extensions (compile E d)).symm

noncomputable local instance matchType (E : Edges n) : Fintype (Matching E) := Fintype.ofFinite _
noncomputable local instance configType (E : Edges n) (d : bounded E) : Fintype (Config E d) :=
  Fintype.ofEquiv _ (matchingCharts E d)

def cellWeight (E : Edges n) (d : bounded E) (A : Matrix (Fin n) (Fin n) R)
    (b : Bits (Fin n) (Fin n)) (i j : Fin n) : R :=
  if h : E i j=true then (if b.2 j (col E d j ⟨i,h⟩) then A i j else 1) else 1

def weight (E : Edges n) (d : bounded E) (A : Matrix (Fin n) (Fin n) R) (b : Bits (Fin n) (Fin n)) :=
  ∏ j, ∏ i, cellWeight E d A b i j

theorem monomial (E : Edges n) (d : bounded E) (A : Matrix (Fin n) (Fin n) R) (p : Matching E) :
    weight E d A (encode E d p)=∏ j, A (p.val j) j := by
  unfold weight
  apply prod_congr rfl
  intro j _
  rw [prod_eq_single (p.val j)]
  · simp [cellWeight,p.property j,(live_col E d p _ _ (p.property j)).mpr rfl]
  · intro i _ ne
    by_cases e : E i j=true
    · have off : (encode E d p).2 j (col E d j ⟨i,e⟩)=false :=
        Bool.eq_false_iff.mpr (fun on => ne ((live_col E d p i j e).mp on))
      simp [cellWeight,e,off]
    · simp [cellWeight,e]
  · simp

noncomputable def value (E : Edges n) (d : bounded E) (A : Matrix (Fin n) (Fin n) R) :=
  ∑ v : Config E d, weight E d A v.val.1

theorem value_eq (E : Edges n) (d : bounded E) (A : Matrix (Fin n) (Fin n) R) :
    value E d A=ExactOneMatchingWeights.total E A := by
  rw [value,ExactOneMatchingWeights.terms,←(matchingCharts E d).sum_comp (fun v => weight E d A v.val.1)]
  exact sum_congr rfl (fun p _ => monomial E d A p)

theorem bounded_mask {t k : ℕ} (G : Input t k) : bounded (mask G) := by
  intro v
  rcases degree_cases G v with low|⟨s,rfl⟩
  · omega
  · exact (selector_degree G s).le

theorem projection (X : Matrix (Fin q) (Fin q) R) :
    value (mask (triples q)) (bounded_mask _) (weights X)=X.permanent := by
  rw [value_eq,ExactOneOrientedPermanent.projection]

noncomputable def family : Statement.Family ℚ where
  vars q := ExactOneOrientedCircuitProjection.Cell (size (q*q))
  poly q := value (mask (triples q)) (bounded_mask _) (fun i j => MvPolynomial.X (i,j))

theorem classification : family ∈ Statement.VNP ℚ ∧ family ∉ Statement.VP ℚ := by
  have eq : family=ExactOneOrientedCircuitProjection.family := by
    let make (f : ∀ q, MvPolynomial (ExactOneOrientedCircuitProjection.Cell (size (q*q))) ℚ) :
        Statement.Family ℚ := {vars := fun q => ExactOneOrientedCircuitProjection.Cell (size (q*q)), poly := f}
    apply congrArg make
    exact funext (fun q => value_eq (mask (triples q)) (bounded_mask _) (fun i j => MvPolynomial.X (i,j)))
  rw [eq]
  exact ExactOneOrientedCircuitClasses.classification

end D5.S3.Geometry.AngularReadouts.KleinOctantMatchingPolynomial
