/- GID: D5/S3/Geometry/AngularReadouts/UniformBoardProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UniformBoardProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed-center path families on expanded boards uniformly lift three-literal models and project to the rational generic permanent using one dyadic normalization at a reference leaf. -/
import D5.S3.Geometry.AngularReadouts.UniformEdgePathFibers
import D5.S3.Geometry.AngularReadouts.BicliqueUnlistedPermanent

namespace D5.S3.Geometry.AngularReadouts.UniformBoardProjection
open UnitBicliqueWindows BicliqueSupportWindows StarQuotientWeights BicliqueReferenceWindows BicliqueUnlistedSAT
open ThreeLiteralWireContraction ThreeLiteralPositiveRook UniformEdgePathFibers MvPolynomial
set_option autoImplicit false
variable {m n d : ℕ}
abbrev Z := Fin 9

def k (g : Labels m n) := doubled (Function.uncurry g)
abbrev Fiber (g : Labels m n) (h : Z) (c : Vertex m n → Z) :=
  (ij : Fin m × Fin n) → Local (g ij.1 ij.2) h (c (.inl ij.1)) (c (.inr ij.2))

open scoped Classical in
private theorem total (g : Labels m n) (h : Z) {R : Type} [CommSemiring R] (W : (Vertex m n → Z) → R) :
    (∑ c, (Nat.card (Fiber g h c) : R)*W c) =
      (2:R)^k g * ∑ c : Original (windows g), W c.val := by
  classical
  let l := fun ij : Fin m × Fin n => (Sum.inl ij.1 : Vertex m n)
  let r := fun ij : Fin m × Fin n => (Sum.inr ij.2 : Vertex m n)
  rw [Finset.mul_sum]
  trans ∑ c ∈ Finset.univ.filter (fun c => ∀ q ∈ windows g, MixedStarGaps.passes c q), (2:R)^k g * W c
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    have terms := board (Function.uncurry g) l r h c
    change Nat.card (Fiber g h c) = if passesBoard (Function.uncurry g) l r c then 2^k g else 0 at terms
    have validAt : passesBoard (Function.uncurry g) l r c ↔ ∀ q ∈ windows g, MixedStarGaps.passes c q := by
      rw [valid]
      exact ⟨fun hc i j => hc (i,j),fun hc ij => hc ij.1 ij.2⟩
    rw [terms,if_congr validAt rfl rfl]
    split <;> simp
  · exact Finset.sum_subtype _ (fun _ => by simp) _

open scoped Classical in
theorem sat_count (F : Formula n m) (h : Z) :
    (∑ c, Nat.card (Fiber (instanceLabels F) h c)) =
      2^k (instanceLabels F) * (18 * Fintype.card {a : Assignment n // (toCNF F).eval a=true}) := by
  simpa [BicliqueUnlistedSAT.count] using total (instanceLabels F) h (fun _ => (1:ℕ))

open scoped Classical in
noncomputable def polynomial (g : Labels m n) (h : Z) : MvPolynomial (Vertex m n × Z) ℚ :=
  ∑ c, (Nat.card (Fiber g h c) : MvPolynomial _ ℚ) * ∏ i, X (i,c i)

theorem path_polynomial (g : Labels m n) (h : Z) :
    polynomial g h = 2^(k g) * StarResiduePolynomial.polynomial (windows g) :=
  total g h (fun c => ∏ i, X (i,c i))

def boardFor (d : ℕ) := instanceLabels (formula d)
abbrev Var (d : ℕ) := Vertex (Vars d+Count d+9) (Count d*6+9) × Z
noncomputable def matrixWeights (d : ℕ) : Var d → MvPolynomial (Fin d × Fin d) ℚ :=
  let A := Matrix.of (fun i j : Fin d => (X (i,j) : MvPolynomial _ ℚ))
  BicliqueReferenceWeights.assignment (BicliqueUnlistedPermanent.mark (inputWeight A))

noncomputable def substitution (d : ℕ) (p : Var d) : MvPolynomial (Fin d × Fin d) ℚ :=
  (if p.1=right (.inr 0) then C ((2:ℚ)^k (boardFor d))⁻¹ else 1) * matrixWeights d p

theorem generic (d : ℕ) (h : Z) :
    (∀ p, substitution d p=0 ∨ substitution d p=1 ∨ substitution d p=C ((2:ℚ)^k (boardFor d))⁻¹ ∨
       ∃ ij, substitution d p=X ij) ∧
    aeval (substitution d) (polynomial (boardFor d) h) =
      (Matrix.of (fun i j : Fin d => (X (i,j) : MvPolynomial _ ℚ))).permanent := by
  classical
  let g := boardFor d
  let q := C ((2:ℚ)^k g)⁻¹ (σ:=Fin d × Fin d)
  have base := BicliqueUnlistedPermanent.generic_projection d
  constructor
  · rintro ⟨v,x⟩
    by_cases hr : v=right (.inr 0)
    · subst v
      exact Or.inr (Or.inr (Or.inl (by simp [substitution,matrixWeights,BicliqueReferenceWeights.assignment,right])))
    · simp only [substitution,hr,ite_false,one_mul]
      rcases base.1 (v,x) with zero|one|var
      · exact Or.inl zero
      · exact Or.inr (Or.inl one)
      · exact Or.inr (Or.inr (Or.inr var))
  · have per (c : Original (windows g)) : (∏ i, substitution d (i,c.val i)) =
        q * ∏ i, matrixWeights d (i,c.val i) := by
      simp only [substitution,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true,q,g]
    have evalScaled : aeval (substitution d) (StarResiduePolynomial.polynomial (windows g)) =
        q * aeval (matrixWeights d) (StarResiduePolynomial.polynomial (windows g)) := by
      simp only [StarResiduePolynomial.polynomial,map_sum,map_prod,aeval_X,per,Finset.mul_sum]
    have cancel : (2: MvPolynomial (Fin d × Fin d) ℚ)^k g * q=1 := by
      change _ * C _ = _
      rw [← map_ofNat (C : ℚ →+* MvPolynomial (Fin d × Fin d) ℚ) 2, ← map_pow, ← map_mul]
      simp
    rw [path_polynomial,map_mul,map_pow,map_ofNat,show boardFor d=g from rfl,evalScaled,← mul_assoc,cancel,one_mul]
    exact base.2.2

end D5.S3.Geometry.AngularReadouts.UniformBoardProjection
