/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantRootCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantRootCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For the marked rook formulas on the uniform chart the independent root coordinates project to the rational permanent by variable, one and minus-one substitutions. Every division-free circuit transfers at the same size. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantRookRoots
import D5.S3.Geometry.AngularReadouts.KleinOctantBooleanSum
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedCircuitProjection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantRootCircuit
open KleinOctantRookRoots DiagonalSlotRooks ThreeLiteralRookClauses MvPolynomial
set_option autoImplicit false

abbrev roots (q : ℕ) := Area q+q+len (boardEdges q)
abbrev Cell (q : ℕ) := Fin q × Fin q

noncomputable def family : Statement.Family ℚ where
  vars q := Fin (roots q) × Bool
  poly q := KleinOctantUniformFormula.value (formula (boardEdges q)) (fun i b => X (i,b))

def substitution (q : ℕ) (z : Fin (roots q) × Bool) : Cell q ⊕ ℚ :=
  if z.2 then
    Sum.elim (fun i => Sum.elim (fun k => .inl (finProdFinEquiv.symm k)) (fun _ => .inr (-1))
        (finSumFinEquiv.symm i)) (fun _ => .inr 1) (finSumFinEquiv.symm z.1)
  else .inr 1

private theorem image (q : ℕ) (i : Fin (roots q)) (b : Bool) :
    OmegaMatching.leaf (substitution q (i,b)) =
    weights (boardEdges q) (ThreeLiteralReverseProjection.substitution (fun j k => X (R:=ℚ) (j,k))) i b := by
  obtain ⟨i|j,rfl⟩ := finSumFinEquiv.surjective i
  · obtain ⟨k|v,rfl⟩ := finSumFinEquiv.surjective i
    · cases b <;> simp [substitution,weights,OmegaMatching.leaf,ThreeLiteralReverseProjection.substitution,
        ThreeLiteralReverseProjection.unflatten]
    · cases b <;> simp [substitution,weights,OmegaMatching.leaf,ThreeLiteralReverseProjection.substitution]
  · cases b <;> simp [substitution,weights,OmegaMatching.leaf]

theorem project (q : ℕ) : bind₁ (OmegaMatching.leaf ∘ substitution q) (family.poly q)=Statement.perm ℚ q := by
  let A : Matrix (Fin q) (Fin q) (MvPolynomial (Cell q) ℚ) := fun j k => X (j,k)
  change bind₁ _ (KleinOctantUniformFormula.value _ _) = A.permanent
  rw [←projection A,KleinOctantUniformFormula.weighted,KleinOctantUniformFormula.weighted,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_prod]
  simp only [bind₁_X_right,Function.comp_apply]
  exact Finset.prod_congr rfl (fun i _ => image q i (a.val i))

theorem size_transfer {q s : ℕ} (h : Statement.Computes (family.poly q) s) :
    Statement.Computes (Statement.perm ℚ q) s := by
  simpa only [project] using OmegaMatching.computes_project (substitution q) h

theorem not_vp : family ∉ Statement.VP ℚ := by
  rintro ⟨d,h⟩
  obtain ⟨q₀,bound⟩ := OmegaMatching.rationalPermanentFixed
  obtain ⟨q,hq,small⟩ := Paper.exists_beyond_poly (c:=(1:ℝ)/1600^2) (by norm_num) q₀ d
  exact small (bound q hq _ (size_transfer (h q).2.2))

open KleinOctantBooleanSum in
theorem boolean_sum (q : ℕ) :
    let F := formula (boardEdges q)
    let W := fun i b => X (R:=ℚ) (i,b)
    family.poly q=∑ a : Fin (roots q) → Bool, term F W (bit ∘ a) := by
  dsimp only
  change KleinOctantUniformFormula.value (formula (boardEdges q)) (fun i b => X (R:=ℚ) (i,b))=_
  rw [← KleinOctantBooleanSum.boolean_sum]
  let W := fun (i : Fin (roots q)) (b : Bool) => X (R:=ℚ) (i,b)
  exact (KleinOctantUniformFormula.weighted (formula (boardEdges q)) W).trans
    (KleinOctantFormulaReduction.weighted (formula (boardEdges q)) W).symm

theorem root_bound (q : ℕ) : roots q≤2*q^3+2*q^2+q := by
  have h := board_edge_bound q
  unfold roots
  rw [length_eq]
  change q*q+q+_≤_
  nlinarith

end D5.S3.Geometry.AngularReadouts.KleinOctantRootCircuit
