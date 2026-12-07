/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Directly indexed variables and rational constants specialize a single permanent to the three-literal satisfying-assignment polynomial. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralOrderedGraph
import D5.S3.Geometry.AngularReadouts.MarkedEdgeSubdivision

import D5.S3.Geometry.AngularReadouts.ProjectionNormalization

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralProjection
open ThreeLiteralWireContraction ThreeLiteralSourceMatrix ThreeLiteralSymbolicPermanent
open ThreeLiteralWitnessPolynomial
set_option autoImplicit false
variable {n m : ℕ}

/-- The only two substitutions permitted for each source variable of a permanent. -/
abbrev Entry (n : ℕ) := Fin n ⊕ ℚ

noncomputable def interpret : Entry n → Poly n := Sum.elim MvPolynomial.X MvPolynomial.C

private def target (L : Layout n m) (v : Fin n) := dst L (positiveEdge L v)

private def constantPart (L : Layout n m) (i j : Vertex n m) : ℤ :=
  adjacency L i j - match i with
    | .inl v => if j = target L v then 1 else 0
    | .inr _ => 0

private def block (L : Layout n m) :=
  MarkedEdgeSubdivision.table (.inr (0 : ℚ)) (.inr 1)
    (Matrix.of fun i j => Sum.inr ((constantPart L i j : ℤ) : ℚ))
    (Sum.inl : Fin n → Vertex n m) (target L) (Sum.inl : Fin n → Entry n)

private theorem interpret_block (L : Layout n m) :
    ((block L).map interpret) =
    MarkedEdgeSubdivision.table (0 : Poly n) 1
      (Matrix.of fun i j => (constantPart L i j : Poly n))
      Sum.inl (target L) MvPolynomial.X := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [block,interpret,Matrix.map,MarkedEdgeSubdivision.table,apply_ite]

private theorem restore (L : Layout n m) :
    (Matrix.of fun i j => (constantPart L i j : Poly n) +
        ∑ a, if i = Sum.inl a ∧ j = target L a then MvPolynomial.X a else 0) = symbolic L := by
  ext i j
  rw [entry_formula]
  cases i with
  | inl v =>
    have h (a : Fin n) :
        (if Sum.inl v = (Sum.inl a : Vertex n m) ∧ j = target L a then (MvPolynomial.X a : Poly n) else 0) =
        (if a = v then (if j = target L v then MvPolynomial.X v else 0) else 0) := by
      by_cases eq : a = v
      · subst a
        simp
      · simp [eq,Ne.symm eq]
    simp only [Matrix.of_apply,h,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    by_cases eq : j = target L v
    · simp [constantPart,eq,target]
      ring
    · simp [constantPart,target] at eq ⊢
      simp [eq,Ne.symm eq]
  | inr p =>
    simp [constantPart]

private theorem block_permanent (F : Formula n m) :
    ((block (ThreeLiteralOrderedGraph.layout F)).map interpret).permanent =
      (12 : Poly n)^m * witnesses F := by
  rw [interpret_block,MarkedEdgeSubdivision.permanent_table]
  exact (congrArg Matrix.permanent (restore _)).trans (ThreeLiteralOrderedGraph.ordered_symbolic F)

private theorem constant_bounds (L : Layout n m) (i j : Vertex n m) :
    -2 ≤ constantPart L i j ∧ constantPart L i j ≤ 5 := by
  have h := entry_bounds L i j
  cases i with
  | inl v => simp only [constantPart]; split <;> omega
  | inr p => simp [constantPart]; omega

private def numbering (n m : ℕ) :
    Option (Fin n ⊕ Vertex n m) ≃ Fin (2*n+7*m+1) :=
  let old := Equiv.sumCongr (Equiv.refl (Fin n)) (ThreeLiteralOrderedGraph.number n m)
  ((Equiv.optionCongr (old.trans finSumFinEquiv)).trans
    (finSuccEquiv _).symm).trans (finCongr (by omega))

private theorem block_constants (L : Layout n m) (i j : Fin n ⊕ Vertex n m) (q : ℚ)
    (h : block L i j = .inr q) : ∃ z : ℤ, q = z ∧ -2 ≤ z ∧ z ≤ 5 := by
  rcases i with a | i <;> rcases j with b | j
  · by_cases e : a = b
    · exact ⟨1,by simpa [block,MarkedEdgeSubdivision.table,e] using h.symm,by decide,by decide⟩
    · exact ⟨0,by simpa [block,MarkedEdgeSubdivision.table,e] using h.symm,by decide,by decide⟩
  · by_cases e : j = target L a
    · exact ⟨1,by simpa [block,MarkedEdgeSubdivision.table,e] using h.symm,by decide,by decide⟩
    · exact ⟨0,by simpa [block,MarkedEdgeSubdivision.table,e] using h.symm,by decide,by decide⟩
  · by_cases e : i = Sum.inl b
    · simp [block,MarkedEdgeSubdivision.table,e] at h
    · exact ⟨0,by simpa [block,MarkedEdgeSubdivision.table,e] using h.symm,by decide,by decide⟩
  · exact ⟨_,by simpa [block,MarkedEdgeSubdivision.table] using h.symm,constant_bounds L i j⟩

private def withLoop (F : Formula n m) :=
  ProjectionNormalization.loop (.inr (0 : ℚ)) (.inr ((12^m : ℚ)⁻¹))
    (block (ThreeLiteralOrderedGraph.layout F))

/-- Index 0 is the normalizing loop. Then come the private vertices and the old graph. -/
def entries (F : Formula n m) : Matrix (Fin (2*n+7*m+1)) (Fin (2*n+7*m+1)) (Entry n) :=
  (withLoop F).submatrix (numbering n m).symm (numbering n m).symm

private theorem interpret_loop (F : Formula n m) :
    (withLoop F).map interpret =
      ProjectionNormalization.loop 0 (MvPolynomial.C ((12^m : ℚ)⁻¹))
        ((block (ThreeLiteralOrderedGraph.layout F)).map interpret) := by
  ext i j
  cases i <;> cases j <;> simp [withLoop,ProjectionNormalization.loop,Matrix.map,interpret]

theorem entries_permanent (F : Formula n m) :
    ((entries F).map interpret).permanent = witnesses F := by
  change (((withLoop F).map interpret).submatrix (numbering n m).symm (numbering n m).symm).permanent = _
  rw [MatchingBlockComposition.relabel,interpret_loop,ProjectionNormalization.permanent_loop,block_permanent]
  exact ProjectionNormalization.normalize_pow_twelve _ _

/-- Applying the ordinary rational substitution to the generic permanent gives W_F exactly. -/
theorem ordinary_projection (F : Formula n m) :
    MvPolynomial.aeval (fun p => interpret (entries F p.1 p.2))
      ((Matrix.of fun i j : Fin (2*n+7*m+1) =>
          (MvPolynomial.X (i,j) : MvPolynomial (Fin (2*n+7*m+1) × Fin (2*n+7*m+1)) ℚ)).permanent) =
      witnesses F := by
  rw [← entries_permanent F]
  simp [Matrix.permanent,Matrix.map]

theorem entry_bits (F : Formula n m) (i j : Fin (2*n+7*m+1)) (q : ℚ)
    (h : entries F i j = .inr q) : ProjectionNormalization.Fits m q := by
  change withLoop F ((numbering n m).symm i) ((numbering n m).symm j) = _ at h
  generalize (numbering n m).symm i = a at h
  generalize (numbering n m).symm j = b at h
  cases a with
  | none =>
    cases b with
    | none =>
      have e : q = (12^m : ℚ)⁻¹ := Sum.inr.inj h.symm
      exact e ▸ ProjectionNormalization.fits_inverse m
    | some b =>
      have e : q = (0 : ℚ) := Sum.inr.inj h.symm
      subst q
      exact_mod_cast ProjectionNormalization.fits_small m 0 (by decide) (by decide)
  | some a =>
    cases b with
    | none =>
      have e : q = (0 : ℚ) := Sum.inr.inj h.symm
      subst q
      exact_mod_cast ProjectionNormalization.fits_small m 0 (by decide) (by decide)
    | some b =>
      obtain ⟨z,rfl,lo,hi⟩ := block_constants _ a b q h
      exact ProjectionNormalization.fits_small m z lo hi

end D5.S3.Geometry.AngularReadouts.ThreeLiteralProjection
