/- GID: D5/S3/Geometry/AngularReadouts/ExactOneOrientedCircuitProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneOrientedCircuitProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The generic oriented mask family admits an explicit rational variable or constant projection to the permanent that preserves the division-free circuit gate budget. -/
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedPermanent

namespace D5.S3.Geometry.AngularReadouts.ExactOneOrientedCircuitProjection
open MvPolynomial Finset ExactOneOrientedTripleCover ExactOneOrientedTripleProjection
open ExactOneMatchingWeights
set_option autoImplicit false

abbrev dim (q : ℕ) := size (q*q)
abbrev Cell (n : ℕ) := Fin n × Fin n

noncomputable def family : Statement.Family ℚ where
  vars q := Cell (dim q)
  poly q := total (mask (triples q)) (fun i j => X (i,j))

private def nodeLeaf {q : ℕ} (a b : Node (q*q)) : Cell q ⊕ ℚ :=
  match a,b with
  | .inl s,.inr t => if s.2=1 ∧ t=arrival s 2 then .inl (finProdFinEquiv.symm s.1)
    else .inr (ExactOneOrientedTripleProjection.entry (0 : Matrix (Fin q) (Fin q) ℚ) (.inl s) (.inr t))
  | u,v => .inr (ExactOneOrientedTripleProjection.entry (0 : Matrix (Fin q) (Fin q) ℚ) u v)

def substitution (q : ℕ) (c : Cell (dim q)) : Cell q ⊕ ℚ := nodeLeaf (number.symm c.1) (number.symm c.2)

private theorem evaluate {q : ℕ} (a b : Node (q*q)) :
    OmegaMatching.leaf (nodeLeaf a b) =
      ExactOneOrientedTripleProjection.entry (fun i j : Fin q => X (R:=ℚ) (i,j)) a b := by
  cases a with
  | inl s =>
    cases b with
    | inl u => by_cases h : s=u <;> simp [nodeLeaf,ExactOneOrientedTripleProjection.entry,OmegaMatching.leaf,h]
    | inr t =>
      simp only [nodeLeaf,ExactOneOrientedTripleProjection.entry]
      split
      · rfl
      · split <;> simp [OmegaMatching.leaf]
  | inr u =>
    cases b with
    | inl s => simp only [nodeLeaf,ExactOneOrientedTripleProjection.entry]; split <;> simp [OmegaMatching.leaf]
    | inr t =>
      simp only [nodeLeaf,ExactOneOrientedTripleProjection.entry]
      split <;> split <;> simp [OmegaMatching.leaf]

theorem project (q : ℕ) :
    bind₁ (OmegaMatching.leaf ∘ substitution q) (family.poly q) = Statement.perm ℚ q := by
  let A : Matrix (Fin q) (Fin q) (MvPolynomial (Cell q) ℚ) := fun i j => X (i,j)
  let B : Matrix (Fin (dim q)) (Fin (dim q)) (MvPolynomial (Cell (dim q)) ℚ) := fun i j => X (i,j)
  let E := mask (triples q)
  change bind₁ _ (total E B) = A.permanent
  rw [← ExactOneOrientedPermanent.projection A]
  rw [terms E B,terms E (weights A),map_sum]
  apply sum_congr rfl
  intro p _
  rw [map_prod]
  apply prod_congr rfl
  intro j _
  simp only [B,bind₁_X_right,Function.comp_apply]
  exact evaluate _ _

theorem size_transfer {q s : ℕ} (c : Statement.Computes (family.poly q) s) :
    Statement.Computes (Statement.perm ℚ q) s := by
  simpa only [project] using OmegaMatching.computes_project (substitution q) c

theorem inherited_bound : ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ s : ℕ,
    Statement.Computes (family.poly q) s → Statement.Beyond (1/1600^2) q s := by
  obtain ⟨q₀,h⟩ := OmegaMatching.rationalPermanentFixed
  exact ⟨q₀,fun q hq s hs => h q hq s (size_transfer hs)⟩

theorem not_vp : family ∉ Statement.VP ℚ := by
  rintro ⟨d,h⟩
  obtain ⟨q₀,bound⟩ := inherited_bound
  obtain ⟨q,hq,small⟩ := Paper.exists_beyond_poly (c:=(1:ℝ)/1600^2) (by norm_num) q₀ d
  exact small (bound q hq _ (h q).2.2)

theorem dimensions (q : ℕ) : dim q=20*q^2 ∧ Fintype.card (family.vars q)=400*q^4 := by
  change _ ∧ Fintype.card (Fin (dim q) × Fin (dim q))=_
  simp only [Fintype.card_prod,Fintype.card_fin,dim,size]
  constructor <;> ring

end D5.S3.Geometry.AngularReadouts.ExactOneOrientedCircuitProjection
