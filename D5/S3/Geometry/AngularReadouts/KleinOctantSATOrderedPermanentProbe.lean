/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATOrderedPermanentProbe
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATOrderedPermanentProbe
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Disjoint mixed two-by-two blocks embed the product of binary sums into the rational permanent while each input varies only on its assigned side of the cell partition. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBalancedCellPacking
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedGroupProduct
import D5.S3.Geometry.AngularReadouts.MatchingBlockComposition

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATOrderedPermanentProbe
set_option autoImplicit false

open Finset Equiv Matrix KleinOctantSATBalancedCellPacking
open scoped Classical
variable {n g : ℕ} {red : Finset (Cell n)}

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev Label (n g : ℕ) := (Fin g × Bool) ⊕ Fin (n-2*g)

private noncomputable def label (e : (Fin g × Bool) ↪ Fin n) : Label n g ≃ Fin n := by
  let a := Equiv.ofInjective e e.injective
  let b : Fin (n-2*g) ≃ {j : Fin n // j ∉ Set.range e} := by
    apply Fintype.equivOfCardEq
    rw [Fintype.card_subtype_compl,← Fintype.card_congr a]
    simp [Nat.mul_comm]
  exact (Equiv.sumCongr a b).trans (Equiv.sumCompl (· ∈ Set.range e))

private theorem label_inl (e : (Fin g × Bool) ↪ Fin n) (p) : label e (.inl p)=e p := rfl

/-- If the upper-right cell belongs to the first half, use the right column.
Otherwise use the top row. Each perfect matching in the block picks one input. -/
def gate (cross : Bool) (x y : ℚ) : Matrix Bool Bool ℚ := fun r c =>
  if cross then (if c then (if r then y else x) else 1)
  else (if r then 1 else (if c then y else x))

private theorem gate_perm (cross : Bool) (x y : ℚ) : (gate cross x y).permanent=x+y := by
  have perms : (univ : Finset (Perm Bool))={1,Equiv.swap false true} := by decide
  unfold Matrix.permanent
  rw [perms]
  have ne : (1 : Perm Bool) ≠ Equiv.swap false true := by decide
  cases cross <;> simp [ne,gate,add_comm]

private def fiber (i : Fin g) : Bool ≃ {t : Fin g × Bool // t.1=i} where
  toFun b := ⟨(i,b),rfl⟩
  invFun t := t.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨j,b⟩,rfl⟩; rfl

private def blocks (P : Packing red g) (x y : Fin g → ℚ) : Matrix (Fin g × Bool) (Fin g × Bool) ℚ :=
  fun r c => if r.1=c.1 then
    gate (decide ((P.row (r.1,false),P.col (r.1,true))∈red)) (x r.1) (y r.1) r.2 c.2 else 0

private theorem factors (P : Packing red g) (x y : Fin g → ℚ) :
    (blocks P x y).permanent=∏ i,(x i+y i) := by
  classical
  unfold Matrix.permanent
  rw [ExactOneOrientedGroupProduct.factor Prod.fst Prod.fst _ (fun i j ne => by simp [blocks,ne])]
  apply prod_congr rfl
  intro i _
  rw [←gate_perm (decide ((P.row (i,false),P.col (i,true))∈red))]
  symm
  apply Fintype.sum_equiv (fiber i).permCongr
  intro p
  apply Fintype.prod_equiv (fiber i)
  intro j
  by_cases h : (P.row (i,false),P.col (i,true))∈red <;>
    simp [blocks,Equiv.permCongr_apply,fiber,h]

private theorem reindex {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (row col : I ≃ J) (A : Matrix J J ℚ) : (A.submatrix row col).permanent=A.permanent := by
  apply Fintype.sum_equiv (col.equivCongr row)
  intro p
  apply Fintype.prod_equiv col
  intro j
  simp [Equiv.equivCongr_apply_apply]

private def padded (P : Packing red g) (x y : Fin g → ℚ) : Matrix (Label n g) (Label n g) ℚ :=
  Matrix.fromBlocks (blocks P x y) 0 0 1

noncomputable def probe (P : Packing red g) (x y : Fin g → ℚ) : Square n :=
  (padded P x y).submatrix (label P.row).symm (label P.col).symm

theorem value (P : Packing red g) (x y : Fin g → ℚ) :
    (probe P x y).permanent=∏ i,(x i+y i) := by
  rw [probe,reindex,padded,MatchingBlockComposition.upper,Matrix.permanent_one,mul_one,factors]

def splice (red : Finset (Cell n)) (A B : Square n) : Square n :=
  fun r c => if (r,c)∈red then A r c else B r c

theorem locality (P : Packing red g) (x y : Fin g → ℚ) :
    splice red (probe P x 0) (probe P 0 y)=probe P x y := by
  ext r c
  obtain ⟨r,rfl⟩ := (label P.row).surjective r
  obtain ⟨c,rfl⟩ := (label P.col).surjective c
  simp only [splice,probe,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  cases r with
  | inr r => cases c <;> simp [padded]
  | inl r =>
    cases c with
    | inr c => simp [padded]
    | inl c =>
      obtain ⟨i,a⟩ := r
      obtain ⟨j,b⟩ := c
      by_cases same : i=j
      · subst j
        cases a <;> cases b <;> by_cases h : (P.row (i,false),P.col (i,true))∈red <;>
          simp [padded,label_inl,blocks,gate,P.first,P.second,h]
      · simp [padded,blocks,same]

/-- Binary probes are legitimate adjacency matrices for the decision problem. -/
def Binary (A : Square n) := ∀ r c,A r c=0 ∨ A r c=1

theorem binary_probe (P : Packing red g) (x y : Fin g → ℚ)
    (hx : ∀ i,x i=0 ∨ x i=1) (hy : ∀ i,y i=0 ∨ y i=1) : Binary (probe P x y) := by
  intro r c
  obtain ⟨r,rfl⟩ := (label P.row).surjective r
  obtain ⟨c,rfl⟩ := (label P.col).surjective c
  simp only [probe,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  cases r with
  | inr r =>
    cases c with
    | inl c => simp [padded]
    | inr c => by_cases eq : r=c <;> simp [padded,eq]
  | inl r =>
    cases c with
    | inr c => simp [padded]
    | inl c =>
      obtain ⟨i,a⟩ := r
      obtain ⟨j,b⟩ := c
      by_cases eq : i=j
      · subst j
        cases a <;> cases b <;> by_cases h : (P.row (i,false),P.col (i,true))∈red <;>
          simp [padded,blocks,gate,h,hx,hy]
      · simp [padded,blocks,eq]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATOrderedPermanentProbe
