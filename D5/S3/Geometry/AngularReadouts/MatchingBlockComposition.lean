/- GID: D5/S3/Geometry/AngularReadouts/MatchingBlockComposition
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/MatchingBlockComposition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single bridge composes both terminal masses multiplicatively, while two opposite bridges add one product of exposed masses to the closed permanent. -/
import D5.S3.Geometry.AngularReadouts.MarkedPermanentComparison
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Matrix.Block

namespace D5.S3.Geometry.AngularReadouts.MatchingBlockComposition
open Finset Equiv Equiv.Perm Matrix MarkedPermanentComparison
set_option autoImplicit false
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- A permutation that crosses out of the left block also crosses back, so
every nonzero term in a block upper triangular permanent is block diagonal. -/
theorem upper (A : Matrix α α ℚ) (U : Matrix α β ℚ) (B : Matrix β β ℚ) :
    (fromBlocks A U 0 B).permanent = A.permanent * B.permanent := by
  classical
  let embed : (Perm α × Perm β) ↪ Perm (α ⊕ β) :=
    ⟨fun q => Equiv.sumCongr q.1 q.2, by
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      apply Prod.ext
      · exact Equiv.ext fun i => Sum.inl.inj (Equiv.congr_fun h (Sum.inl i))
      · exact Equiv.ext fun i => Sum.inr.inj (Equiv.congr_fun h (Sum.inr i))⟩
  unfold Matrix.permanent
  let f (p : Perm (α ⊕ β)) := ∏ i, fromBlocks A U 0 B (p i) i
  change (∑ p, f p) = _
  have restrict : (∑ p ∈ univ.map embed, f p) = ∑ p, f p := by
    apply sum_subset (subset_univ _)
    intro p _ h
    by_contra hn
    have good : Set.MapsTo p (Set.range Sum.inl) (Set.range Sum.inl) := by
      rintro _ ⟨i,rfl⟩
      cases hp : p (Sum.inl i) with
      | inl j => exact ⟨j,rfl⟩
      | inr j => exact False.elim (hn (Finset.prod_eq_zero (mem_univ (Sum.inl i)) (by simp [hp])))
    obtain ⟨q,hq⟩ := mem_sumCongrHom_range_of_perm_mapsTo_inl good
    exact h (mem_map.mpr ⟨q,mem_univ _,hq⟩)
  rw [← restrict,sum_map,Fintype.sum_prod_type]
  have factors (a : Perm α) (b : Perm β) : f (embed (a,b)) =
      (∏ i, A (a i) i) * ∏ j, B (b j) j := by
    change (∏ i, fromBlocks A U 0 B ((Equiv.sumCongr a b) i) i) = _
    simp [Fintype.prod_sum_type]
  simp only [factors,Finset.sum_mul_sum]

theorem lower (A : Matrix α α ℚ) (L : Matrix β α ℚ) (B : Matrix β β ℚ) :
    (fromBlocks A 0 L B).permanent = A.permanent * B.permanent := by
  rw [← permanent_transpose,fromBlocks_transpose,transpose_zero,upper,permanent_transpose,permanent_transpose]

def edge (r : α) (c : β) (u : ℚ) : Matrix α β ℚ :=
  Matrix.of fun i j => if i = r ∧ j = c then u else 0

def series (A : Matrix α α ℚ) (B : Matrix β β ℚ) (r : α) (c : β) :=
  fromBlocks A (edge r c 1) 0 B

theorem series_closed (A : Matrix α α ℚ) (B : Matrix β β ℚ) (r : α) (c : β) :
    (series A B r c).permanent = A.permanent * B.permanent := upper _ _ _

/-- After forcing the exterior terminals, swap the bridge's source row with
the forced row. The resulting matrix is lower triangular by blocks. -/
theorem series_exposed (A : Matrix α α ℚ) (B : Matrix β β ℚ) (r c : α) (s d : β) :
    exposedMass (series A B r d) (Sum.inr s) (Sum.inl c) = exposedMass A r c * exposedMass B s d := by
  let H := (series A B r d).updateRow (Sum.inr s) (single (Sum.inl c))
  let flip : Perm (α ⊕ β) := Equiv.swap (.inl r) (.inr s)
  let L : Matrix β α ℚ := Matrix.of fun i j => if i = s then A r j else 0
  have blocks : H.submatrix flip id = fromBlocks (A.updateRow r (single c)) 0 L (B.updateRow s (single d)) := by
    ext i j
    cases i with
    | inl i =>
      cases j <;> by_cases hi : i = r <;>
        simp [H,L,flip,series,edge,MarkedPermanentComparison.single,Equiv.swap_apply_def,Matrix.updateRow,Function.update,hi]
    | inr i =>
      cases j <;> by_cases hi : i = s <;>
        simp [H,L,flip,series,edge,MarkedPermanentComparison.single,Equiv.swap_apply_def,Matrix.updateRow,Function.update,hi]
  change H.permanent = _
  rw [← permanent_permute_cols flip H,blocks,lower]
  rfl

theorem relabel {R : Type*} [CommSemiring R] (e : β ≃ α) (A : Matrix α α R) :
    (A.submatrix e e).permanent = A.permanent := by
  apply Fintype.sum_equiv e.permCongr
  intro p
  apply Fintype.prod_equiv e
  simp [Equiv.permCongr_apply]

theorem exposed_relabel (e : β ≃ α) (A : Matrix α α ℚ) (r c : β) :
    exposedMass (A.submatrix e e) r c = exposedMass A (e r) (e c) := by
  have mat : (A.submatrix e e).updateRow r (MarkedPermanentComparison.single c) =
      (A.updateRow (e r) (MarkedPermanentComparison.single (e c))).submatrix e e := by
    ext i j
    by_cases h : i = r <;> simp [Matrix.updateRow,Function.update,MarkedPermanentComparison.single,h]
  rw [exposedMass,mat,relabel]
  rfl

/-- Attach a component to a root row and column. The outgoing weight u may
be signed. The returning edge always has unit weight. -/
def attach (A : Matrix α α ℚ) (B : Matrix β β ℚ) (r c : α) (s d : β) (u : ℚ) :=
  fromBlocks A (edge r d u) (edge s c 1) B

theorem attach_closed (A : Matrix α α ℚ) (B : Matrix β β ℚ) (r c : α) (s d : β) (u : ℚ) :
    (attach A B r c s d u).permanent =
      A.permanent * B.permanent + u * (exposedMass A r c * exposedMass B s d) := by
  let H := fromBlocks A (0 : Matrix α β ℚ) (edge s c 1) B
  let x : α ⊕ β := Sum.inl r
  let y : α ⊕ β := Sum.inr d
  have split : attach A B r c s d u = H.updateRow x
      (H x + u • MarkedPermanentComparison.single y) := by
    ext i j
    cases i with
    | inl i =>
      cases j <;> by_cases hi : i = r <;>
        simp [attach,H,x,y,Matrix.updateRow,Function.update,edge,MarkedPermanentComparison.single,hi]
    | inr i =>
      cases j <;> simp [attach,H,x,Matrix.updateRow,Function.update]
  let e := Equiv.sumComm α β
  have rev : H = (series B A s c).submatrix e e := by
    ext i j
    cases i <;> cases j <;> rfl
  have force : exposedMass H x y = exposedMass A r c * exposedMass B s d := by
    rw [rev,exposed_relabel]
    exact (series_exposed B A s d r c).trans (mul_comm _ _)
  rw [split,AlternatingCycleTransfer.row_add,Matrix.updateRow_eq_self,
      Matrix.permanent_updateRow_smul,← exposedMass,force,lower]

theorem attach_exposed (A : Matrix α α ℚ) (B : Matrix β β ℚ) (r c : α) (s d : β) (u : ℚ) :
    exposedMass (attach A B r c s d u) (Sum.inl r) (Sum.inl c) =
      exposedMass A r c * B.permanent := by
  have mat : (attach A B r c s d u).updateRow (Sum.inl r) (MarkedPermanentComparison.single (Sum.inl c)) =
      fromBlocks (A.updateRow r (MarkedPermanentComparison.single c)) 0 (edge s c 1) B := by
    ext i j
    cases i with
    | inl i =>
      cases j <;> by_cases h : i = r <;>
        simp [attach,Matrix.updateRow,Function.update,MarkedPermanentComparison.single,edge,h]
    | inr i =>
      cases j <;> simp [attach,Matrix.updateRow,Function.update]
  rw [exposedMass,mat,lower]
  rfl

end D5.S3.Geometry.AngularReadouts.MatchingBlockComposition
