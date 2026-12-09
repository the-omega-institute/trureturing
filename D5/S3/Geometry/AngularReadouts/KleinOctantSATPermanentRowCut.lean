/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPermanentRowCut
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPermanentRowCut
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A split between complete rows of the rational permanent contains an identity submatrix indexed by subsets of columns. Any exact sum of products with separate inputs requires at least the corresponding binomial coefficient of summands. -/
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Powerset

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPermanentRowCut
set_option autoImplicit false

open Finset Equiv Matrix
variable {k m : ℕ}
abbrev Idx (k m : ℕ) := Fin k ⊕ Fin m
abbrev Half (k m : ℕ) := ↥((univ : Finset (Idx k m)).powersetCard k)
abbrev Top (k m : ℕ) := Fin k → Idx k m → ℚ
abbrev Bottom (k m : ℕ) := Fin m → Idx k m → ℚ

def stack (A : Top k m) (B : Bottom k m) : Matrix (Idx k m) (Idx k m) ℚ := Matrix.of (Sum.elim A B)

theorem number : Fintype.card (Half k m)=(k+m).choose k := by simp [Half,Idx]

theorem size (S : Half k m) : S.val.card=k := (mem_powersetCard.mp S.property).2

noncomputable def topOrder (S : Half k m) : Fin k ≃ ↥S.val :=
  Fintype.equivOfCardEq (by simp [size])

noncomputable def bottomOrder (S : Half k m) : Fin m ≃ {j : Idx k m // j∉S.val} := by
  apply Fintype.equivOfCardEq
  rw [Fintype.card_subtype_compl]
  simp [size,Idx]

def assemble {S : Half k m} (a : Fin k ≃ ↥S.val) (b : Fin m ≃ {j : Idx k m // j∉S.val}) :
    Equiv.Perm (Idx k m) := (Equiv.sumCongr a b).trans (Equiv.sumCompl (·∈S.val))

noncomputable def topProbe (S : Half k m) : Top k m :=
  fun i j => if (topOrder S i).val=j then 1 else 0
noncomputable def bottomProbe (T : Half k m) : Bottom k m :=
  fun i j => if (bottomOrder T i).val=j then 1 else 0

theorem test_matrix (S T : Half k m) :
    (stack (topProbe S) (bottomProbe T)).permanent=if S=T then 1 else 0 := by
  classical
  by_cases eq : S=T
  · subst T
    let σ := assemble (topOrder S) (bottomOrder S)
    have same : stack (topProbe S) (bottomProbe S)=(1 : Matrix (Idx k m) (Idx k m) ℚ).submatrix σ id := by
      ext i j
      cases i with
      | inl x => by_cases h : (topOrder S x).val=j <;> simp [stack,topProbe,σ,assemble,Matrix.one_apply,h]
      | inr y => by_cases h : (bottomOrder S y).val=j <;> simp [stack,bottomProbe,σ,assemble,Matrix.one_apply,h]
    rw [same,Matrix.permanent_permute_cols,Matrix.permanent_one,ite_eq_left rfl]
  · rw [ite_eq_right eq,Matrix.permanent]
    have miss : ¬ T.val⊆S.val := by
      intro sub
      exact eq (Subtype.ext (Finset.eq_of_subset_of_card_le sub (by rw [size,size])).symm)
    obtain ⟨j,jt,js⟩ := Finset.not_subset.mp miss
    have col (i : Idx k m) : stack (topProbe S) (bottomProbe T) i j=0 := by
      cases i with
      | inl x =>
        have ne : (topOrder S x).val≠j := fun h => js (h ▸ (topOrder S x).property)
        simp [stack,topProbe,ne]
      | inr y =>
        have ne : (bottomOrder T y).val≠j := fun h => (bottomOrder T y).property (h.symm ▸ jt)
        simp [stack,bottomProbe,ne]
    exact Finset.sum_eq_zero fun σ _ => Finset.prod_eq_zero (mem_univ j) (col (σ j))

theorem states_needed {J : Type*} [Fintype J] (L : Top k m → J → ℚ) (R : Bottom k m → J → ℚ)
    (exactValue : ∀ A B, (stack A B).permanent=∑ j,L A j*R B j) :
    (k+m).choose k≤Fintype.card J := by
  classical
  let X : Matrix (Half k m) J ℚ := Matrix.of fun S j => L (topProbe S) j
  let Y : Matrix J (Half k m) ℚ := Matrix.of fun j T => R (bottomProbe T) j
  have prod : X*Y=1 := by
    ext S T
    rw [Matrix.mul_apply,Matrix.one_apply,←test_matrix]
    exact (exactValue (topProbe S) (bottomProbe T)).symm
  have bound := (Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width
  rwa [prod,Matrix.rank_one,number] at bound


end D5.S3.Geometry.AngularReadouts.KleinOctantSATPermanentRowCut
