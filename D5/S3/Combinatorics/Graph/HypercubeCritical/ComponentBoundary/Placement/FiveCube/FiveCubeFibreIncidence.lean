/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/FiveCubeFibreIncidence
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Fintype.EquivFin]
   utility: none
   digest: Balanced cube fibres give sparse ordinary incidence blocks linked by switching signs. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q5SmallIncidenceShape
import D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeGirth
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9MaskedGram
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree

/-! The ordinary incidence of the occupied opposite parity banks of a cube fibre
inherits the degree and girth bounds of the support. The same bank subtypes
index the signed mask and the ordinary incidence matrix. -/

set_option autoImplicit false

noncomputable section

namespace FiveCubeFibreIncidence

open scoped BigOperators Matrix
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.Combinatorics.Graph.HypercubeCritical
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open BalancedCriticalSpectrum (Q flip flip_adj flip_apply_same IsBalanced IsSwitching switching_sq)
open BalancedCubeComponentBoundary (directions directions_card flip_injective)
open BalancedCubeGirth (adjacent_exists_flip)
open Q9FibreTransverseDegree (parityBank)
open Q9IsotropicHuang (parity flipSign)
open Q9MaskedGram (maskedBlock)
open Q5SmallIncidenceShape (NoFour NoSix rows column mem_rows mem_column)
open SimpleGraph (Walk)
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private maskedBlock_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9MaskedGram
open private flipSign_cast from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang

/-- Put a one at each cube edge between the two occupied banks of the fibre. -/
def ordinaryBlock (S : Finset (Q 9)) (A : Finset (Fin 9)) (z : Q 9) (b : Bool) :
    Matrix (↥(parityBank S A z b)) (↥(parityBank S A z (!b))) ℝ := by
  classical
  exact Matrix.of fun x y => if (hypercube 9).Adj x.val y.val then 1 else 0

variable {S : Finset (Q 9)} {A : Finset (Fin 9)} {z : Q 9} {b : Bool}

theorem ordinaryBlock_zero_or_one (x : ↥(parityBank S A z b))
    (y : ↥(parityBank S A z (!b))) :
    ordinaryBlock S A z b x y = 0 ∨ ordinaryBlock S A z b x y = 1 := by
  classical
  by_cases h : (hypercube 9).Adj x.val y.val <;> simp [ordinaryBlock, h]

@[simp] theorem mem_rows_ordinaryBlock {x : ↥(parityBank S A z b)}
    {y : ↥(parityBank S A z (!b))} :
    y ∈ rows (ordinaryBlock S A z b) x ↔ (hypercube 9).Adj x.val y.val := by
  classical
  rw [mem_rows]
  by_cases h : (hypercube 9).Adj x.val y.val <;> simp [ordinaryBlock, h]

private theorem bank_mem_support (x : ↥(parityBank S A z b)) : x.val ∈ S :=
  (mem_parityBank.mp x.property).1

private theorem bank_neighbours_card_le (N : Finset (↥(parityBank S A z b))) (x : Q 9)
    (hN : ∀ y ∈ N, (hypercube 9).Adj x y.val) :
    N.card ≤ (directions S x).card := by
  classical
  rw [directions_card]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro y hy
  exact Finset.mem_filter.mpr ⟨bank_mem_support y, hN y hy⟩

theorem row_card_le_three (hdeg : ∀ x ∈ S, (directions S x).card ≤ 3)
    (x : ↥(parityBank S A z b)) : (rows (ordinaryBlock S A z b) x).card ≤ 3 :=
  (bank_neighbours_card_le _ x.val (fun _ hy => mem_rows_ordinaryBlock.mp hy)).trans
    (hdeg x.val (bank_mem_support x))

theorem column_card_le_three (hdeg : ∀ x ∈ S, (directions S x).card ≤ 3)
    (y : ↥(parityBank S A z (!b))) : (column (rows (ordinaryBlock S A z b)) y).card ≤ 3 :=
  (bank_neighbours_card_le _ y.val
    (fun _ hx => (mem_rows_ordinaryBlock.mp ((mem_column _).mp hx)).symm)).trans
    (hdeg y.val (bank_mem_support y))

private def bankVertex (x : ↥(parityBank S A z b)) : (S : Set (Q 9)) :=
  ⟨x.val, bank_mem_support x⟩

private theorem bankVertex_ne {x y : ↥(parityBank S A z b)} (h : x ≠ y) :
    bankVertex x ≠ bankVertex y := by
  intro he
  exact h (Subtype.ext (congrArg (fun v : (S : Set (Q 9)) => v.val) he))

private theorem bankVertex_ne_opposite (x : ↥(parityBank S A z b))
    (y : ↥(parityBank S A z (!b))) : bankVertex x ≠ bankVertex y := by
  intro he
  have hx := (mem_parityBank.mp x.property).2.2
  have hy := (mem_parityBank.mp y.property).2.2
  have heval : x.val = y.val :=
    congrArg (fun v : (S : Set (Q 9)) => v.val) he
  have hpar := congrArg parity heval
  have h : b = !b := hx.symm.trans (hpar.trans hy)
  cases b <;> simp at h

private theorem opposite_bankVertex_ne (x : ↥(parityBank S A z b))
    (y : ↥(parityBank S A z (!b))) : bankVertex y ≠ bankVertex x :=
  (bankVertex_ne_opposite x y).symm

private theorem bank_adj_of_mem_rows {x : ↥(parityBank S A z b)}
    {y : ↥(parityBank S A z (!b))} (h : y ∈ rows (ordinaryBlock S A z b) x) :
    ((hypercube 9).induce (S : Set (Q 9))).Adj (bankVertex x) (bankVertex y) := by
  change (hypercube 9).Adj x.val y.val
  exact mem_rows_ordinaryBlock.mp h

theorem noFour (hbal : IsBalanced S) : NoFour (rows (ordinaryBlock S A z b)) := by
  intro a₁ a₂ ha r₁ r₂ h₁₁ h₂₁ h₁₂ h₂₂
  by_contra hr
  let w := Walk.cons (bank_adj_of_mem_rows h₁₁) (Walk.cons (bank_adj_of_mem_rows h₂₁).symm
    (Walk.cons (bank_adj_of_mem_rows h₂₂) (Walk.cons (bank_adj_of_mem_rows h₁₂).symm Walk.nil)))
  have hw : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by simp [w]⟩
    simp only [w, Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_copy]
    rw [Walk.isPath_def]
    change [bankVertex r₁, bankVertex a₂, bankVertex r₂, bankVertex a₁].Nodup
    simp [opposite_bankVertex_ne a₂ r₁, opposite_bankVertex_ne a₁ r₁,
      bankVertex_ne_opposite a₂ r₂, opposite_bankVertex_ne a₁ r₂,
      bankVertex_ne ha.symm, bankVertex_ne hr]
  exact BalancedCubeGirth.no_four_cycle hbal w hw (by rfl)

theorem noSix (hbal : IsBalanced S) : NoSix (rows (ordinaryBlock S A z b)) := by
  intro a₁ a₂ a₃ ha₁₂ ha₁₃ ha₂₃ r₁ r₂ r₃ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃
  by_contra h
  have hr₁₂ : r₁ ≠ r₂ := fun he => h (Or.inl he)
  have hr₁₃ : r₁ ≠ r₃ := fun he => h (Or.inr (Or.inl he))
  have hr₂₃ : r₂ ≠ r₃ := fun he => h (Or.inr (Or.inr he))
  let w := Walk.cons (bank_adj_of_mem_rows h₁₁) (Walk.cons (bank_adj_of_mem_rows h₂₁).symm
    (Walk.cons (bank_adj_of_mem_rows h₂₂) (Walk.cons (bank_adj_of_mem_rows h₃₂).symm
      (Walk.cons (bank_adj_of_mem_rows h₃₃) (Walk.cons (bank_adj_of_mem_rows h₁₃).symm Walk.nil)))))
  have hw : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by simp [w]⟩
    simp only [w, Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_copy]
    rw [Walk.isPath_def]
    change [bankVertex r₁, bankVertex a₂, bankVertex r₂, bankVertex a₃,
      bankVertex r₃, bankVertex a₁].Nodup
    simp [opposite_bankVertex_ne a₂ r₁, opposite_bankVertex_ne a₃ r₁,
      opposite_bankVertex_ne a₁ r₁, bankVertex_ne_opposite a₂ r₂,
      bankVertex_ne_opposite a₂ r₃, opposite_bankVertex_ne a₃ r₂,
      opposite_bankVertex_ne a₁ r₂, bankVertex_ne_opposite a₃ r₃,
      opposite_bankVertex_ne a₁ r₃, bankVertex_ne ha₁₂.symm,
      bankVertex_ne ha₁₃.symm, bankVertex_ne ha₂₃, bankVertex_ne hr₁₂,
      bankVertex_ne hr₁₃, bankVertex_ne hr₂₃]
  exact BalancedCubeGirth.no_six_cycle hbal w hw (by rfl)

/-- On occupied banks the free-axis mask agrees with the switched ordinary matrix. -/
theorem maskedBlock_apply_eq_switching {σ : Q 9 → ℝ} (hs : IsSwitching S σ)
    (x : ↥(parityBank S A z b)) (y : ↥(parityBank S A z (!b))) :
    maskedBlock A (parityBank S A z b) (parityBank S A z (!b)) x y =
      σ x.val * ordinaryBlock S A z b x y * σ y.val := by
  classical
  rw [maskedBlock_apply]
  by_cases hxy : (hypercube 9).Adj x.val y.val
  · obtain ⟨i, hi⟩ := adjacent_exists_flip hxy
    have hiA : i ∈ A := by
      by_contra hiA
      have hx := (mem_parityBank.mp x.property).2.1 i hiA
      have hy := (mem_parityBank.mp y.property).2.1 i hiA
      have hfix : flip x.val i i = x.val i :=
        (congrFun hi i).symm.trans (hy.trans hx.symm)
      rw [flip_apply_same] at hfix
      cases hxi : x.val i <;> simp [hxi] at hfix
    have hsign : (flipSign i x.val : ℝ) = σ x.val * σ y.val := by
      rw [flipSign_cast, ← hi]
      exact hs.2 x.val (bank_mem_support x) y.val (bank_mem_support y) hxy
    rw [Finset.sum_eq_single_of_mem i hiA]
    · simp [hi.symm, hsign, ordinaryBlock, hxy]
    · intro j _ hji
      exact if_neg (fun hj => hji (flip_injective x.val (hj.trans hi)))
  · have hz : (∑ i ∈ A, if flip x.val i = y.val then (flipSign i x.val : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply if_neg
      intro hi
      exact hxy (by simpa only [hi] using flip_adj x.val i)
    simp [hz, ordinaryBlock, hxy]

theorem maskedBlock_eq_diagonal {σ : Q 9 → ℝ} (hs : IsSwitching S σ) :
    maskedBlock A (parityBank S A z b) (parityBank S A z (!b)) =
      Matrix.diagonal (fun x => σ x.val) * ordinaryBlock S A z b *
        Matrix.diagonal (fun y => σ y.val) := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact maskedBlock_apply_eq_switching hs x y

/-- The signs and factorization needed by the split Gram switching lemma. -/
theorem exists_switching_diagonal (hbal : IsBalanced S) :
    ∃ (a : ↥(parityBank S A z b) → ℝ) (d : ↥(parityBank S A z (!b)) → ℝ),
      (∀ x, a x * a x = 1) ∧ (∀ y, d y * d y = 1) ∧
        maskedBlock A (parityBank S A z b) (parityBank S A z (!b)) =
          Matrix.diagonal a * ordinaryBlock S A z b * Matrix.diagonal d := by
  obtain ⟨σ, hs⟩ := hbal
  refine ⟨fun x => σ x.val, fun y => σ y.val, ?_, ?_, maskedBlock_eq_diagonal hs⟩
  · intro x
    simpa only [pow_two] using switching_sq hs (bank_mem_support x)
  · intro y
    simpa only [pow_two] using switching_sq hs (bank_mem_support y)

end FiveCubeFibreIncidence
