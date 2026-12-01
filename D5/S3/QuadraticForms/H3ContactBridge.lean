/- GID: D5/S3/QuadraticForms/H3ContactBridge
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/H3ContactBridge
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Copositive contact and support reduction for the three-branch matrix. -/

import D5.S3.QuadraticForms.H3ContactZeros
import D5.S3.QuadraticForms.OrderedContactPsdCompletion
import D5.S3.LinearAlgebra.CopositiveContact
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Contacts of a normalized three-branch copositive matrix

The ordered normalized contacts give a positive semidefinite minorant. The
positive-entry box reduction transfers the resulting SPN decomposition to the
original matrix.
-/

open Matrix
open scoped BigOperators

namespace D5.S3.QuadraticForms.H3ContactBridge

open D5.S3.QuadraticForms.OrderedContactPsdCompletion
open BranchVertex
open D5.S3.LinearAlgebra.Copositive

variable {r : ℝ} {c d t : Fin 3 → ℝ}

/-- A normalized copositive three-branch matrix with positive parameters,
five-vertex positive definite selection blocks, and each of its three positive
branch entries relatively irreducible is SPN. -/
theorem spn_of_irreducible_branches
    (hA : COP (branchMatrix r c d t))
    (hr : 0 < r) (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i) (ht : ∀ i, 0 < t i)
    (hPD : SelectionPositiveDefinite (branchMatrix r c d t))
    (hirr : ∀ i, ∀ ε : ℝ, 0 < ε →
      ¬ COP (branchMatrix r c d t - ε • offDiagPair (x i) (y i))) :
    SPN (branchMatrix r c d t) := by
  classical
  by_contra hnot
  let contacts : ∀ i, BranchContact r c d t i :=
    fun i => Classical.choice (exists_contacts hA hnot hPD hc hd ht hirr i)
  let s₀ : Fin 3 → ℝ := fun i => (contacts i).z u
  have hsinj : Function.Injective s₀ := by
    intro i j h
    by_contra hij
    have ha := (contacts j).active
    rcases (contacts i).separated j hij with hlo | hhi
    · change (contacts i).z u = (contacts j).z u at h
      rw [h] at hlo
      exact (not_lt_of_ge ha.1.le) hlo.1
    · change (contacts i).z u = (contacts j).z u at h
      rw [h] at hhi
      exact (not_lt_of_ge ha.2.le) hhi.1
  let σ := Tuple.sort s₀
  let e := branchRelabel σ
  let c' := c ∘ σ
  let d' := d ∘ σ
  let t' := t ∘ σ
  let s : Fin 3 → ℝ := s₀ ∘ σ
  let ξ : Fin 3 → ℝ := fun i => (contacts (σ i)).z (x (σ i))
  let η : Fin 3 → ℝ := fun i => (contacts (σ i)).z (y (σ i))
  have horder : StrictMono s :=
    (Tuple.monotone_sort s₀).strictMono_of_injective (hsinj.comp σ.injective)
  have hpattern := sorted_contact_pattern hc ht contacts σ horder
  have hactive (i : Fin 3) : t' i * d' i < c' i * s i ∧ t' i * c' i * s i < d' i :=
    (contacts (σ i)).active
  have hsep (i j : Fin 3) (hij : i ≠ j) :
      c' j * s i < t' j * d' j ∨ d' j < t' j * c' j * s i := by
    rcases (contacts (σ i)).separated (σ j) (fun h => hij (σ.injective h)) with hlo | hhi
    · exact Or.inl hlo.1
    · exact Or.inr hhi.1
  have hperm : branchMatrix r c' d' t' =
      (branchMatrix r c d t).submatrix e e := branchMatrix_relabel σ
  have hA' : COP (branchMatrix r c' d' t') := by
    rw [hperm]
    exact hA.submatrix e.toEmbedding
  let w (i : Fin 3) : BranchVertex → ℝ := fun a => (contacts (σ i)).z (e a)
  have hwn (i : Fin 3) (a : BranchVertex) : 0 ≤ w i a :=
    (contacts (σ i)).nonneg (e a)
  have hwq (i : Fin 3) : w i ⬝ᵥ (branchMatrix r c' d' t' *ᵥ w i) = 0 := by
    rw [hperm, Matrix.submatrix_mulVec_equiv]
    have hcomp : w i ∘ e.symm = (contacts (σ i)).z := by
      funext a
      simp [w, Function.comp_def]
    rw [hcomp]
    change ((contacts (σ i)).z ∘ e) ⬝ᵥ
      ((branchMatrix r c d t *ᵥ (contacts (σ i)).z) ∘ e) = 0
    rw [comp_equiv_dotProduct_comp_equiv]
    exact (contacts (σ i)).quad_zero
  have hwv (i : Fin 3) : w i v = 1 := (contacts (σ i)).hub_one
  have hwxpos (i : Fin 3) : 0 < ξ i := (contacts (σ i)).x_pos
  have hwypos (i : Fin 3) : 0 < η i := (contacts (σ i)).y_pos
  have hleft (i j : Fin 3) (hji : j < i) :
      w i (x j) = c' j * s i ∧ w i (y j) = 0 := (hpattern i j).1 hji
  have hright (i j : Fin 3) (hij : i < j) :
      w i (x j) = 0 ∧ w i (y j) = d' j := (hpattern i j).2 hij
  have hcoeff (i : Fin 3) (a : Option (Fin 5)) :
      w i (contactVertices i a) = contactCoefficients c' d' s ξ η i a := by
    fin_cases i <;> fin_cases a <;>
      first
      | rfl
      | exact hwv _
      | exact (hleft 1 0 (by decide)).1
      | exact (hleft 2 0 (by decide)).1
      | exact (hleft 2 1 (by decide)).1
      | exact (hright 0 1 (by decide)).2
      | exact (hright 0 2 (by decide)).2
      | exact (hright 1 2 (by decide)).2
  have hpos (i : Fin 3) (a : Option (Fin 5)) : 0 < w i (contactVertices i a) := by
    rw [hcoeff]
    have hspos (j : Fin 3) : 0 < s j := (contacts (σ j)).hub_pos
    have hcpos (j : Fin 3) : 0 < c' j := hc (σ j)
    have hdpos (j : Fin 3) : 0 < d' j := hd (σ j)
    fin_cases i <;> fin_cases a <;>
      first
      | exact hwxpos _
      | exact hwypos _
      | exact hspos _
      | exact zero_lt_one
      | exact mul_pos (hcpos _) (hspos _)
      | exact hdpos _
  have hoff (i : Fin 3) (a : BranchVertex) (ha : a ∉ Set.range (contactVertices i)) :
      w i a = 0 := by
    rw [contactVertices_range] at ha
    cases a with
    | u => exact False.elim (ha (Or.inl rfl))
    | v => exact False.elim (ha (Or.inr (Or.inl rfl)))
    | x j =>
      have h : i < j := lt_of_not_ge (fun h => ha (Or.inr (Or.inr (Or.inl ⟨j, rfl, h⟩))))
      exact (hright i j h).1
    | y j =>
      have h : j < i := lt_of_not_ge (fun h => ha (Or.inr (Or.inr (Or.inr ⟨j, rfl, h⟩))))
      exact (hleft i j h).2
  have hPSD (i : Fin 3) :
      ((branchMatrix r c' d' t').submatrix (contactVertices i) (contactVertices i)).PosSemidef :=
    hA'.posSemidef_submatrix_of_support (hwn i) (hwq i)
      ⟨contactVertices i, contactVertices_injective i⟩ (hpos i)
  have hzero (i : Fin 3) : let z := contactCoefficients c' d' s ξ η i
      star z ⬝ᵥ ((branchMatrix r c' d' t').submatrix
        (contactVertices i) (contactVertices i) *ᵥ z) = 0 := by
    dsimp only
    let f : Option (Fin 5) ↪ BranchVertex := ⟨contactVertices i, contactVertices_injective i⟩
    have heq : contactCoefficients c' d' s ξ η i = w i ∘ f := by
      funext a
      exact (hcoeff i a).symm
    have hg : (branchMatrix r c' d' t').submatrix f f *ᵥ (w i ∘ f) = 0 := by
      funext a
      change ((branchMatrix r c' d' t').submatrix f f *ᵥ (w i ∘ f)) a = 0
      rw [restricted_gradient _ _ f (hoff i) a]
      exact hA'.mulVec_eq_zero_of_pos (hwn i) (hwq i) (hpos i a)
    rw [heq]
    change star (w i ∘ f) ⬝ᵥ ((branchMatrix r c' d' t').submatrix f f *ᵥ (w i ∘ f)) = 0
    rw [hg, dotProduct_zero]
  have adjacent (i j : Fin 3) (hij : i < j) : c' j * s i < t' j * d' j := by
    obtain hlo | hhi := hsep i j hij.ne
    · exact hlo
    · have hmono : t' j * c' j * s i < t' j * c' j * s j :=
        mul_lt_mul_of_pos_left (horder hij) (mul_pos (ht (σ j)) (hc (σ j)))
      exact ((hhi.trans hmono).trans (hactive j).2).false.elim
  have hadjacent : c' 1 * s 0 < t' 1 * d' 1 ∧ c' 2 * s 1 < t' 2 * d' 2 :=
    ⟨adjacent 0 1 (by decide), adjacent 1 2 (by decide)⟩
  obtain ⟨P, hP, _, hle, _, _, _⟩ :=
    exists_rank_five_psd_minorant_of_ordered_contacts hr
      (fun i => ht (σ i)) hwxpos hwypos
      hadjacent (selection_three_PD_relabel σ hPD) hPSD hzero
  have hspn : SPN (branchMatrix r c' d' t') :=
    spn_of_posSemidef_le hP hA'.isHermitian hle
  have hback := hspn.submatrix e.symm
  have hEq : (branchMatrix r c' d' t').submatrix e.symm e.symm =
      branchMatrix r c d t := by
    rw [hperm]
    ext a b
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  exact hnot (hEq ▸ hback)


private theorem branchMatrix_of_entry_box
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i) (hr : 0 < r)
    {B : Matrix BranchVertex BranchVertex ℝ} (hB : COP B)
    (hbox : ∀ a b,
      B a b ∈ Set.Icc (if a = b then branchMatrix r c d t a b
        else min 0 (branchMatrix r c d t a b)) (branchMatrix r c d t a b)) :
    B = branchMatrix r c d (fun i => B (x i) (y i)) := by
  have hfix (a b : BranchVertex)
      (h : a = b ∨ branchMatrix r c d t a b ≤ 0) :
      B a b = branchMatrix r c d t a b := by
    apply le_antisymm (hbox a b).2
    rcases h with heq | hneg
    · simpa [heq] using (hbox a b).1
    · by_cases heq : a = b
      · simpa [heq] using (hbox a b).1
      · simpa [heq, min_eq_right hneg] using (hbox a b).1
  ext a b
  cases a with
  | u =>
    cases b with
    | u => exact hfix u u (Or.inl rfl)
    | v => exact hfix u v (Or.inr (by simpa [branchMatrix] using hr.le))
    | x i => exact hfix u (x i) (Or.inr (by simpa [branchMatrix] using (hc i).le))
    | y i => exact hfix u (y i) (Or.inr (by simp [branchMatrix]))
  | v =>
    cases b with
    | u => exact hfix v u (Or.inr (by simpa [branchMatrix] using hr.le))
    | v => exact hfix v v (Or.inl rfl)
    | x i => exact hfix v (x i) (Or.inr (by simp [branchMatrix]))
    | y i => exact hfix v (y i) (Or.inr (by simpa [branchMatrix] using (hd i).le))
  | x i =>
    cases b with
    | u => exact hfix (x i) u (Or.inr (by simpa [branchMatrix] using (hc i).le))
    | v => exact hfix (x i) v (Or.inr (by simp [branchMatrix]))
    | x j =>
      by_cases hij : i = j
      · subst j; exact hfix _ _ (Or.inl rfl)
      · exact hfix _ _ (Or.inr (by simp [branchMatrix, hij]))
    | y j =>
      by_cases hij : i = j
      · subst j; simp [branchMatrix]
      · have h := hfix (x i) (y j) (Or.inr (by simp [branchMatrix, hij]))
        simpa [branchMatrix, hij] using h
  | y i =>
    cases b with
    | u => exact hfix (y i) u (Or.inr (by simp [branchMatrix]))
    | v => exact hfix (y i) v (Or.inr (by simpa [branchMatrix] using (hd i).le))
    | x j =>
      by_cases hij : i = j
      · subst j
        simpa [branchMatrix] using hB.isHermitian.isSymm.apply (x i) (y i)
      · have h := hfix (y i) (x j) (Or.inr (by simp [branchMatrix, Ne.symm hij]))
        simpa [branchMatrix, Ne.symm hij] using h
    | y j =>
      by_cases hij : i = j
      · subst j; exact hfix _ _ (Or.inl rfl)
      · exact hfix _ _ (Or.inr (by simp [branchMatrix, hij]))

/-- The positive-entry box reduction of the normalized three-branch matrix.
The proper-subgraph result is used precisely for box points with a vanished
branch entry. The five-vertex positive definite selection blocks are inherited
from the initial matrix because none contains a matching x–y pair. -/
theorem spn_of_selection_blocks_and_zero_branch_spn
    (hA : COP (branchMatrix r c d t))
    (hr : 0 < r) (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i) (ht : ∀ i, 0 < t i)
    (hPD : SelectionPositiveDefinite (branchMatrix r c d t))
    (hzeroBranch : ∀ t' : Fin 3 → ℝ, (∀ i, 0 ≤ t' i ∧ t' i ≤ t i) →
      COP (branchMatrix r c d t') → (∃ i, t' i = 0) →
      SPN (branchMatrix r c d t')) :
    SPN (branchMatrix r c d t) := by
  classical
  obtain ⟨B, hB, hbox, hirr⟩ := hA.exists_irreducible_offDiag_below
  let t' : Fin 3 → ℝ := fun i => B (x i) (y i)
  have hshape : B = branchMatrix r c d t' :=
    branchMatrix_of_entry_box hc hd hr hB hbox
  have htbox (i : Fin 3) : 0 ≤ t' i ∧ t' i ≤ t i := by
    have h := hbox (x i) (y i)
    simpa [t', branchMatrix, min_eq_left (ht i).le] using h
  have hB' : COP (branchMatrix r c d t') := hshape ▸ hB
  have hspnB : SPN B := by
    by_cases hzero : ∃ i, t' i = 0
    · exact hshape.symm ▸ hzeroBranch t' htbox hB' hzero
    · have ht' (i : Fin 3) : 0 < t' i :=
        lt_of_le_of_ne (htbox i).1 (fun h => hzero ⟨i, h.symm⟩)
      have hPD' : SelectionPositiveDefinite (branchMatrix r c d t') := by
        intro pick hp
        rw [selection_blocks_independent_of_t (t := t) t' pick hp]
        exact hPD pick hp
      have hirr' (i : Fin 3) (ε : ℝ) (hε : 0 < ε) :
          ¬ COP (branchMatrix r c d t' - ε • offDiagPair (x i) (y i)) := by
        rw [← hshape]
        exact hirr (x i) (y i) (by simp) (ht' i) ε hε
      exact hshape.symm ▸ spn_of_irreducible_branches hB' hr hc hd ht' hPD' hirr'
  exact hspnB.of_le hA.isHermitian (fun a b => (hbox a b).2)

end D5.S3.QuadraticForms.H3ContactBridge
