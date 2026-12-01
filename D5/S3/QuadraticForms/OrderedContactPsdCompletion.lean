/- GID: D5/S3/QuadraticForms/OrderedContactPsdCompletion
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/OrderedContactPsdCompletion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered positive contacts force a rank-five PSD minorant of the three-branch matrix. -/

module

import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
An ordered contact on each of three branches determines a positive semidefinite
minorant of the normalized eight-vertex matrix. The contact blocks share five
vertices at each extension. Their quadratic zeros determine the extra Gram vectors
and yield the determinant signs controlling the three entries outside the blocks.
-/

@[expose] public section

open Matrix
open scoped BigOperators InnerProductSpace

namespace D5.S3.QuadraticForms.OrderedContactPsdCompletion

noncomputable section

/-- The vertices of three length-three branches and their common hub edge. -/
inductive BranchVertex
  | u | v | x (i : Fin 3) | y (i : Fin 3)
  deriving DecidableEq, Fintype

open BranchVertex

/-- The normalized matrix with branch signs `(-,+,-)` and a negative hub edge. -/
def branchMatrix (r : ℝ) (c d t : Fin 3 → ℝ) : Matrix BranchVertex BranchVertex ℝ
  | u, u | v, v => 1
  | u, v | v, u => -r
  | u, x i | x i, u => -c i
  | v, y i | y i, v => -d i
  | x i, x j | y i, y j => if i = j then 1 else 0
  | x i, y j | y j, x i => if i = j then t i else 0
  | _, _ => 0

/-- The five-vertex selections ordered by the number of branches using their
`x` vertex. The hubs come first, followed by one vertex from each branch. -/
def selection (k : Fin 4) : Fin 5 → BranchVertex :=
  (![![u, v, y 0, y 1, y 2],
      ![u, v, x 0, y 1, y 2],
      ![u, v, x 0, x 1, y 2],
      ![u, v, x 0, x 1, x 2]] : Fin 4 → Fin 5 → BranchVertex) k

/-- The support of the contact on branch `i`. The extra vertex is `y i`. -/
def contactVertices (i : Fin 3) : Option (Fin 5) → BranchVertex
  | none => y i
  | some j => selection i.succ j

/-- Contact coefficients with the `v` component normalized to one. The components
on earlier and later single-vertex branches are respectively `c j * s i` and `d j`. -/
def contactCoefficients (c d s ξ η : Fin 3 → ℝ) (i : Fin 3) :
    Option (Fin 5) → ℝ
  | none => η i
  | some j =>
      (![![s 0, 1, ξ 0, d 1, d 2],
          ![s 1, 1, c 0 * s 1, ξ 1, d 2],
          ![s 2, 1, c 0 * s 2, c 1 * s 2, ξ 2]] : Fin 3 → Fin 5 → ℝ) i j

private def replaceByNone (k j : Fin 5) : Option (Fin 5) :=
  if j = k then none else some j

private theorem selection_two (j : Fin 5) :
    contactVertices 2 (replaceByNone 4 j) = selection 2 j := by
  fin_cases j <;> rfl

private theorem selection_one (j : Fin 5) :
    contactVertices 1 (replaceByNone 3 j) = selection 1 j := by
  fin_cases j <;> rfl

private theorem contact_covers :
    ∀ a b : BranchVertex,
      (∃ i p q, contactVertices i p = a ∧ contactVertices i q = b) ∨
      (∃ i j : Fin 3, j < i ∧ ((a = x i ∧ b = y j) ∨ (a = y j ∧ b = x i))) := by
  decide

section Extension

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def extendContact (z : Option ι → ℝ) (g : ι → E) : Option ι → E
  | none => (-(z none)⁻¹) • ∑ j, z (some j) • g j
  | some j => g j

private theorem extendContact_relation {z : Option ι → ℝ} (hz : z none ≠ 0) (g : ι → E) :
    ∑ j, z j • extendContact z g j = 0 := by
  rw [Fintype.sum_option]
  change z none • ((-(z none)⁻¹) • ∑ j, z (some j) • g j) + ∑ j, z (some j) • g j = 0
  rw [smul_smul, mul_neg, mul_inv_cancel₀ hz, neg_smul, one_smul, neg_add_cancel]

/-- The zero row equations fix the cross terms and then the squared length
of the extra vector. Its nonzero coefficient makes the vector relation determine
the extension uniquely. -/
private theorem extendContact_gram {A : Matrix (Option ι) (Option ι) ℝ}
    {z : Option ι → ℝ} (hz : z none ≠ 0) (hA : A.PosSemidef)
    (hzero : star z ⬝ᵥ A *ᵥ z = 0) {g : ι → E}
    (hg : ∀ i j, ⟪g i, g j⟫_ℝ = A (some i) (some j)) :
    ∀ i j, ⟪extendContact z g i, extendContact z g j⟫_ℝ = A i j := by
  have hker := hA.dotProduct_mulVec_zero_iff.mp hzero
  have hrow (i : Option ι) :
      A i none * z none + ∑ j, A i (some j) * z (some j) = 0 := by
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_option]
      using congrFun hker i
  have grow (i : Option ι) :
      ⟪extendContact z g i, extendContact z g none⟫_ℝ * z none +
        ∑ j, ⟪extendContact z g i, g j⟫_ℝ * z (some j) = 0 := by
    have he : ⟪extendContact z g i, ∑ j, z j • extendContact z g j⟫_ℝ = 0 := by
      rw [extendContact_relation hz, inner_zero_right]
    rw [inner_sum, Fintype.sum_option] at he
    simpa only [real_inner_smul_right, extendContact, mul_comm] using he
  have hcross (i : ι) : ⟪g i, extendContact z g none⟫_ℝ = A (some i) none := by
    have hv := grow (some i)
    change ⟪g i, extendContact z g none⟫_ℝ * z none +
      ∑ j, ⟪g i, g j⟫_ℝ * z (some j) = 0 at hv
    simp only [hg] at hv
    apply mul_right_cancel₀ hz
    nlinarith only [hv, hrow (some i)]
  have hcross' (i : ι) : ⟪extendContact z g none, g i⟫_ℝ = A none (some i) := by
    rw [real_inner_comm (g i) (extendContact z g none), hcross]
    simpa only [star_trivial] using hA.isHermitian.apply none (some i)
  intro i j
  cases i with
  | none =>
    cases j with
    | none =>
      have hv := grow none
      simp only [hcross'] at hv
      apply mul_right_cancel₀ hz
      nlinarith only [hv, hrow none]
    | some j => exact hcross' j
  | some i =>
    cases j with
    | none => exact hcross i
    | some j => exact hg i j

end Extension

private theorem projected_inner_lower_bound {r h t : ℝ} {s d b η : Fin 3 → ℝ}
    (hr : 0 < r) (hh : 0 < h) (ht : 0 < t)
    (hη : ∀ i, 0 < η i ∧ η i < d i)
    (hnorm : d 2 ^ 2 + b 2 ^ 2 = 1 - t ^ 2)
    (h₁ : s 0 * r - 1 + η 0 * d 0 + d 1 * d 1 + d 2 * d 2 = 0 ∧
      s 0 * h + η 0 * b 0 + d 1 * b 1 + d 2 * b 2 = 0)
    (h₂ : s 1 * r - 1 + η 1 * d 1 + d 2 * d 2 = 0 ∧
      s 1 * h + η 1 * b 1 + d 2 * b 2 = 0)
    (h₃ : s 2 * r - 1 + η 2 * d 2 = 0 ∧ s 2 * h + η 2 * b 2 = 0) :
    0 < 1 - d 2 ^ 2 ∧
      0 < d 0 * d 2 * t ^ 2 / (1 - d 2 ^ 2) ∧
      d 0 * d 2 * t ^ 2 / (1 - d 2 ^ 2) < d 0 * d 2 + b 0 * b 2 := by
  let D (i : Fin 3) := r * b i - h * d i
  -- D i is det(W,L_i). The tails in these determinants are e minus the later d_i L_i.
  let Δ₃ := -h
  let Δ₂ := Δ₃ - d 2 * D 2
  let Δ₁ := Δ₂ - d 1 * D 1
  let Δ₀ := Δ₁ - d 0 * D 0
  have hright₃ : Δ₃ = η 2 * D 2 := by
    dsimp [Δ₃, D]
    linear_combination h * h₃.1 - r * h₃.2
  have hright₂ : Δ₂ = η 1 * D 1 := by
    dsimp [Δ₂, Δ₃, D]
    linear_combination h * h₂.1 - r * h₂.2
  have hright₁ : Δ₁ = η 0 * D 0 := by
    dsimp [Δ₁, Δ₂, Δ₃, D]
    linear_combination h * h₁.1 - r * h₁.2
  have hleft₂ : Δ₂ = -(d 2 - η 2) * D 2 := by
    change Δ₃ - d 2 * D 2 = _
    rw [hright₃]
    ring
  have hleft₁ : Δ₁ = -(d 1 - η 1) * D 1 := by
    change Δ₂ - d 1 * D 1 = _
    rw [hright₂]
    ring
  have hleft₀ : Δ₀ = -(d 0 - η 0) * D 0 := by
    change Δ₁ - d 0 * D 0 = _
    rw [hright₁]
    ring
  have hΔ₃ : Δ₃ < 0 := neg_neg_of_pos hh
  have hD₃ : D 2 < 0 := by
    rw [hright₃] at hΔ₃
    exact (mul_neg_iff.mp hΔ₃).resolve_right (by
      rintro ⟨he, _⟩
      exact ((hη 2).1.not_gt he)) |>.2
  have hΔ₂ : 0 < Δ₂ := by
    rw [hleft₂]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (sub_pos.mpr (hη 2).2)) hD₃
  have hD₂ : 0 < D 1 := by
    rw [hright₂] at hΔ₂
    exact (mul_pos_iff.mp hΔ₂).resolve_right (by
      rintro ⟨he, _⟩
      exact ((hη 1).1.not_gt he)) |>.2
  have hΔ₁ : Δ₁ < 0 := by
    rw [hleft₁]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr (hη 1).2)) hD₂
  have hD₁ : D 0 < 0 := by
    rw [hright₁] at hΔ₁
    exact (mul_neg_iff.mp hΔ₁).resolve_right (by
      rintro ⟨he, _⟩
      exact ((hη 0).1.not_gt he)) |>.2
  have hΔ₀ : 0 < Δ₀ := by
    rw [hleft₀]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (sub_pos.mpr (hη 0).2)) hD₁
  have hb₁ : b 0 < (h / r) * d 0 := by
    rw [div_mul_eq_mul_div]
    apply (lt_div_iff₀ hr).2
    have hdiff : d 0 * D 0 = Δ₁ - Δ₀ := by dsimp [Δ₀]; ring
    have hsign : d 0 * D 0 < 0 := by
      rw [hdiff]
      exact sub_neg.mpr (hΔ₁.trans hΔ₀)
    have hD : r * b 0 - h * d 0 < 0 :=
      ((mul_neg_iff.mp hsign).resolve_right
        (fun he => ((hη 0).1.trans (hη 0).2).not_gt he.1)).2
    nlinarith only [hD]
  have hd₁ := (hη 0).1.trans (hη 0).2
  have hd₃ := (hη 2).1.trans (hη 2).2
  have hden : 0 < 1 - d 2 ^ 2 := by
    nlinarith only [hnorm, sq_nonneg (b 2), mul_pos ht ht]
  have hexpanded : Δ₂ = -h * (1 - d 2 ^ 2) - r * d 2 * b 2 := by
    dsimp [Δ₂, Δ₃, D]
    ring
  have hb₃ : b 2 < 0 := by
    by_contra! hb
    nlinarith only [hexpanded, hΔ₂, mul_pos hh hden, mul_nonneg (mul_pos hr hd₃).le hb]
  have hslope : h / r < -(d 2 * b 2) / (1 - d 2 ^ 2) := by
    apply (div_lt_div_iff₀ hr hden).2
    nlinarith only [hexpanded, hΔ₂]
  refine ⟨hden, div_pos (mul_pos (mul_pos hd₁ hd₃) (pow_pos ht 2)) hden, ?_⟩
  calc
    d 0 * d 2 * t ^ 2 / (1 - d 2 ^ 2) =
        d 0 * (d 2 + (-(d 2 * b 2) / (1 - d 2 ^ 2)) * b 2) := by
      apply (div_eq_iff hden.ne').2
      calc
        d 0 * d 2 * t ^ 2 = d 0 * d 2 * (1 - d 2 ^ 2 - b 2 ^ 2) := by
          rw [show 1 - d 2 ^ 2 - b 2 ^ 2 = t ^ 2 by linarith only [hnorm]]
        _ = d 0 * (d 2 + (-(d 2 * b 2) / (1 - d 2 ^ 2)) * b 2) * (1 - d 2 ^ 2) := by
          field_simp [hden.ne']
          <;> ring
    _ < d 0 * (d 2 + (h / r) * b 2) :=
      mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_neg_right hslope hb₃) _) hd₁
    _ < d 0 * d 2 + b 0 * b 2 := by
      have hmul := mul_lt_mul_of_neg_right hb₁ hb₃
      nlinarith only [hmul]

private abbrev GramSpace := EuclideanSpace ℝ (Fin 5)

private theorem inner_coordinates (a b : GramSpace) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero]
  change a 0 * b 0 + (a 1 * b 1 + (a 2 * b 2 + (a 3 * b 3 + a 4 * b 4))) = _
  ring

private theorem selection_three_gap {r : ℝ} {c d t : Fin 3 → ℝ}
    (hPD : ((branchMatrix r c d t).submatrix (selection 3) (selection 3)).PosDef) :
    0 < 1 - r ^ 2 - c 0 ^ 2 - c 1 ^ 2 - c 2 ^ 2 := by
  let w : Fin 5 → ℝ := ![1, r, c 0, c 1, c 2]
  have hw : w ≠ 0 := by
    intro he
    have hw0 : (1 : ℝ) = 0 := congrFun he (0 : Fin 5)
    exact one_ne_zero hw0
  have hq :
      star w ⬝ᵥ ((branchMatrix r c d t).submatrix (selection 3) (selection 3)) *ᵥ w =
        1 - r ^ 2 - c 0 ^ 2 - c 1 ^ 2 - c 2 ^ 2 := by
    norm_num [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.submatrix_apply,
      w, selection, branchMatrix, Fin.sum_univ_succ]
    ring
  exact hq ▸ hPD.dotProduct_mulVec_pos hw

private theorem eta_eq {r : ℝ} {c d t s ξ η : Fin 3 → ℝ} {i : Fin 3}
    (hPSD : ((branchMatrix r c d t).submatrix (contactVertices i) (contactVertices i)).PosSemidef)
    (hzero : let z := contactCoefficients c d s ξ η i
      star z ⬝ᵥ ((branchMatrix r c d t).submatrix (contactVertices i) (contactVertices i)) *ᵥ z = 0) :
    η i + t i * ξ i = d i := by
  dsimp at hzero
  have hz := hPSD.dotProduct_mulVec_zero_iff.mp hzero
  have hrow := congrFun hz none
  fin_cases i
  all_goals
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_option, Fin.sum_univ_succ,
      Matrix.submatrix_apply, contactVertices, selection, branchMatrix, contactCoefficients] at hrow ⊢
    nlinarith only [hrow]

/-- The three ordered positive contacts of the normalized three-branch matrix
give a rank-five PSD minorant. Its entries agree on all three contact blocks, and
each of the three lower cross-branch entries is strictly negative.

The two interval conditions are written after clearing the positive branch
denominators. The positive definiteness of the last five-vertex selection
suffices for the reverse extension, since each extra vertex has a nonzero contact
coefficient. -/
theorem exists_rank_five_psd_minorant_of_ordered_contacts
    {r : ℝ} {c d t s ξ η : Fin 3 → ℝ}
    (hr : 0 < r) (hc : ∀ i, 0 < c i) (ht : ∀ i, 0 < t i)
    (hξ : ∀ i, 0 < ξ i) (hη : ∀ i, 0 < η i)
    (horder : StrictMono s)
    (hactive : ∀ i, t i * d i < c i * s i ∧ t i * c i * s i < d i)
    (hseparated : ∀ i j, i ≠ j → c j * s i < t j * d j ∨ d j < t j * c j * s i)
    (hPD : ((branchMatrix r c d t).submatrix (selection 3) (selection 3)).PosDef)
    (hPSD : ∀ i,
      ((branchMatrix r c d t).submatrix (contactVertices i) (contactVertices i)).PosSemidef)
    (hzero : ∀ i, let z := contactCoefficients c d s ξ η i
      star z ⬝ᵥ ((branchMatrix r c d t).submatrix (contactVertices i) (contactVertices i)) *ᵥ z = 0) :
    ∃ P : Matrix BranchVertex BranchVertex ℝ,
      P.PosSemidef ∧ P.rank = 5 ∧
      (∀ a b, P a b ≤ branchMatrix r c d t a b) ∧
      (∀ i p q, P (contactVertices i p) (contactVertices i q) =
        branchMatrix r c d t (contactVertices i p) (contactVertices i q)) ∧
      (∀ i j : Fin 3, j < i → P (x i) (y j) < 0) ∧
      P (x 2) (y 0) < -(d 0 * d 2 * t 2) / (1 - d 2 ^ 2) := by
  let B := branchMatrix r c d t
  let z := contactCoefficients c d s ξ η
  have hηd (i : Fin 3) : 0 < η i ∧ η i < d i := by
    refine ⟨hη i, ?_⟩
    have hz := hzero i
    dsimp at hz
    nlinarith only [eta_eq (hPSD i) hz, mul_pos (ht i) (hξ i)]
  have hbelow (i j : Fin 3) (hij : i < j) : c j * s i < t j * d j := by
    obtain h | h := hseparated i j hij.ne
    · exact h
    · have hmono := mul_lt_mul_of_pos_left (horder hij) (mul_pos (ht j) (hc j))
      exact ((h.trans hmono).trans (hactive j).2).false.elim
  let gap := 1 - r ^ 2 - c 0 ^ 2 - c 1 ^ 2 - c 2 ^ 2
  have hgap : 0 < gap := selection_three_gap hPD
  let h := Real.sqrt gap
  have hpos : 0 < h := Real.sqrt_pos.2 hgap
  have hsq : h ^ 2 = gap := Real.sq_sqrt hgap.le
  let U : GramSpace := WithLp.toLp 2 ![-c 0, -c 1, -c 2, r, h]
  let V : GramSpace := EuclideanSpace.single 3 (-1)
  let X (i : Fin 3) : GramSpace := EuclideanSpace.single (Fin.castAdd 2 i) 1
  let base : Fin 5 → GramSpace := ![U, V, X 0, X 1, X 2]
  have hUU : ⟪U, U⟫_ℝ = 1 := by
    rw [inner_coordinates]
    change -c 0 * -c 0 + -c 1 * -c 1 + -c 2 * -c 2 + r * r + h * h = 1
    have hgap' : h * h = 1 - r ^ 2 - c 0 ^ 2 - c 1 ^ 2 - c 2 ^ 2 := by
      rw [← pow_two]
      exact hsq
    rw [hgap']
    ring
  have base_gram (i j : Fin 5) : ⟪base i, base j⟫_ℝ = B (selection 3 i) (selection 3 j) := by
    fin_cases i <;> fin_cases j
    · exact hUU
    all_goals
      norm_num [inner_coordinates, base, U, V, X, B, branchMatrix, selection, PiLp.toLp_apply,
        ← Fin.val_eq_val]

  -- Start with the last selection. Each extension adds the y vertex of its contact.
  let block₃ := extendContact (z 2) base
  have gram₃ (p q : Option (Fin 5)) :
      ⟪block₃ p, block₃ q⟫_ℝ = B (contactVertices 2 p) (contactVertices 2 q) :=
    extendContact_gram (hη 2).ne' (hPSD 2) (hzero 2) base_gram p q
  let base₂ (j : Fin 5) := block₃ (replaceByNone 4 j)
  have base₂_gram (i j : Fin 5) : ⟪base₂ i, base₂ j⟫_ℝ = B (selection 2 i) (selection 2 j) := by
    simpa only [base₂, selection_two] using gram₃ (replaceByNone 4 i) (replaceByNone 4 j)
  let block₂ := extendContact (z 1) base₂
  have gram₂ (p q : Option (Fin 5)) :
      ⟪block₂ p, block₂ q⟫_ℝ = B (contactVertices 1 p) (contactVertices 1 q) :=
    extendContact_gram (hη 1).ne' (hPSD 1) (hzero 1) base₂_gram p q
  let base₁ (j : Fin 5) := block₂ (replaceByNone 3 j)
  have base₁_gram (i j : Fin 5) : ⟪base₁ i, base₁ j⟫_ℝ = B (selection 1 i) (selection 1 j) := by
    simpa only [base₁, selection_one] using gram₂ (replaceByNone 3 i) (replaceByNone 3 j)
  let block₁ := extendContact (z 0) base₁
  have gram₁ (p q : Option (Fin 5)) :
      ⟪block₁ p, block₁ q⟫_ℝ = B (contactVertices 0 p) (contactVertices 0 q) :=
    extendContact_gram (hη 0).ne' (hPSD 0) (hzero 0) base₁_gram p q
  let Y : Fin 3 → GramSpace := ![block₁ none, block₂ none, block₃ none]
  let g : BranchVertex → GramSpace
    | u => U
    | v => V
    | x i => X i
    | y i => Y i
  have gv₃ : (fun p => g (contactVertices 2 p)) = block₃ := by
    funext p
    rcases p with _ | p
    · rfl
    · fin_cases p <;> rfl
  have gv₂ : (fun p => g (contactVertices 1 p)) = block₂ := by
    funext p
    rcases p with _ | p
    · rfl
    · fin_cases p <;> rfl
  have gv₁ : (fun p => g (contactVertices 0 p)) = block₁ := by
    funext p
    rcases p with _ | p
    · rfl
    · fin_cases p <;> rfl
  have contact_gram (i : Fin 3) (p q : Option (Fin 5)) :
      ⟪g (contactVertices i p), g (contactVertices i q)⟫_ℝ =
        B (contactVertices i p) (contactVertices i q) := by
    fin_cases i
    · change ⟪g (contactVertices 0 p), g (contactVertices 0 q)⟫_ℝ = _
      rw [show g (contactVertices 0 p) = block₁ p from congrFun gv₁ p,
        show g (contactVertices 0 q) = block₁ q from congrFun gv₁ q]
      exact gram₁ p q
    · change ⟪g (contactVertices 1 p), g (contactVertices 1 q)⟫_ℝ = _
      rw [show g (contactVertices 1 p) = block₂ p from congrFun gv₂ p,
        show g (contactVertices 1 q) = block₂ q from congrFun gv₂ q]
      exact gram₂ p q
    · change ⟪g (contactVertices 2 p), g (contactVertices 2 q)⟫_ℝ = _
      rw [show g (contactVertices 2 p) = block₃ p from congrFun gv₃ p,
        show g (contactVertices 2 q) = block₃ q from congrFun gv₃ q]
      exact gram₃ p q
  have relation (i : Fin 3) : ∑ p, z i p • g (contactVertices i p) = 0 := by
    fin_cases i
    · change (∑ p, z 0 p • (fun q => g (contactVertices 0 q)) p) = 0
      rw [gv₁]
      exact extendContact_relation (z := z 0) (hη 0).ne' base₁
    · change (∑ p, z 1 p • (fun q => g (contactVertices 1 q)) p) = 0
      rw [gv₂]
      exact extendContact_relation (z := z 1) (hη 1).ne' base₂
    · change (∑ p, z 2 p • (fun q => g (contactVertices 2 q)) p) = 0
      rw [gv₃]
      exact extendContact_relation (z := z 2) (hη 2).ne' base
  have rel₁ :
      η 0 • Y 0 + (s 0 • U + (V + (ξ 0 • X 0 + (d 1 • Y 1 + d 2 • Y 2)))) = 0 := by
    have hv := relation 0
    simp only [Fintype.sum_option, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hv
    change η 0 • Y 0 + (s 0 • U + ((1 : ℝ) • V +
      (ξ 0 • X 0 + (d 1 • Y 1 + d 2 • Y 2)))) = 0 at hv
    rwa [one_smul] at hv
  have rel₂ :
      η 1 • Y 1 + (s 1 • U + (V + ((c 0 * s 1) • X 0 + (ξ 1 • X 1 + d 2 • Y 2)))) = 0 := by
    have hv := relation 1
    simp only [Fintype.sum_option, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hv
    change η 1 • Y 1 + (s 1 • U + ((1 : ℝ) • V +
      ((c 0 * s 1) • X 0 + (ξ 1 • X 1 + d 2 • Y 2)))) = 0 at hv
    rwa [one_smul] at hv
  have rel₃ :
      η 2 • Y 2 + (s 2 • U + (V + ((c 0 * s 2) • X 0 + ((c 1 * s 2) • X 1 + ξ 2 • X 2)))) = 0 := by
    have hv := relation 2
    simp only [Fintype.sum_option, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hv
    change η 2 • Y 2 + (s 2 • U + ((1 : ℝ) • V +
      ((c 0 * s 2) • X 0 + ((c 1 * s 2) • X 1 + ξ 2 • X 2)))) = 0 at hv
    rwa [one_smul] at hv

  -- X coordinates are their Gram rows. Coordinates 3 and 4 are projection onto E.
  have inner_X (i : Fin 3) (w : GramSpace) : ⟪X i, w⟫_ℝ = w (Fin.castAdd 2 i) := by
    simp [X, EuclideanSpace.inner_single_left, conj_trivial]
  have coord_Y (i : Fin 3) : Y i 3 = d i := by
    have hi : ⟪V, Y i⟫_ℝ = -d i := by
      fin_cases i
      · exact contact_gram 0 (some 1) none
      · exact contact_gram 1 (some 1) none
      · exact contact_gram 2 (some 1) none
    have hv : ⟪V, Y i⟫_ℝ = -Y i 3 := by
      simp [V, EuclideanSpace.inner_single_left, conj_trivial]
    linarith only [hi, hv]
  have y₃_x₁ : Y 2 0 = 0 := (inner_X 0 (Y 2)).symm.trans (contact_gram 2 (some 2) none)
  have y₃_x₂ : Y 2 1 = 0 := (inner_X 1 (Y 2)).symm.trans (contact_gram 2 (some 3) none)
  have y₃_x₃ : Y 2 2 = t 2 := (inner_X 2 (Y 2)).symm.trans (contact_gram 2 (some 4) none)
  have y₂_x₂ : Y 1 1 = t 1 := (inner_X 1 (Y 1)).symm.trans (contact_gram 1 (some 3) none)
  have k₂₁ : Y 0 1 < 0 := by
    have hv := congrArg (fun w : GramSpace => w 1) rel₁
    norm_num [U, V, X, ← Fin.val_eq_val, PiLp.toLp_apply, smul_eq_mul, y₂_x₂, y₃_x₂] at hv
    have hneg := hbelow 0 1 (by decide)
    by_contra! hk
    nlinarith only [hv, hneg, mul_nonneg (hη 0).le hk]
  have k₃₂ : Y 1 2 < 0 := by
    have hv := congrArg (fun w : GramSpace => w 2) rel₂
    norm_num [U, V, X, ← Fin.val_eq_val, PiLp.toLp_apply, smul_eq_mul, y₃_x₃] at hv
    have hneg := hbelow 1 2 (by decide)
    by_contra! hk
    nlinarith only [hv, hneg, mul_nonneg (hη 1).le hk]
  let b (i : Fin 3) := Y i 4
  have b_eq (i : Fin 3) : Y i 4 = b i := rfl
  have hplanar₁ : s 0 * r - 1 + η 0 * d 0 + d 1 * d 1 + d 2 * d 2 = 0 ∧
      s 0 * h + η 0 * b 0 + d 1 * b 1 + d 2 * b 2 = 0 := by
    constructor
    · have hv := congrArg (fun w : GramSpace => w 3) rel₁
      norm_num [U, V, X, ← Fin.val_eq_val, PiLp.toLp_apply, smul_eq_mul, coord_Y] at hv
      nlinarith only [hv]
    · have hv := congrArg (fun w : GramSpace => w 4) rel₁
      norm_num [U, V, X, ← Fin.val_eq_val, PiLp.toLp_apply, smul_eq_mul, b_eq] at hv
      nlinarith only [hv]
  have hplanar₂ : s 1 * r - 1 + η 1 * d 1 + d 2 * d 2 = 0 ∧
      s 1 * h + η 1 * b 1 + d 2 * b 2 = 0 := by
    constructor
    · have hv := congrArg (fun w : GramSpace => w 3) rel₂
      norm_num [U, V, X, ← Fin.val_eq_val, PiLp.toLp_apply, smul_eq_mul, coord_Y] at hv
      nlinarith only [hv]
    · have hv := congrArg (fun w : GramSpace => w 4) rel₂
      norm_num [U, V, X, ← Fin.val_eq_val, PiLp.toLp_apply, smul_eq_mul, b_eq] at hv
      nlinarith only [hv]
  have hplanar₃ : s 2 * r - 1 + η 2 * d 2 = 0 ∧ s 2 * h + η 2 * b 2 = 0 := by
    constructor
    · have hv := congrArg (fun w : GramSpace => w 3) rel₃
      norm_num [U, V, X, ← Fin.val_eq_val, PiLp.toLp_apply, smul_eq_mul, coord_Y] at hv
      nlinarith only [hv]
    · have hv := congrArg (fun w : GramSpace => w 4) rel₃
      norm_num [U, V, X, ← Fin.val_eq_val, PiLp.toLp_apply, smul_eq_mul, b_eq] at hv
      nlinarith only [hv]
  have hnorm : d 2 ^ 2 + b 2 ^ 2 = 1 - t 2 ^ 2 := by
    have huv : ⟪Y 2, Y 2⟫_ℝ = 1 := contact_gram 2 none none
    rw [inner_coordinates, y₃_x₁, y₃_x₂, y₃_x₃, coord_Y] at huv
    change 0 * 0 + 0 * 0 + t 2 * t 2 + d 2 * d 2 + b 2 * b 2 = 1 at huv
    nlinarith only [huv]
  obtain ⟨hden, hpositive, hlower⟩ :=
    projected_inner_lower_bound hr hpos (ht 2) hηd hnorm hplanar₁ hplanar₂ hplanar₃
  have y_orth : Y 0 2 * t 2 + (d 0 * d 2 + b 0 * b 2) = 0 := by
    have huv : ⟪Y 0, Y 2⟫_ℝ = 0 := contact_gram 0 none (some 4)
    simp only [inner_coordinates, y₃_x₁, y₃_x₂, y₃_x₃, coord_Y, b_eq, mul_zero, zero_add] at huv
    nlinarith only [huv]
  have k₃₁_bound : Y 0 2 < -(d 0 * d 2 * t 2) / (1 - d 2 ^ 2) := by
    apply (lt_div_iff₀ hden).2
    apply lt_of_mul_lt_mul_right _ (ht 2).le
    have hscaled := (div_lt_iff₀ hden).1 hlower
    calc
      (Y 0 2 * (1 - d 2 ^ 2)) * t 2 = -(d 0 * d 2 + b 0 * b 2) * (1 - d 2 ^ 2) := by
        linear_combination (1 - d 2 ^ 2) * y_orth
      _ < -(d 0 * d 2 * t 2) * t 2 := by
        nlinarith only [hscaled]
  have k₃₁ : Y 0 2 < 0 := by
    by_contra! hk
    nlinarith only [y_orth, hpositive.trans hlower, mul_nonneg hk (ht 2).le]
  let P := Matrix.gram ℝ g
  have match_selection (i : Fin 5) : g (selection 3 i) = base i := by
    fin_cases i <;> rfl
  have hPsel : P.submatrix (selection 3) (selection 3) = B.submatrix (selection 3) (selection 3) := by
    ext i j
    change ⟪g (selection 3 i), g (selection 3 j)⟫_ℝ = B (selection 3 i) (selection 3 j)
    simpa only [match_selection] using base_gram i j
  have hrank_lower : 5 ≤ P.rank := by
    have hsub : (P.submatrix (selection 3) (selection 3)).rank = 5 := by
      rw [hPsel]
      simpa using Matrix.rank_of_isUnit _ hPD.isUnit
    rw [← hsub]
    exact Matrix.rank_submatrix_le P _ _
  let factor : Matrix (Fin 5) BranchVertex ℝ := fun k j => g j k
  have hfactor : P = factorᴴ * factor := by
    ext i j
    change ⟪g i, g j⟫_ℝ = ∑ k, star (factor k i) * factor k j
    simp [PiLp.inner_apply, factor, mul_comm]
  have hrank_upper : P.rank ≤ 5 := by
    rw [hfactor, Matrix.rank_conjTranspose_mul_self]
    simpa using factor.rank_le_card_height
  have hstrict (i j : Fin 3) (hij : j < i) : P (x i) (y j) < 0 := by
    change ⟪X i, Y j⟫_ℝ < 0
    rw [inner_X]
    fin_cases i <;> fin_cases j <;> first | exact k₂₁ | exact k₃₁ | exact k₃₂ | exact (by decide : ¬ _ < _) hij | (exfalso; exact (by decide : ¬ _ < _) hij)
  have last_bound : P (x 2) (y 0) < -(d 0 * d 2 * t 2) / (1 - d 2 ^ 2) := by
    change ⟪X 2, Y 0⟫_ℝ < _
    rw [inner_X]
    exact k₃₁_bound
  refine ⟨P, Matrix.posSemidef_gram ℝ g, le_antisymm hrank_upper hrank_lower,
    ?_, contact_gram, hstrict, last_bound⟩
  intro a b
  rcases contact_covers a b with ⟨i, p, q, rfl, rfl⟩ | ⟨i, j, hij, hpair⟩
  · exact (contact_gram i p q).le
  · have hzeroXY : B (x i) (y j) = 0 := ite_eq_right hij.ne'
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show branchMatrix r c d t (x i) (y j) = 0 from hzeroXY]
      exact (hstrict i j hij).le
    · rw [show branchMatrix r c d t (y j) (x i) = 0 from hzeroXY]
      change ⟪Y j, X i⟫_ℝ ≤ 0
      rw [real_inner_comm (X i) (Y j)]
      exact (hstrict i j hij).le

end
end D5.S3.QuadraticForms.OrderedContactPsdCompletion
