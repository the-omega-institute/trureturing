/- GID: D5/S3/QuadraticForms/H3ContactZeros
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/H3ContactZeros
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalized branch contacts, support and selection blocks. -/

import D5.S3.QuadraticForms.OrderedContactPsdCompletion
import D5.S3.LinearAlgebra.CopositiveContact
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Normalized zeros of a three-branch copositive matrix

Selection blocks contain the hubs and one vertex per branch. The contact
proof uses Dickinson–Dür–Gijben–Hildebrand, Theorem 2.6,
DOI 10.1016/j.laa.2012.10.014, and the two large-support criteria.
-/

open Matrix
open scoped BigOperators

namespace D5.S3.QuadraticForms.H3ContactBridge

open D5.S3.QuadraticForms.OrderedContactPsdCompletion
open BranchVertex
open D5.S3.LinearAlgebra.Copositive

private def vertexEquiv : Fin 8 ≃ BranchVertex where
  toFun := ![u, v, x 0, y 0, x 1, y 1, x 2, y 2]
  invFun
    | u => 0
    | v => 1
    | x i => (![2, 4, 6] : Fin 3 → Fin 8) i
    | y i => (![3, 5, 7] : Fin 3 → Fin 8) i
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    intro a
    cases a with
    | u => rfl
    | v => rfl
    | x i => fin_cases i <;> rfl
    | y i => fin_cases i <;> rfl

private theorem card_branchVertex : Fintype.card BranchVertex = 8 := by
  simpa using (Fintype.card_congr vertexEquiv.symm)

private theorem sum_vertices {R : Type*} [AddCommMonoid R] (f : BranchVertex → R) :
    (∑ a, f a) = f u + f v + ∑ j : Fin 3, (f (x j) + f (y j)) := by
  rw [← vertexEquiv.sum_comp f]
  simp [vertexEquiv, Fin.sum_univ_succ]
  <;> abel

variable {r : ℝ} {c d t : Fin 3 → ℝ}

private theorem mulVec_x (z : BranchVertex → ℝ) (i : Fin 3) :
    (branchMatrix r c d t *ᵥ z) (x i) =
      z (x i) + t i * z (y i) - c i * z u := by
  fin_cases i <;>
    simp [Matrix.mulVec_apply_eq_sum, sum_vertices, branchMatrix, Fin.sum_univ_three] <;> ring

private theorem mulVec_y (z : BranchVertex → ℝ) (i : Fin 3) :
    (branchMatrix r c d t *ᵥ z) (y i) =
      z (y i) + t i * z (x i) - d i * z v := by
  fin_cases i <;>
    simp [Matrix.mulVec_apply_eq_sum, sum_vertices, branchMatrix, Fin.sum_univ_three] <;> ring

private theorem mulVec_u (z : BranchVertex → ℝ) :
    (branchMatrix r c d t *ᵥ z) u = z u - r * z v - ∑ j, c j * z (x j) := by
  simp [Matrix.mulVec_apply_eq_sum, sum_vertices, branchMatrix, Fin.sum_univ_three]
  <;> ring

private theorem mulVec_v (z : BranchVertex → ℝ) :
    (branchMatrix r c d t *ᵥ z) v = z v - r * z u - ∑ j, d j * z (y j) := by
  simp [Matrix.mulVec_apply_eq_sum, sum_vertices, branchMatrix, Fin.sum_univ_three]
  <;> ring

private theorem quad_branch (z : BranchVertex → ℝ) :
    z ⬝ᵥ (branchMatrix r c d t *ᵥ z) =
      z u ^ 2 + z v ^ 2 - 2 * r * z u * z v +
        ∑ j : Fin 3, (z (x j) ^ 2 + z (y j) ^ 2 +
          2 * t j * z (x j) * z (y j) - 2 * c j * z u * z (x j) -
          2 * d j * z v * z (y j)) := by
  simp only [dotProduct, sum_vertices, mulVec_u, mulVec_v, mulVec_x, mulVec_y,
    Fin.sum_univ_three]
  ring

/-- Select both hubs and one designated vertex in each of the three branches. -/
def selectionWith (pick : Fin 3 → BranchVertex) : Fin 5 → BranchVertex :=
  ![u, v, pick 0, pick 1, pick 2]

private def selectionIndex : BranchVertex → Fin 5
  | u => 0
  | v => 1
  | x i | y i => i.succ.succ

private theorem selectionIndex_leftInverse {pick : Fin 3 → BranchVertex}
    (hp : ∀ i, pick i = x i ∨ pick i = y i) :
    Function.LeftInverse selectionIndex (selectionWith pick) := by
  intro i
  fin_cases i
  · rfl
  · rfl
  · rcases hp 0 with h | h <;> rw [show selectionWith pick 2 = pick 0 from rfl, h] <;> rfl
  · rcases hp 1 with h | h <;> rw [show selectionWith pick 3 = pick 1 from rfl, h] <;> rfl
  · rcases hp 2 with h | h <;> rw [show selectionWith pick 4 = pick 2 from rfl, h] <;> rfl

private theorem selectionWith_injective {pick : Fin 3 → BranchVertex}
    (hp : ∀ i, pick i = x i ∨ pick i = y i) :
    Function.Injective (selectionWith pick) :=
  (selectionIndex_leftInverse hp).injective

private theorem selectionWith_branch (pick : Fin 3 → BranchVertex) (i : Fin 3) :
    selectionWith pick i.succ.succ = pick i := by
  fin_cases i <;> rfl

private theorem selectionWith_last : selectionWith x = selection 3 := by
  funext i
  fin_cases i <;> rfl

/-- Every five-vertex choice block is positive definite. -/
def SelectionPositiveDefinite (A : Matrix BranchVertex BranchVertex ℝ) : Prop :=
  ∀ pick : Fin 3 → BranchVertex, (∀ i, pick i = x i ∨ pick i = y i) →
    (A.submatrix (selectionWith pick) (selectionWith pick)).PosDef

private theorem sum_restrict {κ : Type*} [Fintype κ] (e : κ ↪ BranchVertex)
    (f : BranchVertex → ℝ) (hf : ∀ a, a ∉ Set.range e → f a = 0) :
    (∑ a, f a) = ∑ j, f (e j) := by
  classical
  symm
  calc
    (∑ j, f (e j)) = (Finset.univ.map e).sum f := (Finset.sum_map _ _ _).symm
    _ = ∑ a, f a := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      apply hf
      rintro ⟨j, rfl⟩
      exact ha (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)

theorem restricted_gradient {κ : Type*} [Fintype κ]
    (A : Matrix BranchVertex BranchVertex ℝ) (z : BranchVertex → ℝ)
    (e : κ ↪ BranchVertex) (hoff : ∀ a, a ∉ Set.range e → z a = 0) (j : κ) :
    (A.submatrix e e *ᵥ (z ∘ e)) j = (A *ᵥ z) (e j) := by
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.submatrix_apply, Function.comp_apply]
  symm
  exact sum_restrict e (fun a => A (e j) a * z a)
    (fun a ha => by rw [hoff a ha, mul_zero])

private theorem card_branch_pred (p : BranchVertex → Prop) [DecidablePred p]
    (hu : p u) (hv : p v) (hp : ∀ i, p (x i) ∨ p (y i)) :
    (Finset.univ.filter p).card =
      5 + (Finset.univ.filter fun i : Fin 3 => p (x i) ∧ p (y i)).card := by
  have hpair (i : Fin 3) :
      (if p (x i) then 1 else 0 : ℕ) + (if p (y i) then 1 else 0) =
        1 + (if p (x i) ∧ p (y i) then 1 else 0) := by
    by_cases hx : p (x i) <;> by_cases hy : p (y i)
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · exact False.elim ((hp i).elim hx hy)
  calc
    _ = ∑ a : BranchVertex, if p a then (1 : ℕ) else 0 := by simp
    _ = 1 + 1 + ∑ i : Fin 3,
        ((if p (x i) then 1 else 0) + (if p (y i) then 1 else 0)) := by
      rw [sum_vertices]
      simp [hu, hv]
    _ = _ := by
      simp_rw [hpair]
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_boole] <;> omega

private theorem card_branch_pred_six (p : BranchVertex → Prop) [DecidablePred p]
    (hu : p u) (hv : p v) (hp : ∀ i, p (x i) ∨ p (y i))
    {i : Fin 3} (hi : p (x i) ∧ p (y i)) :
    6 ≤ (Finset.univ.filter p).card := by
  rw [card_branch_pred p hu hv hp]
  have hs : ({i} : Finset (Fin 3)) ⊆
      Finset.univ.filter (fun j => p (x j) ∧ p (y j)) := by
    intro j hj
    have hji : j = i := Finset.mem_singleton.mp hj
    subst j
    simp [hi]
  have h := Finset.card_le_card hs
  simp only [Finset.card_singleton] at h
  omega

private theorem card_branch_pred_seven (p : BranchVertex → Prop) [DecidablePred p]
    (hu : p u) (hv : p v) (hp : ∀ i, p (x i) ∨ p (y i))
    {i j : Fin 3} (hij : i ≠ j)
    (hi : p (x i) ∧ p (y i)) (hj : p (x j) ∧ p (y j)) :
    7 ≤ (Finset.univ.filter p).card := by
  rw [card_branch_pred p hu hv hp]
  have hs : ({i, j} : Finset (Fin 3)) ⊆
      Finset.univ.filter (fun k => p (x k) ∧ p (y k)) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp [hi]
    · simp [hj]
  have h := Finset.card_le_card hs
  have htwo : ({i, j} : Finset (Fin 3)).card = 2 := by simp [hij]
  omega

private theorem contact_hubs {z : BranchVertex → ℝ} {i : Fin 3}
    (hc : 0 < c i) (hd : 0 < d i) (ht : 0 < t i)
    (hz : ∀ a, 0 ≤ z a) (hs : 0 < z (x i) + z (y i))
    (hx : (branchMatrix r c d t *ᵥ z) (x i) = 0)
    (hy : (branchMatrix r c d t *ᵥ z) (y i) = 0) :
    0 < z u ∧ 0 < z v := by
  rw [mulVec_x] at hx
  rw [mulVec_y] at hy
  have hp : 0 < z (x i) + t i * z (y i) := by
    by_cases h : 0 < z (x i)
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg ht.le (hz _))
    · have hypos : 0 < z (y i) := by linarith
      exact add_pos_of_nonneg_of_pos (hz _) (mul_pos ht hypos)
  have hq : 0 < z (y i) + t i * z (x i) := by
    by_cases h : 0 < z (y i)
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg ht.le (hz _))
    · have hxpos : 0 < z (x i) := by linarith
      exact add_pos_of_nonneg_of_pos (hz _) (mul_pos ht hxpos)
  constructor
  · by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hc.le h
    linarith
  · by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hd.le h
    linarith

private def moveBranch (z : BranchVertex → ℝ) (i : Fin 3) (a : ℝ) : BranchVertex → ℝ
  | x j => if j = i then z (x j) + a else z (x j)
  | y j => if j = i then z (y j) - a else z (y j)
  | v => z v
  | u => z u

private theorem moveBranch_nonneg {z : BranchVertex → ℝ} {i : Fin 3} {a : ℝ}
    (hz : ∀ j, 0 ≤ z j) (hl : -z (x i) ≤ a) (hr : a ≤ z (y i)) :
    ∀ j, 0 ≤ moveBranch z i a j := by
  intro j
  cases j with
  | u => exact hz u
  | v => exact hz v
  | x j =>
    by_cases h : j = i
    · subst j; simpa [moveBranch] using (show 0 ≤ z (x i) + a by linarith)
    · simpa [moveBranch, h] using hz (x j)
  | y j =>
    by_cases h : j = i
    · subst j; simpa [moveBranch] using (show 0 ≤ z (y i) - a by linarith)
    · simpa [moveBranch, h] using hz (y j)

private theorem quad_moveBranch (z : BranchVertex → ℝ) (i : Fin 3) (a : ℝ) :
    moveBranch z i a ⬝ᵥ (branchMatrix r c d t *ᵥ moveBranch z i a) =
      z ⬝ᵥ (branchMatrix r c d t *ᵥ z) +
        2 * a * ((branchMatrix r c d t *ᵥ z) (x i) -
          (branchMatrix r c d t *ᵥ z) (y i)) + 2 * (1 - t i) * a ^ 2 := by
  fin_cases i <;>
    simp [quad_branch, moveBranch, mulVec_x, mulVec_y, Fin.sum_univ_three] <;> ring

private def hubBranchTriple (i : Fin 3) : Fin 3 ↪ BranchVertex :=
  ⟨![u, x i, y i], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢⟩

/-- A contact in a positive branch forces its positive entry to be strictly less
than one. For a value greater than one a feasible transfer along x−y has negative
quadratic value. At one the equal-sum transfer yields a PSD support containing
the hub and both branch vertices, contradicting the PSD kernel identity. -/
private theorem contact_t_lt_one (hA : COP (branchMatrix r c d t))
    {i : Fin 3} (hc : 0 < c i) (hd : 0 < d i) (ht : 0 < t i)
    {z : BranchVertex → ℝ} (hz : ∀ a, 0 ≤ z a)
    (hq : z ⬝ᵥ (branchMatrix r c d t *ᵥ z) = 0)
    (hs : 0 < z (x i) + z (y i))
    (hx : (branchMatrix r c d t *ᵥ z) (x i) = 0)
    (hy : (branchMatrix r c d t *ᵥ z) (y i) = 0) :
    t i < 1 := by
  have hu := (contact_hubs hc hd ht hz hs hx hy).1
  have hle : t i ≤ 1 := by
    by_contra! h
    let a := if 0 < z (y i) then z (y i) else -z (x i)
    have hal : -z (x i) ≤ a := by
      dsimp [a]
      split_ifs <;> linarith [hz (x i), hz (y i)]
    have har : a ≤ z (y i) := by
      dsimp [a]
      split_ifs <;> linarith [hz (x i), hz (y i)]
    have ha : a ≠ 0 := by
      dsimp [a]
      split_ifs with hpos
      · exact hpos.ne'
      · have hxp : 0 < z (x i) := by linarith [hz (y i)]
        exact neg_ne_zero.mpr hxp.ne'
    have hneg := mul_neg_of_neg_of_pos (show 2 * (1 - t i) < 0 by linarith)
      (sq_pos_of_ne_zero ha)
    have hnonneg := hA.quad_nonneg (moveBranch_nonneg hz hal har)
    rw [quad_moveBranch, hx, hy, hq, sub_self, mul_zero, add_zero, zero_add] at hnonneg
    exact (not_lt_of_ge hnonneg) hneg
  by_contra! hge
  have heq : t i = 1 := le_antisymm hle hge
  let a := (z (y i) - z (x i)) / 2
  let w := moveBranch z i a
  have hw : ∀ j, 0 ≤ w j := moveBranch_nonneg hz (by dsimp [a]; linarith)
    (by dsimp [a]; linarith)
  have hwq : w ⬝ᵥ (branchMatrix r c d t *ᵥ w) = 0 := by
    dsimp only [w]
    rw [quad_moveBranch, hq, hx, hy, heq]
    ring
  have hxp : 0 < w (x i) := by
    simp [w, moveBranch, a]
    linarith
  have hyp : 0 < w (y i) := by
    simp [w, moveBranch, a]
    linarith
  have hP := hA.posSemidef_submatrix_of_support hw hwq (hubBranchTriple i)
    (by
      intro j
      fin_cases j
      · exact hu
      · exact hxp
      · exact hyp)
  let contrast : Fin 3 → ℝ := ![0, 1, -1]
  have hcontrast :
      star contrast ⬝ᵥ ((branchMatrix r c d t).submatrix
        (hubBranchTriple i) (hubBranchTriple i)) *ᵥ contrast = 0 := by
    norm_num [star_trivial, contrast, dotProduct, Matrix.mulVec_apply_eq_sum,
      Matrix.submatrix_apply, hubBranchTriple, branchMatrix, Fin.sum_univ_three, heq]
  have hker := hP.dotProduct_mulVec_zero_iff.mp hcontrast
  have hrow := congrFun hker (0 : Fin 3)
  simp [contrast, Matrix.mulVec_apply_eq_sum, Matrix.submatrix_apply,
    hubBranchTriple, branchMatrix, Fin.sum_univ_three] at hrow
  linarith

private theorem normalize_contact {i : Fin 3} (hc : 0 < c i) (hd : 0 < d i) (ht : 0 < t i)
    {z : BranchVertex → ℝ} (hz : ∀ a, 0 ≤ z a)
    (hq : z ⬝ᵥ (branchMatrix r c d t *ᵥ z) = 0)
    (hs : 0 < z (x i) + z (y i))
    (hx : (branchMatrix r c d t *ᵥ z) (x i) = 0)
    (hy : (branchMatrix r c d t *ᵥ z) (y i) = 0) :
    ∃ w : BranchVertex → ℝ, (∀ a, 0 ≤ w a) ∧
      w ⬝ᵥ (branchMatrix r c d t *ᵥ w) = 0 ∧ 0 < w u ∧ w v = 1 ∧
      (branchMatrix r c d t *ᵥ w) (x i) = 0 ∧
      (branchMatrix r c d t *ᵥ w) (y i) = 0 := by
  obtain ⟨hu, hv⟩ := contact_hubs hc hd ht hz hs hx hy
  let w : BranchVertex → ℝ := (z v)⁻¹ • z
  refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact mul_nonneg (inv_nonneg.mpr hv.le) (hz a)
  · dsimp only [w]
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hq]
    simp
  · exact mul_pos (inv_pos.mpr hv) hu
  · change (z v)⁻¹ * z v = 1
    exact inv_mul_cancel₀ hv.ne'
  · dsimp only [w]
    rw [Matrix.mulVec_smul]
    change (z v)⁻¹ * (branchMatrix r c d t *ᵥ z) (x i) = 0
    rw [hx, mul_zero]
  · dsimp only [w]
    rw [Matrix.mulVec_smul]
    change (z v)⁻¹ * (branchMatrix r c d t *ᵥ z) (y i) = 0
    rw [hy, mul_zero]

private inductive BranchRegime (a b t X Y : ℝ) : Prop
  | both (hx : 0 < X) (hy : 0 < Y) (hl : t * b < a) (hr : t * a < b)
  | left (hx : X = a) (hy : Y = 0) (hr : b ≤ t * a)
  | right (hx : X = 0) (hy : Y = b) (hl : a ≤ t * b)

private theorem branch_regime {a b t X Y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (ht1 : t < 1)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hgX : 0 ≤ X + t * Y - a) (hgY : 0 ≤ Y + t * X - b)
    (hcX : 0 < X → X + t * Y - a = 0)
    (hcY : 0 < Y → Y + t * X - b = 0) :
    BranchRegime a b t X Y := by
  by_cases hx : 0 < X
  · have ex := hcX hx
    by_cases hy : 0 < Y
    · have ey := hcY hy
      have hpos : 0 < 1 - t * t := by
        nlinarith [mul_pos ht (sub_pos.mpr ht1)]
      have e1 : a - t * b = (1 - t * t) * X := by
        calc
          a - t * b = (X + t * Y) - t * (Y + t * X) := by
            rw [show a = X + t * Y by linarith, show b = Y + t * X by linarith]
          _ = _ := by ring
      have e2 : b - t * a = (1 - t * t) * Y := by
        calc
          b - t * a = (Y + t * X) - t * (X + t * Y) := by
            rw [show b = Y + t * X by linarith, show a = X + t * Y by linarith]
          _ = _ := by ring
      have h1 := mul_pos hpos hx
      have h2 := mul_pos hpos hy
      rw [← e1] at h1
      rw [← e2] at h2
      exact .both hx hy (sub_pos.mp h1) (sub_pos.mp h2)
    · have hy0 : Y = 0 := le_antisymm (le_of_not_gt hy) hY
      rw [hy0, mul_zero] at ex
      have hx0 : X = a := by linarith
      exact .left hx0 hy0 (by simpa [hx0, hy0] using sub_nonneg.mp hgY)
  · have hx0 : X = 0 := le_antisymm (le_of_not_gt hx) hX
    have hy : 0 < Y := by
      by_contra! h
      have hy0 : Y = 0 := le_antisymm h hY
      rw [hx0, hy0, mul_zero, zero_add] at hgX
      linarith
    have ey := hcY hy
    rw [hx0, mul_zero] at ey
    have hy0 : Y = b := by linarith
    exact .right hx0 hy0 (by simpa [hx0, hy0] using sub_nonneg.mp hgX)

private theorem all_branch_regimes (hA : COP (branchMatrix r c d t))
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (ht : ∀ i, 0 < t i) (ht1 : ∀ i, t i < 1)
    {z : BranchVertex → ℝ} (hz : ∀ a, 0 ≤ z a)
    (hq : z ⬝ᵥ (branchMatrix r c d t *ᵥ z) = 0)
    (hu : 0 < z u) (hv : z v = 1) (i : Fin 3) :
    BranchRegime (c i * z u) (d i) (t i) (z (x i)) (z (y i)) := by
  have hgX := hA.mulVec_nonneg_of_zero hz hq (x i)
  have hgY := hA.mulVec_nonneg_of_zero hz hq (y i)
  rw [mulVec_x] at hgX
  rw [mulVec_y, hv, mul_one] at hgY
  apply branch_regime (mul_pos (hc i) hu) (hd i) (ht i) (ht1 i)
    (hz _) (hz _) hgX hgY
  · intro hp
    have hg := hA.mulVec_eq_zero_of_pos hz hq hp
    rwa [mulVec_x] at hg
  · intro hp
    have hg := hA.mulVec_eq_zero_of_pos hz hq hp
    rwa [mulVec_y, hv, mul_one] at hg

private theorem one_positive_per_branch {z : BranchVertex → ℝ}
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i) (hu : 0 < z u)
    (hmode : ∀ i, BranchRegime (c i * z u) (d i) (t i) (z (x i)) (z (y i))) :
    ∀ i, 0 < z (x i) ∨ 0 < z (y i) := by
  intro i
  cases hmode i with
  | both hx hy _ _ => exact Or.inl hx
  | left hx _ _ =>
    left
    rw [hx]
    exact mul_pos (hc i) hu
  | right _ hy _ =>
    right
    rw [hy]
    exact hd i

private theorem exists_double_branch (hA : COP (branchMatrix r c d t))
    (hPD : SelectionPositiveDefinite (branchMatrix r c d t))
    {z : BranchVertex → ℝ} (hz : ∀ a, 0 ≤ z a)
    (hq : z ⬝ᵥ (branchMatrix r c d t *ᵥ z) = 0)
    (hu : 0 < z u) (hv : 0 < z v)
    (hone : ∀ i : Fin 3, 0 < z (x i) ∨ 0 < z (y i)) :
    ∃ i : Fin 3, 0 < z (x i) ∧ 0 < z (y i) := by
  classical
  by_contra hnone
  let pick (i : Fin 3) := if 0 < z (x i) then x i else y i
  have hpick (i : Fin 3) : pick i = x i ∨ pick i = y i := by
    dsimp [pick]
    split_ifs <;> simp
  let e : Fin 5 ↪ BranchVertex :=
    ⟨selectionWith pick, selectionWith_injective hpick⟩
  have hpos (i : Fin 3) : 0 < z (pick i) := by
    dsimp [pick]
    split_ifs with hp
    · exact hp
    · exact (hone i).resolve_left hp
  have hepos (j : Fin 5) : 0 < z (e j) := by
    fin_cases j
    · exact hu
    · exact hv
    · exact hpos 0
    · exact hpos 1
    · exact hpos 2
  have hoff (a : BranchVertex) (ha : a ∉ Set.range e) : z a = 0 := by
    cases a with
    | u => exact False.elim (ha ⟨0, rfl⟩)
    | v => exact False.elim (ha ⟨1, rfl⟩)
    | x i =>
      by_cases h : 0 < z (x i)
      · exfalso
        apply ha
        refine ⟨i.succ.succ, ?_⟩
        change selectionWith pick i.succ.succ = x i
        rw [selectionWith_branch]
        simp [pick, h]
      · exact le_antisymm (le_of_not_gt h) (hz _)
    | y i =>
      by_cases h : 0 < z (x i)
      · exact le_antisymm (le_of_not_gt (fun hy => hnone ⟨i, h, hy⟩)) (hz _)
      · exfalso
        apply ha
        refine ⟨i.succ.succ, ?_⟩
        change selectionWith pick i.succ.succ = y i
        rw [selectionWith_branch]
        simp [pick, h]
  have hker : (branchMatrix r c d t).submatrix e e *ᵥ (z ∘ e) = 0 := by
    funext j
    change ((branchMatrix r c d t).submatrix e e *ᵥ (z ∘ e)) j = 0
    rw [restricted_gradient _ _ e hoff j]
    exact hA.mulVec_eq_zero_of_pos hz hq (hepos j)
  have hne : z ∘ e ≠ 0 := by
    intro h
    have h0 := congrFun h (0 : Fin 5)
    change z u = 0 at h0
    exact hu.ne' h0
  have hP : ((branchMatrix r c d t).submatrix e e).PosDef := hPD pick hpick
  have hlt := hP.dotProduct_mulVec_pos hne
  rw [hker, dotProduct_zero] at hlt
  exact (lt_irrefl (0 : ℝ)) hlt

private theorem at_most_one_double (hA : COP (branchMatrix r c d t))
    (hnot : ¬ SPN (branchMatrix r c d t))
    {z : BranchVertex → ℝ} (hz : ∀ a, 0 ≤ z a)
    (hq : z ⬝ᵥ (branchMatrix r c d t *ᵥ z) = 0)
    (hu : 0 < z u) (hv : 0 < z v)
    (hone : ∀ i : Fin 3, 0 < z (x i) ∨ 0 < z (y i))
    {i j : Fin 3} (hij : i ≠ j)
    (hi : 0 < z (x i) ∧ 0 < z (y i)) (hj : 0 < z (x j) ∧ 0 < z (y j)) :
    False := by
  classical
  apply hnot (hA.spn_of_large_zero_support hz hq ?_)
  rw [card_branchVertex]
  exact card_branch_pred_seven (fun a => 0 < z a) hu hv hone hij hi hj

private theorem no_other_contact (hA : COP (branchMatrix r c d t))
    (hnot : ¬ SPN (branchMatrix r c d t))
    {z : BranchVertex → ℝ} (hz : ∀ a, 0 ≤ z a)
    (hq : z ⬝ᵥ (branchMatrix r c d t *ᵥ z) = 0)
    (hu : 0 < z u) (hv : 0 < z v)
    (hone : ∀ i : Fin 3, 0 < z (x i) ∨ 0 < z (y i))
    {i j : Fin 3} (hij : i ≠ j) (hi : 0 < z (x i) ∧ 0 < z (y i))
    (hjx : (branchMatrix r c d t *ᵥ z) (x j) = 0)
    (hjy : (branchMatrix r c d t *ᵥ z) (y j) = 0) :
    False := by
  classical
  have hg (a : BranchVertex) (hp : 0 < z a) :
      (branchMatrix r c d t *ᵥ z) a = 0 :=
    hA.mulVec_eq_zero_of_pos hz hq hp
  have hGone (k : Fin 3) :
      (branchMatrix r c d t *ᵥ z) (x k) = 0 ∨
        (branchMatrix r c d t *ᵥ z) (y k) = 0 :=
    (hone k).imp (hg _) (hg _)
  apply hnot (hA.spn_of_large_zero_support_and_gradient hz hq ?_ ?_)
  · rw [card_branchVertex]
    exact card_branch_pred_six (fun a => 0 < z a) hu hv hone hi
  · rw [card_branchVertex]
    exact card_branch_pred_seven (fun a => (branchMatrix r c d t *ᵥ z) a = 0)
      (hg _ hu) (hg _ hv) hGone hij ⟨hg _ hi.1, hg _ hi.2⟩ ⟨hjx, hjy⟩

structure BranchContact (r : ℝ) (c d t : Fin 3 → ℝ) (i : Fin 3) where
  z : BranchVertex → ℝ
  nonneg : ∀ a, 0 ≤ z a
  quad_zero : z ⬝ᵥ (branchMatrix r c d t *ᵥ z) = 0
  hub_pos : 0 < z u
  hub_one : z v = 1
  x_pos : 0 < z (x i)
  y_pos : 0 < z (y i)
  active : t i * d i < c i * z u ∧ t i * c i * z u < d i
  separated : ∀ j, i ≠ j →
    (c j * z u < t j * d j ∧ z (x j) = 0 ∧ z (y j) = d j) ∨
    (d j < t j * c j * z u ∧ z (y j) = 0 ∧ z (x j) = c j * z u)

private theorem normalized_contact_structure
    (hA : COP (branchMatrix r c d t)) (hnot : ¬ SPN (branchMatrix r c d t))
    (hPD : SelectionPositiveDefinite (branchMatrix r c d t))
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (ht : ∀ i, 0 < t i) (ht1 : ∀ i, t i < 1)
    {i : Fin 3} {z : BranchVertex → ℝ} (hz : ∀ a, 0 ≤ z a)
    (hq : z ⬝ᵥ (branchMatrix r c d t *ᵥ z) = 0)
    (hu : 0 < z u) (hv : z v = 1)
    (hgx : (branchMatrix r c d t *ᵥ z) (x i) = 0)
    (hgy : (branchMatrix r c d t *ᵥ z) (y i) = 0) :
    Nonempty (BranchContact r c d t i) := by
  have hvpos : 0 < z v := by rw [hv]; exact zero_lt_one
  have hmode := all_branch_regimes hA hc hd ht ht1 hz hq hu hv
  have hone := one_positive_per_branch hc hd hu hmode
  obtain ⟨k, hk⟩ := exists_double_branch hA hPD hz hq hu hvpos hone
  have hki : k = i := by
    by_contra hki
    exact no_other_contact hA hnot hz hq hu hvpos hone hki hk hgx hgy
  subst k
  have hactive : t i * d i < c i * z u ∧ t i * c i * z u < d i := by
    cases hmode i with
    | both _ _ hl hr => exact ⟨hl, by simpa [mul_assoc] using hr⟩
    | left _ hy _ => exact False.elim (hk.2.ne' hy)
    | right hx _ _ => exact False.elim (hk.1.ne' hx)
  refine ⟨⟨z, hz, hq, hu, hv, hk.1, hk.2, hactive, ?_⟩⟩
  intro j hij
  have hforbid : (branchMatrix r c d t *ᵥ z) (x j) = 0 →
      (branchMatrix r c d t *ᵥ z) (y j) = 0 → False :=
    no_other_contact hA hnot hz hq hu hvpos hone hij hk
  cases hmode j with
  | both hx hy _ _ =>
    exact False.elim (at_most_one_double hA hnot hz hq hu hvpos hone hij hk ⟨hx, hy⟩)
  | left hx hy hbound =>
    have hstrict : d j < t j * c j * z u := by
      have hle : d j ≤ t j * c j * z u := by simpa [mul_assoc] using hbound
      refine lt_of_le_of_ne hle ?_
      intro heq
      apply hforbid
      · apply hA.mulVec_eq_zero_of_pos hz hq
        rw [hx]
        exact mul_pos (hc j) hu
      · rw [mulVec_y, hx, hy, hv, mul_one, zero_add]
        linarith [heq, show t j * (c j * z u) = t j * c j * z u by ring]
    exact Or.inr ⟨hstrict, hy, hx⟩
  | right hx hy hbound =>
    have hstrict : c j * z u < t j * d j := by
      refine lt_of_le_of_ne hbound ?_
      intro heq
      apply hforbid
      · rw [mulVec_x, hx, hy, zero_add, ← heq, sub_self]
      · apply hA.mulVec_eq_zero_of_pos hz hq
        rw [hy]
        exact hd j
    exact Or.inl ⟨hstrict, hx, hy⟩

theorem exists_contacts
    (hA : COP (branchMatrix r c d t)) (hnot : ¬ SPN (branchMatrix r c d t))
    (hPD : SelectionPositiveDefinite (branchMatrix r c d t))
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i) (ht : ∀ i, 0 < t i)
    (hirr : ∀ i, ∀ ε : ℝ, 0 < ε →
      ¬ COP (branchMatrix r c d t - ε • offDiagPair (x i) (y i))) :
    ∀ i : Fin 3, Nonempty (BranchContact r c d t i) := by
  classical
  have hcontact (i : Fin 3) :=
    hA.exists_contact_of_forall_not_cop_sub_offDiagPair
      (show x i ≠ y i by simp) (hirr i)
  have ht1 (i : Fin 3) : t i < 1 := by
    obtain ⟨z, hz, _, hq, hs, hx, hy⟩ := hcontact i
    exact contact_t_lt_one hA (hc i) (hd i) (ht i) hz hq hs hx hy
  intro i
  obtain ⟨z, hz, _, hq, hs, hx, hy⟩ := hcontact i
  obtain ⟨w, hw, hwq, hu, hv, hgx, hgy⟩ :=
    normalize_contact (hc i) (hd i) (ht i) hz hq hs hx hy
  exact normalized_contact_structure hA hnot hPD hc hd ht ht1 hw hwq hu hv hgx hgy

def branchRelabel (σ : Equiv.Perm (Fin 3)) : BranchVertex ≃ BranchVertex where
  toFun
    | u => u
    | v => v
    | x i => x (σ i)
    | y i => y (σ i)
  invFun
    | u => u
    | v => v
    | x i => x (σ.symm i)
    | y i => y (σ.symm i)
  left_inv := by intro a; cases a <;> simp
  right_inv := by intro a; cases a <;> simp

theorem branchMatrix_relabel (σ : Equiv.Perm (Fin 3)) :
    branchMatrix r (c ∘ σ) (d ∘ σ) (t ∘ σ) =
      (branchMatrix r c d t).submatrix (branchRelabel σ) (branchRelabel σ) := by
  ext a b
  cases a <;> cases b <;>
    simp [branchMatrix, branchRelabel, Matrix.submatrix_apply, Function.comp_def,
      σ.apply_eq_iff_eq]

theorem selection_three_PD_relabel (σ : Equiv.Perm (Fin 3))
    (hPD : SelectionPositiveDefinite (branchMatrix r c d t)) :
    ((branchMatrix r (c ∘ σ) (d ∘ σ) (t ∘ σ)).submatrix
      (selection 3) (selection 3)).PosDef := by
  classical
  let e := branchRelabel σ
  have hP : ((branchMatrix r c d t).submatrix (selection 3) (selection 3)).PosDef := by
    rw [← selectionWith_last]
    exact hPD x (fun _ => Or.inl rfl)
  have hrange (a : Fin 5) : ∃ b : Fin 5, selection 3 b = e (selection 3 a) := by
    fin_cases a
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · refine ⟨(σ 0).succ.succ, ?_⟩
      rw [← selectionWith_last, selectionWith_branch]
      rfl
    · refine ⟨(σ 1).succ.succ, ?_⟩
      rw [← selectionWith_last, selectionWith_branch]
      rfl
    · refine ⟨(σ 2).succ.succ, ?_⟩
      rw [← selectionWith_last, selectionWith_branch]
      rfl
  choose f hf using hrange
  have hsel : Function.Injective (selection 3) := by
    rw [← selectionWith_last]
    exact selectionWith_injective (fun _ => Or.inl rfl)
  have hfi : Function.Injective f := by
    intro a b hab
    apply hsel
    apply e.injective
    rw [← hf a, ← hf b, hab]
  have hsub := hP.submatrix hfi
  have heq : ((branchMatrix r (c ∘ σ) (d ∘ σ) (t ∘ σ)).submatrix
      (selection 3) (selection 3)) =
      ((branchMatrix r c d t).submatrix (selection 3) (selection 3)).submatrix f f := by
    rw [branchMatrix_relabel σ]
    ext a b
    simp only [Matrix.submatrix_apply, hf, e]
  rw [heq]
  exact hsub

theorem contactVertices_injective (i : Fin 3) :
    Function.Injective (contactVertices i) := by
  intro a b h
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [contactVertices, selection] at h ⊢

theorem contactVertices_range (i : Fin 3) (a : BranchVertex) :
    a ∈ Set.range (contactVertices i) ↔
      a = u ∨ a = v ∨
        (∃ j : Fin 3, a = x j ∧ j ≤ i) ∨
        (∃ j : Fin 3, a = y j ∧ i ≤ j) := by
  change (∃ j : Option (Fin 5), contactVertices i j = a) ↔ _
  fin_cases i <;> cases a with
  | u => decide
  | v => decide
  | x j => fin_cases j <;> decide
  | y j => fin_cases j <;> decide

theorem sorted_contact_pattern
    (hc : ∀ i, 0 < c i) (ht : ∀ i, 0 < t i)
    (contacts : ∀ i, BranchContact r c d t i)
    (σ : Equiv.Perm (Fin 3))
    (horder : StrictMono (fun i => (contacts (σ i)).z u)) :
    ∀ i j : Fin 3,
      (j < i → (contacts (σ i)).z (x (σ j)) = c (σ j) * (contacts (σ i)).z u ∧
        (contacts (σ i)).z (y (σ j)) = 0) ∧
      (i < j → (contacts (σ i)).z (x (σ j)) = 0 ∧
        (contacts (σ i)).z (y (σ j)) = d (σ j)) := by
  intro i j
  constructor
  · intro hj
    rcases (contacts (σ i)).separated (σ j) (fun h => (ne_of_gt hj) (σ.injective h)) with
      hlo | hhi
    · have hlt := mul_lt_mul_of_pos_left (horder hj) (hc (σ j))
      have hact := (contacts (σ j)).active.1
      linarith [hlo.1]
    · exact ⟨hhi.2.2, hhi.2.1⟩
  · intro hj
    rcases (contacts (σ i)).separated (σ j) (fun h => (ne_of_lt hj) (σ.injective h)) with
      hlo | hhi
    · exact ⟨hlo.2.1, hlo.2.2⟩
    · have hlt := mul_lt_mul_of_pos_left (horder hj) (mul_pos (ht (σ j)) (hc (σ j)))
      have hact := (contacts (σ j)).active.2
      linarith [hhi.1]

theorem selection_blocks_independent_of_t
    (t' : Fin 3 → ℝ) (pick : Fin 3 → BranchVertex)
    (hp : ∀ i, pick i = x i ∨ pick i = y i) :
    (branchMatrix r c d t').submatrix (selectionWith pick) (selectionWith pick) =
    (branchMatrix r c d t).submatrix (selectionWith pick) (selectionWith pick) := by
  ext a b
  have hxy (i : Fin 3) :
      ¬ (selectionWith pick a = x i ∧ selectionWith pick b = y i) := by
    rintro ⟨ha, hb⟩
    have hi : a = b := by
      calc
        a = selectionIndex (selectionWith pick a) :=
          (selectionIndex_leftInverse hp a).symm
        _ = selectionIndex (selectionWith pick b) := by rw [ha, hb]; rfl
        _ = b := selectionIndex_leftInverse hp b
    rw [hi, hb] at ha
    simp at ha
  have hyx (i : Fin 3) :
      ¬ (selectionWith pick a = y i ∧ selectionWith pick b = x i) := by
    rintro ⟨ha, hb⟩
    have hi : a = b := by
      calc
        a = selectionIndex (selectionWith pick a) :=
          (selectionIndex_leftInverse hp a).symm
        _ = selectionIndex (selectionWith pick b) := by rw [ha, hb]; rfl
        _ = b := selectionIndex_leftInverse hp b
    rw [hi, hb] at ha
    simp at ha
  simp only [Matrix.submatrix_apply]
  generalize ha : selectionWith pick a = A at hxy hyx ⊢
  generalize hb : selectionWith pick b = B at hxy hyx ⊢
  cases A <;> cases B <;> try rfl
  all_goals
    rename_i i j
    by_cases hij : i = j
    · subst j
      first
      | exact False.elim (hxy i ⟨rfl, rfl⟩)
      | exact False.elim (hyx i ⟨rfl, rfl⟩)
    · simp [branchMatrix, hij, Ne.symm hij]

end D5.S3.QuadraticForms.H3ContactBridge
