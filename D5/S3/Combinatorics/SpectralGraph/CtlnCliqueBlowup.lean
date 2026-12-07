/- GID: D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quotients, positive solutions, and stability for weighted CTLN clique blow-ups. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Sigma.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Weighted clique blow-up

The stability and positivity transfer in
[Liu, Lemma 2.2](https://arxiv.org/abs/2612.00072v2) uses class averages for complex
eigenvectors and the class-constant lift for real solutions.
-/

open scoped BigOperators Matrix

namespace CtlnCascadeCliqueBlowup

variable {ι R : Type*}

abbrev Vertex (p : ι → ℕ) := Sigma (fun i => Fin (p i))

theorem card_vertex [Fintype ι] (p : ι → ℕ) :
    Fintype.card (Vertex p) = ∑ i, p i := by
  simp only [Vertex, Fintype.card_sigma, Fintype.card_fin]

/-- Rows are targets and columns are sources, as in the CTLN matrix. -/
def blowupNonedge (p : ι → ℕ) (N : Matrix ι ι R) : Matrix (Vertex p) (Vertex p) R :=
  Matrix.of fun a b => N a.1 b.1

/-- The directed graph encoded by a zero-diagonal, binary non-edge matrix. -/
def blowupAdj [Zero R] (p : ι → ℕ) (N : Matrix ι ι R) (source target : Vertex p) : Prop :=
  source ≠ target ∧ blowupNonedge p N target source = 0

theorem blowupAdj_of_same_class [Zero R] (p : ι → ℕ) (N : Matrix ι ι R)
    (hdiag : ∀ i, N i i = 0) {source target : Vertex p}
    (hne : source ≠ target) (hclass : source.1 = target.1) :
    blowupAdj p N source target := by
  refine ⟨hne, ?_⟩
  change N target.1 source.1 = 0
  rw [hclass, hdiag]

/-- A missing arc between two distinct classes survives any positive choice of class sizes. -/
theorem exists_missing_arc [Zero R] (p : ι → ℕ) (N : Matrix ι ι R)
    (hp : ∀ i, 0 < p i) {target source : ι} (hne : source ≠ target)
    (hN : N target source ≠ 0) :
    ∃ a b : Vertex p, a ≠ b ∧ ¬ blowupAdj p N a b := by
  refine ⟨⟨source, ⟨0, hp source⟩⟩, ⟨target, ⟨0, hp target⟩⟩, ?_, ?_⟩
  · intro h
    exact hne (congrArg Sigma.fst h)
  · intro h
    exact hN h.2

section Matrices

variable [CommRing R]

private def coupling (N : Matrix ι ι R) (ε δ : R) : Matrix ι ι R :=
  (1 - ε) • (Matrix.of (fun _ _ => 1) : Matrix ι ι R) + (δ + ε) • N

/-- The CTLN matrix from the nonedge entries and the two CTLN parameters. -/
def ctlnMatrixWithParameters [DecidableEq ι] (N : Matrix ι ι R) (ε δ : R) : Matrix ι ι R :=
  ε • (1 : Matrix ι ι R) + Matrix.of (fun _ _ => 1 - ε) + (δ + ε) • N

/-- Restricting the CTLN matrix along an injection restricts its nonedge matrix. -/
theorem ctlnMatrixWithParameters_submatrix {κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (N : Matrix ι ι R) (ε δ : R) (e : κ → ι) (he : Function.Injective e) :
    (ctlnMatrixWithParameters N ε δ).submatrix e e =
      ctlnMatrixWithParameters (N.submatrix e e) ε δ := by
  ext i j
  simp [ctlnMatrixWithParameters, Matrix.submatrix_apply, Matrix.one_apply, he.eq_iff]

/-- The full CTLN matrix `ε I + (1 - ε) J + (δ + ε) N` on the blow-up vertices. -/
def blowupMatrix [DecidableEq ι] (p : ι → ℕ) (N : Matrix ι ι R) (ε δ : R) :
    Matrix (Vertex p) (Vertex p) R :=
  ctlnMatrixWithParameters (blowupNonedge p N) ε δ

/-- The quotient is `ε I + (1 - ε) 𝟙 pᵀ + (δ + ε) N Dₚ`. -/
def quotientMatrix [Fintype ι] [DecidableEq ι] (p : ι → ℕ)
    (N : Matrix ι ι R) (ε δ : R) : Matrix ι ι R :=
  ε • (1 : Matrix ι ι R) + coupling N ε δ * Matrix.diagonal (fun j => (p j : R))

end Matrices

variable [Fintype ι] [DecidableEq ι] (p : ι → ℕ)

omit [Fintype ι] in
theorem blowupMatrix_ofReal (N : Matrix ι ι ℝ) (ε δ : ℝ) :
    (blowupMatrix p N ε δ).map Complex.ofReal =
      blowupMatrix p (N.map Complex.ofReal) (ε : ℂ) (δ : ℂ) := by
  apply Matrix.ext
  intro a b
  by_cases h : a = b <;>
    simp [blowupMatrix, ctlnMatrixWithParameters, blowupNonedge, h, smul_eq_mul]

theorem quotientMatrix_ofReal (N : Matrix ι ι ℝ) (ε δ : ℝ) :
    (quotientMatrix p N ε δ).map Complex.ofReal =
      quotientMatrix p (N.map Complex.ofReal) (ε : ℂ) (δ : ℂ) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;>
    simp [quotientMatrix, coupling, Matrix.mul_diagonal, h, smul_eq_mul]

/-- Give each vertex the coordinate of its class. -/
def lift (y : ι → R) : Vertex p → R := fun a => y a.1

section MulVec

variable [CommRing R] (N : Matrix ι ι R) (ε δ : R)

private def classSum (x : Vertex p → R) (i : ι) : R := ∑ a : Fin (p i), x ⟨i, a⟩

private theorem blowupMatrix_mulVec_apply (x : Vertex p → R) (a : Vertex p) :
    (blowupMatrix p N ε δ *ᵥ x) a = ε * x a + (coupling N ε δ *ᵥ classSum p x) a.1 := by
  have hform : blowupMatrix p N ε δ =
      ε • 1 + coupling (blowupNonedge p N) ε δ := by
    apply Matrix.ext
    intro i j
    simp only [blowupMatrix, ctlnMatrixWithParameters, coupling, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mul_one, add_assoc]
  rw [hform, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  change ε * x a + (∑ b : Vertex p, coupling N ε δ a.1 b.1 * x b) =
    ε * x a + ∑ j, coupling N ε δ a.1 j * classSum p x j
  simp only [Fintype.sum_sigma, classSum, Finset.mul_sum]

/-- The class-constant subspace carries the quotient action. -/
theorem blowupMatrix_mulVec_lift (y : ι → R) :
    blowupMatrix p N ε δ *ᵥ lift p y = lift p (quotientMatrix p N ε δ *ᵥ y) := by
  have hsum : classSum p (lift p y) = Matrix.diagonal (fun j => (p j : R)) *ᵥ y := by
    funext i
    rw [Matrix.mulVec_diagonal]
    simp only [classSum, lift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  funext a
  rw [blowupMatrix_mulVec_apply, hsum, Matrix.mulVec_mulVec, quotientMatrix,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

end MulVec

/-- Every full solution is the class-constant lift of a quotient solution when `ε ≠ 0`. -/
theorem blowupMatrix_mulVec_one_iff (N : Matrix ι ι ℝ) (ε δ : ℝ)
    (hp : ∀ i, 0 < p i) (hε : ε ≠ 0) (x : Vertex p → ℝ) :
    blowupMatrix p N ε δ *ᵥ x = 1 ↔
      ∃ y : ι → ℝ, quotientMatrix p N ε δ *ᵥ y = 1 ∧ x = lift p y := by
  constructor
  · intro hx
    let rep (i : ι) : Vertex p := ⟨i, ⟨0, hp i⟩⟩
    let y (i : ι) : ℝ := x (rep i)
    have hlift : x = lift p y := by
      funext a
      rcases a with ⟨i, k⟩
      have ha := congrFun hx (⟨i, k⟩ : Vertex p)
      have hi := congrFun hx (⟨i, ⟨0, hp i⟩⟩ : Vertex p)
      rw [blowupMatrix_mulVec_apply] at ha hi
      change x ⟨i, k⟩ = x (rep i)
      exact mul_left_cancel₀ hε (add_right_cancel (ha.trans hi.symm))
    rw [hlift, blowupMatrix_mulVec_lift] at hx
    exact ⟨y, funext (fun i => congrFun hx (rep i)), hlift⟩
  · rintro ⟨y, hy, rfl⟩
    rw [blowupMatrix_mulVec_lift, hy]
    funext a
    rfl

theorem exists_positive_solution_iff (N : Matrix ι ι ℝ) (ε δ : ℝ)
    (hp : ∀ i, 0 < p i) (hε : 0 < ε) :
    (∃ x : Vertex p → ℝ, (∀ a, 0 < x a) ∧ blowupMatrix p N ε δ *ᵥ x = 1) ↔
      (∃ y : ι → ℝ, (∀ i, 0 < y i) ∧ quotientMatrix p N ε δ *ᵥ y = 1) := by
  constructor
  · rintro ⟨x, hpos, hx⟩
    obtain ⟨y, hy, rfl⟩ := (blowupMatrix_mulVec_one_iff p N ε δ hp hε.ne' x).mp hx
    exact ⟨y, fun i => hpos ⟨i, ⟨0, hp i⟩⟩, hy⟩
  · rintro ⟨y, hpos, hy⟩
    exact ⟨lift p y, fun a => hpos a.1,
      (blowupMatrix_mulVec_one_iff p N ε δ hp hε.ne' (lift p y)).mpr ⟨y, hy, rfl⟩⟩

private noncomputable def classAverage (x : Vertex p → ℂ) (i : ι) : ℂ :=
  classSum p x i / (p i : ℂ)

private theorem diagonal_mulVec_classAverage (hp : ∀ i, (p i : ℂ) ≠ 0) (x : Vertex p → ℂ) :
    Matrix.diagonal (fun j => (p j : ℂ)) *ᵥ classAverage p x = classSum p x := by
  funext i
  rw [Matrix.mulVec_diagonal, classAverage, ← mul_div_assoc, mul_div_cancel_left₀ _ (hp i)]

omit [Fintype ι] [DecidableEq ι] in
private theorem classAverage_smul (z : ℂ) (x : Vertex p → ℂ) :
    classAverage p (z • x) = z • classAverage p x := by
  funext i
  change (∑ a : Fin (p i), z * x ⟨i, a⟩) / (p i : ℂ) =
    z * ((∑ a : Fin (p i), x ⟨i, a⟩) / (p i : ℂ))
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Averaging the full matrix action over each class gives the quotient action on averages. -/
private theorem classAverage_mulVec (N : Matrix ι ι ℂ) (ε δ : ℂ)
    (hp : ∀ i, (p i : ℂ) ≠ 0) (x : Vertex p → ℂ) :
    classAverage p (blowupMatrix p N ε δ *ᵥ x) =
      quotientMatrix p N ε δ *ᵥ classAverage p x := by
  funext i
  rw [quotientMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, diagonal_mulVec_classAverage p hp]
  change (∑ a : Fin (p i), (blowupMatrix p N ε δ *ᵥ x) ⟨i, a⟩) / (p i : ℂ) =
    ε * (classSum p x i / (p i : ℂ)) + (coupling N ε δ *ᵥ classSum p x) i
  simp_rw [blowupMatrix_mulVec_apply]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_assoc, mul_div_cancel_left₀ _ (hp i)]
  simp only [classSum]

private theorem shifted_mulVec_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (z : ℂ) (x : α → ℂ) :
    (z • (1 : Matrix α α ℂ) - A) *ᵥ x = 0 ↔ A *ᵥ x = z • x := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  exact eq_comm

/-- Positive stability of the blow-up is equivalent to positive stability of its quotient. -/
theorem positiveStable_blowupMatrix_iff (N : Matrix ι ι ℂ) (ε δ : ℝ)
    (hp : ∀ i, 0 < p i) (hε : 0 < ε) :
    (∀ z : ℂ, z.re ≤ 0 → (z • 1 - blowupMatrix p N (ε : ℂ) (δ : ℂ)).det ≠ 0) ↔
      (∀ z : ℂ, z.re ≤ 0 → (z • 1 - quotientMatrix p N (ε : ℂ) (δ : ℂ)).det ≠ 0) := by
  let A := blowupMatrix p N (ε : ℂ) (δ : ℂ)
  let Q := quotientMatrix p N (ε : ℂ) (δ : ℂ)
  change (∀ z : ℂ, z.re ≤ 0 → (z • 1 - A).det ≠ 0) ↔
    (∀ z : ℂ, z.re ≤ 0 → (z • 1 - Q).det ≠ 0)
  constructor
  · intro hA z hz hdet
    obtain ⟨y, hy, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hyEig := (shifted_mulVec_eq_zero_iff Q z y).mp hker
    apply hA z hz
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨lift p y, ?_, (shifted_mulVec_eq_zero_iff A z (lift p y)).mpr ?_⟩
    · intro hzero
      apply hy
      funext i
      exact congrFun hzero (⟨i, ⟨0, hp i⟩⟩ : Vertex p)
    · calc
        A *ᵥ lift p y = lift p (Q *ᵥ y) :=
          blowupMatrix_mulVec_lift p N (ε : ℂ) (δ : ℂ) y
        _ = lift p (z • y) := congrArg (lift p) hyEig
        _ = z • lift p y := rfl
  · intro hQ z hz hdet
    obtain ⟨x, hx, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hxEig := (shifted_mulVec_eq_zero_iff A z x).mp hker
    have hpC (i : ι) : (p i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hp i))
    have havgEig : Q *ᵥ classAverage p x = z • classAverage p x := calc
      _ = classAverage p (A *ᵥ x) := (classAverage_mulVec p N (ε : ℂ) (δ : ℂ) hpC x).symm
      _ = classAverage p (z • x) := congrArg (classAverage p) hxEig
      _ = _ := classAverage_smul p z x
    have havg : classAverage p x = 0 := Matrix.eq_zero_of_mulVec_eq_zero (hQ z hz)
      ((shifted_mulVec_eq_zero_iff Q z (classAverage p x)).mpr havgEig)
    have hsum : classSum p x = 0 := by
      rw [← diagonal_mulVec_classAverage p hpC x, havg, Matrix.mulVec_zero]
    have hshift : z - (ε : ℂ) ≠ 0 := by
      intro h
      have heq : z.re = ε := by
        simpa only [Complex.ofReal_re] using congrArg Complex.re (sub_eq_zero.mp h)
      exact (not_lt_of_ge hz) (heq.symm ▸ hε)
    apply hx
    funext a
    have hrow := congrFun hxEig a
    change (blowupMatrix p N (ε : ℂ) (δ : ℂ) *ᵥ x) a = z * x a at hrow
    rw [blowupMatrix_mulVec_apply, hsum, Matrix.mulVec_zero, Pi.zero_apply, add_zero] at hrow
    have hvanish : (z - (ε : ℂ)) * x a = 0 := by rw [sub_mul, hrow, sub_self]
    exact (mul_eq_zero.mp hvanish).resolve_left hshift

end CtlnCascadeCliqueBlowup
