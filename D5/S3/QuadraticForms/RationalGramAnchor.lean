/- GID: D5/S3/QuadraticForms/RationalGramAnchor
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/RationalGramAnchor
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Rational PSD completion is equivalent to normalized anchor augmentation with exact rank increment. -/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Matrix
open scoped Matrix
set_option autoImplicit false
namespace D5.S3.QuadraticForms.RationalGramAnchor

variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def separated (B : Matrix ι ι K) : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) K :=
  fromBlocks 1 0 0 B

omit [DecidableEq ι] in
theorem separated_rank (B : Matrix ι ι K) : (separated B).rank = 1 + B.rank := by
  classical
  let D := separated B
  have hd (x : Fin 1 ⊕ ι → K) :
      D *ᵥ x = Sum.elim (x ∘ Sum.inl) (B *ᵥ (x ∘ Sum.inr)) := by
    simp [D, separated, fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec]
  let e : D.mulVecLin.range ≃ₗ[K] (Fin 1 → K) × B.mulVecLin.range :=
    { toFun := fun x => (x.val ∘ Sum.inl, ⟨x.val ∘ Sum.inr, by
        obtain ⟨y, hy⟩ := x.property
        refine ⟨y ∘ Sum.inr, ?_⟩
        change D *ᵥ y = x.val at hy
        rw [← hy, hd]
        rfl⟩)
      invFun := fun x => ⟨Sum.elim x.1 x.2.val, by
        obtain ⟨y, hy⟩ := x.2.property
        refine ⟨Sum.elim x.1 y, ?_⟩
        change D *ᵥ _ = _
        rw [hd]
        ext i
        cases i with
        | inl i => rfl
        | inr i => exact congrFun hy i⟩
      left_inv := by intro x; apply Subtype.ext; ext i; cases i <;> rfl
      right_inv := by intro x; ext i <;> rfl
      map_add' := by intro x y; ext i <;> rfl
      map_smul' := by intro r x; ext i <;> rfl }
  change Module.finrank K D.mulVecLin.range = 1 + Module.finrank K B.mulVecLin.range
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi]
  simp


/-- Attach a normalized anchor with cross overlaps given by the row a. -/
def attach (B : Matrix ι ι K) (a : Matrix (Fin 1) ι K) :
    Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) K :=
  fromBlocks 1 a a.transpose (B + a.transpose * a)

theorem attach_rank (B : Matrix ι ι K) (a : Matrix (Fin 1) ι K) :
    (attach B a).rank = 1 + B.rank := by
  let L : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) K := fromBlocks 1 0 a.transpose 1
  let U : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) K := fromBlocks 1 a 0 1
  have h : attach B a = L * separated B * U := by
    simp [attach, L, U, separated, Matrix.fromBlocks_multiply, add_comm]
  have hL : L.det ≠ 0 := by simp [L, Matrix.det_fromBlocks_zero₁₂]
  have hU : U.det ≠ 0 := by simp [U, Matrix.det_fromBlocks_zero₂₁]
  rw [h, Matrix.rank_mul_eq_left_of_det_ne_zero U _ hU,
    Matrix.rank_mul_eq_right_of_det_ne_zero L _ hL, separated_rank]

omit [DecidableEq ι] in
theorem attach_psd_iff (B : Matrix ι ι ℝ) (a : Matrix (Fin 1) ι ℝ) :
    (attach B a).PosSemidef ↔ B.PosSemidef := by
  let : Invertible (1 : Matrix (Fin 1) (Fin 1) ℝ) := invertibleOne
  simpa [attach, Matrix.conjTranspose_eq_transpose_of_trivial,
    add_sub_cancel_right] using
    (Matrix.PosDef.fromBlocks₁₁ a (B + a.transpose * a) (Matrix.PosDef.one :
       (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef))


def anchorRow (d : ι → K) : Matrix (Fin 1) ι K :=
  fun _ i => (d i - 1) / (d i + 1)

def scale (d : ι → K) : Matrix ι ι K :=
  diagonal (fun i => 2 / (d i + 1))

def unscale (d : ι → K) : Matrix ι ι K :=
  diagonal (fun i => (d i + 1) / 2)

/-- A normalized Gram matrix with the original form scaled into its Schur complement. -/
def unitAttach (B : Matrix ι ι K) (d : ι → K) :
    Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) K :=
  attach (scale d * B * scale d) (anchorRow d)

theorem unitAttach_rank [CharZero K] (B : Matrix ι ι K) (d : ι → K)
    (hd : ∀ i, d i + 1 ≠ 0) : (unitAttach B d).rank = 1 + B.rank := by
  have hdet : (scale d).det ≠ 0 := by
    rw [scale, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => div_ne_zero (by norm_num) (hd i))
  rw [unitAttach, attach_rank, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hdet,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hdet]

theorem unitAttach_anchor (B : Matrix ι ι K) (d : ι → K) (i : ι) :
    unitAttach B d (Sum.inl 0) (Sum.inr i) = (d i - 1) / (d i + 1) := by
  rfl

theorem unitAttach_entry (B : Matrix ι ι K) (d : ι → K) (i j : ι) :
    unitAttach B d (Sum.inr i) (Sum.inr j) =
      (2 / (d i + 1)) * B i j * (2 / (d j + 1)) +
        ((d i - 1) / (d i + 1)) * ((d j - 1) / (d j + 1)) := by
  simp [unitAttach, attach, scale, anchorRow, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply]

theorem unitAttach_diag [CharZero K] (B : Matrix ι ι K) (d : ι → K)
    (hb : ∀ i, B i i = d i) (hd : ∀ i, d i + 1 ≠ 0)
    (i : Fin 1 ⊕ ι) : unitAttach B d i i = 1 := by
  cases i with
  | inl i => have hi : i = 0 := Subsingleton.elim _ _; subst i; simp [unitAttach, attach]
  | inr i =>
      rw [unitAttach_entry, hb i]
      field_simp [hd i]
      ring


theorem scale_unscale [CharZero K] (d : ι → K) (hd : ∀ i, d i + 1 ≠ 0) :
    scale d * unscale d = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [scale, unscale, Matrix.mul_apply, Matrix.diagonal_apply]
    field_simp [hd i]
    all_goals exact hd i
  · simp [scale, unscale, Matrix.mul_apply, Matrix.diagonal_apply, h]

theorem unscale_scale [CharZero K] (d : ι → K) (hd : ∀ i, d i + 1 ≠ 0) :
    unscale d * scale d = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [scale, unscale, Matrix.mul_apply, Matrix.diagonal_apply]
    field_simp [hd i]
  · simp [scale, unscale, Matrix.mul_apply, Matrix.diagonal_apply, h]

theorem unscale_cancel [CharZero K] (B : Matrix ι ι K) (d : ι → K)
    (hd : ∀ i, d i + 1 ≠ 0) :
    unscale d * (scale d * B * scale d) * unscale d = B := by
  calc
    _ = (unscale d * scale d) * B * (scale d * unscale d) := by simp only [Matrix.mul_assoc]
    _ = B := by simp [unscale_scale d hd, scale_unscale d hd]

theorem unitAttach_psd_iff (B : Matrix ι ι ℝ) (d : ι → ℝ)
    (hd : ∀ i, d i + 1 ≠ 0) :
    (unitAttach B d).PosSemidef ↔ B.PosSemidef := by
  rw [unitAttach, attach_psd_iff]
  have hs : (scale d).conjTranspose = scale d := by simp [scale]
  have hu : (unscale d).conjTranspose = unscale d := by simp [unscale]
  constructor
  · intro h
    have h' := h.conjTranspose_mul_mul_same (unscale d)
    rw [hu, unscale_cancel B d hd] at h'
    exact h'
  · intro h
    simpa only [hs] using h.conjTranspose_mul_mul_same (scale d)

/-- Restrict and recover the pre-normalization Gram form from the full anchor table. -/
def recover (A : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) K) (d : ι → K) :
    Matrix ι ι K :=
  unscale d * (A.submatrix Sum.inr Sum.inr - (anchorRow d).transpose * anchorRow d) * unscale d

theorem recover_unitAttach [CharZero K] (B : Matrix ι ι K) (d : ι → K)
    (hd : ∀ i, d i + 1 ≠ 0) : recover (unitAttach B d) d = B := by
  have hblock :
      (unitAttach B d).submatrix Sum.inr Sum.inr =
      scale d * B * scale d + (anchorRow d).transpose * anchorRow d := by
    ext i j
    rfl
  rw [recover, hblock, add_sub_cancel_right, unscale_cancel B d hd]


def Anchored (A : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) K) (d : ι → K) : Prop :=
  A (Sum.inl 0) (Sum.inl 0) = 1 ∧
  (∀ i, A (Sum.inl 0) (Sum.inr i) = (d i - 1) / (d i + 1)) ∧
  (∀ i, A (Sum.inr i) (Sum.inl 0) = (d i - 1) / (d i + 1))

theorem unitAttach_anchored (B : Matrix ι ι K) (d : ι → K) :
    Anchored (unitAttach B d) d := by
  refine ⟨by simp [unitAttach, attach], ?_, ?_⟩
  · intro i
    rfl
  · intro i
    rfl

theorem scale_cancel [CharZero K] (B : Matrix ι ι K) (d : ι → K)
    (hd : ∀ i, d i + 1 ≠ 0) :
    scale d * (unscale d * B * unscale d) * scale d = B := by
  calc
    _ = (scale d * unscale d) * B * (unscale d * scale d) := by simp only [Matrix.mul_assoc]
    _ = B := by simp [unscale_scale d hd, scale_unscale d hd]

theorem unitAttach_recover [CharZero K] (A : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) K)
    (d : ι → K) (hd : ∀ i, d i + 1 ≠ 0) (ha : Anchored A d) :
    unitAttach (recover A d) d = A := by
  unfold unitAttach recover
  rw [scale_cancel _ d hd]
  ext i j
  cases i with
  | inl i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    cases j with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simpa [attach] using ha.1.symm
    | inr j => exact (ha.2.1 j).symm
  | inr i =>
    cases j with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact (ha.2.2 i).symm
    | inr j => simp [attach]

theorem recover_rank [CharZero K] (A : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) K)
    (d : ι → K) (hd : ∀ i, d i + 1 ≠ 0) (ha : Anchored A d) :
    A.rank = 1 + (recover A d).rank := by
  rw [← unitAttach_recover A d hd ha, unitAttach_rank _ d hd]
  rw [recover_unitAttach _ d hd]

theorem recover_psd_iff (A : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ)
    (d : ι → ℝ) (hd : ∀ i, d i + 1 ≠ 0) (ha : Anchored A d) :
    A.PosSemidef ↔ (recover A d).PosSemidef := by
  conv_lhs => rw [← unitAttach_recover A d hd ha]
  exact unitAttach_psd_iff _ d hd


theorem unitAttach_entry_eq_iff [CharZero K] (B C : Matrix ι ι K) (d : ι → K)
    (hd : ∀ i, d i + 1 ≠ 0) (i j : ι) :
    unitAttach B d (Sum.inr i) (Sum.inr j) =
      unitAttach C d (Sum.inr i) (Sum.inr j) ↔ B i j = C i j := by
  rw [unitAttach_entry, unitAttach_entry]
  have hi : (2 / (d i + 1)) ≠ 0 := div_ne_zero (by norm_num) (hd i)
  have hj : (2 / (d j + 1)) ≠ 0 := div_ne_zero (by norm_num) (hd j)
  constructor
  · intro h
    exact mul_left_cancel₀ hi (mul_right_cancel₀ hj (add_right_cancel h))
  · intro h
    rw [h]

theorem unitAttach_mask_iff [CharZero K] (B C : Matrix ι ι K) (d : ι → K)
    (hd : ∀ i, d i + 1 ≠ 0) (mask : ι → ι → Prop) :
    (∀ i j, mask i j → unitAttach B d (Sum.inr i) (Sum.inr j) =
      unitAttach C d (Sum.inr i) (Sum.inr j)) ↔
      (∀ i j, mask i j → B i j = C i j) := by
  constructor
  · intro h i j hij
    exact (unitAttach_entry_eq_iff B C d hd i j).mp (h i j hij)
  · intro h i j hij
    exact (unitAttach_entry_eq_iff B C d hd i j).mpr (h i j hij)

def realCast {m n : Type*} (A : Matrix m n ℚ) : Matrix m n ℝ :=
  fun i j => (A i j : ℝ)

theorem realCast_unitAttach (B : Matrix ι ι ℚ) (d : ι → ℚ) :
    realCast (unitAttach B d) = unitAttach (realCast B) (fun i => (d i : ℝ)) := by
  ext i j
  cases i with
  | inl i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    cases j with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [realCast, unitAttach, attach]
    | inr j => simp [realCast, unitAttach_anchor]
  | inr i =>
    cases j with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change (((d i - 1) / (d i + 1) : ℚ) : ℝ) = ((d i : ℝ) - 1) / ((d i : ℝ) + 1)
      push_cast
      rfl
    | inr j => simp [realCast, unitAttach_entry]

theorem rational_unitAttach_psd_iff (B : Matrix ι ι ℚ) (d : ι → ℚ)
    (hd : ∀ i, d i + 1 ≠ 0) :
    (realCast (unitAttach B d)).PosSemidef ↔ (realCast B).PosSemidef := by
  rw [realCast_unitAttach]
  apply unitAttach_psd_iff
  intro i
  exact_mod_cast hd i


theorem rational_recover_psd_iff (A : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℚ)
    (d : ι → ℚ) (hd : ∀ i, d i + 1 ≠ 0) (ha : Anchored A d) :
    (realCast A).PosSemidef ↔ (realCast (recover A d)).PosSemidef := by
  have h := rational_unitAttach_psd_iff (recover A d) d hd
  rwa [unitAttach_recover A d hd ha] at h

/-- On any mask containing all original diagonal entries, rational PSD completions
are equivalent to the actual unit-diagonal augmented Gram completions, with the exact
one-dimensional shift in rank. Both directions preserve every specified entry. -/
theorem masked_completion_rank_iff (M : Matrix ι ι ℚ)
    (mask : ι → ι → Prop) (hdiag : ∀ i, mask i i)
    (hd : ∀ i, M i i + 1 ≠ 0) (k : ℕ) :
    (∃ B : Matrix ι ι ℚ, (realCast B).PosSemidef ∧ B.rank ≤ k ∧
        ∀ i j, mask i j → B i j = M i j) ↔
    (∃ A : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℚ,
        (realCast A).PosSemidef ∧ A.rank ≤ k + 1 ∧
        Anchored A (fun i => M i i) ∧ (∀ i, A i i = 1) ∧
        ∀ i j, mask i j → A (Sum.inr i) (Sum.inr j) =
          unitAttach M (fun l => M l l) (Sum.inr i) (Sum.inr j)) := by
  let d := fun i => M i i
  constructor
  · rintro ⟨B, hB, hr, hm⟩
    refine ⟨unitAttach B d, (rational_unitAttach_psd_iff B d hd).mpr hB, ?_,
      unitAttach_anchored B d, unitAttach_diag B d (fun i => hm i i (hdiag i)) hd,
      (unitAttach_mask_iff B M d hd mask).mpr hm⟩
    rw [unitAttach_rank B d hd]
    omega
  · rintro ⟨A, hA, hr, ha, _, hm⟩
    refine ⟨recover A d, (rational_recover_psd_iff A d hd ha).mp hA, ?_, ?_⟩
    · rw [recover_rank A d hd ha] at hr
      omega
    · apply (unitAttach_mask_iff (recover A d) M d hd mask).mp
      rw [unitAttach_recover A d hd ha]
      exact hm


/-- The literal two independent diagonal requirements 1 and 2. -/
def twoDiag : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 2]

theorem rational_two_diag_rank (B : Matrix (Fin 2) (Fin 2) ℚ)
    (hB : (realCast B).PosSemidef) (h0 : B 0 0 = 1) (h1 : B 1 1 = 2) :
    B.rank = 2 := by
  have hsR : realCast B 1 0 = realCast B 0 1 := by
    exact (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).apply 0 1
  have hs : B 1 0 = B 0 1 := by
    change (B 1 0 : ℝ) = (B 0 1 : ℝ) at hsR
    exact_mod_cast hsR
  have hdet : B.det ≠ 0 := by
    intro h
    rw [Matrix.det_fin_two, h0, h1, hs] at h
    have hsq : (B 0 1)^2 = 2 := by nlinarith only [h]
    have hsR : ((B 0 1 : ℚ) : ℝ)^2 = 2 := by exact_mod_cast hsq
    have he : Real.sqrt 2 = |((B 0 1 : ℚ) : ℝ)| := by
      rw [← hsR, Real.sqrt_sq_eq_abs]
    have he' : Real.sqrt 2 = ((|B 0 1| : ℚ) : ℝ) := by simpa using he
    exact irrational_sqrt_two.ne_rat _ he'
  simpa using Matrix.rank_of_det_ne_zero hdet

def pathData : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℚ :=
  unitAttach twoDiag (fun i => twoDiag i i)

/-- The actual path mask: both leaves have unit norm and meet the anchor
with overlaps 0 and 1/3; the leaf-leaf entry is unspecified. -/
def PathAgrees (A : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℚ) : Prop :=
  (∀ i, A i i = 1) ∧ Anchored A (fun i => twoDiag i i)

theorem path_literal_edges (A : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℚ)
    (h : PathAgrees A) :
    A (Sum.inl 0) (Sum.inr 0) = 0 ∧ A (Sum.inl 0) (Sum.inr 1) = 1/3 := by
  constructor
  · have h' := h.2.2.1 0
    norm_num [twoDiag] at h' ⊢
    exact h'
  · have h' := h.2.2.1 1
    norm_num [twoDiag] at h' ⊢
    exact h'

theorem path_no_rational_rank_two
    (A : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℚ)
    (hA : (realCast A).PosSemidef) (ha : PathAgrees A) : ¬ A.rank ≤ 2 := by
  intro hr
  have hd : ∀ i : Fin 2, twoDiag i i + 1 ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [twoDiag]
  have hh := (masked_completion_rank_iff twoDiag (fun i j => i = j)
    (fun i => rfl) hd 1).mpr
  have hA' : ∃ C : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℚ,
        (realCast C).PosSemidef ∧ C.rank ≤ 1 + 1 ∧
        Anchored C (fun i => twoDiag i i) ∧ (∀ i, C i i = 1) ∧
        ∀ i j : Fin 2, i = j → C (Sum.inr i) (Sum.inr j) =
          unitAttach twoDiag (fun l => twoDiag l l) (Sum.inr i) (Sum.inr j) := by
    refine ⟨A, hA, hr, ha.2, ha.1, ?_⟩
    intro i j hij
    subst j
    rw [ha.1, unitAttach_diag twoDiag _ (fun i => rfl) hd]
  obtain ⟨B, hB, hbr, hm⟩ := hh hA'
  have h0 : B 0 0 = 1 := by simpa [twoDiag] using hm 0 0 rfl
  have h1 : B 1 1 = 2 := by simpa [twoDiag] using hm 1 1 rfl
  have hrank := rational_two_diag_rank B hB h0 h1
  omega

theorem path_rational_rank_three : (realCast pathData).PosSemidef ∧
    PathAgrees pathData ∧ pathData.rank = 3 := by
  have hd : ∀ i : Fin 2, twoDiag i i + 1 ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [twoDiag]
  have hp : (realCast twoDiag).PosSemidef := by
    have he : realCast twoDiag = diagonal (![1,2] : Fin 2 → ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [realCast, twoDiag, Matrix.diagonal_apply]
    rw [he]
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num
  refine ⟨(rational_unitAttach_psd_iff _ _ hd).mpr hp,
    ⟨unitAttach_diag _ _ (fun i => rfl) hd, unitAttach_anchored _ _⟩, ?_⟩
  rw [pathData, unitAttach_rank _ _ hd, rational_two_diag_rank twoDiag hp]
  · norm_num [twoDiag]
  · norm_num [twoDiag]


/-- A rank-one real parent Gram matrix yields the real rank-two path lift. -/
noncomputable def twoReal : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, Real.sqrt 2; Real.sqrt 2, 2]

theorem twoReal_psd_rank_le : twoReal.PosSemidef ∧ twoReal.rank ≤ 1 := by
  let X : Matrix (Fin 1) (Fin 2) ℝ := fun _ i => ![1, Real.sqrt 2] i
  have he : X.conjTranspose * X = twoReal := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, star_trivial]
    change (![1, Real.sqrt 2] : Fin 2 → ℝ) i * (![1, Real.sqrt 2] : Fin 2 → ℝ) j = twoReal i j
    fin_cases i <;> fin_cases j <;> norm_num [twoReal]
  rw [← he]
  exact ⟨Matrix.posSemidef_conjTranspose_mul_self X,
    (Matrix.rank_mul_le_right X.conjTranspose X).trans (by simpa using X.rank_le_card_height)⟩

theorem path_real_rank_two :
    ∃ A : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ,
      A.PosSemidef ∧ A.rank ≤ 2 ∧ (∀ i, A i i = 1) ∧
      A (Sum.inl 0) (Sum.inr 0) = 0 ∧ A (Sum.inl 0) (Sum.inr 1) = 1/3 := by
  let d : Fin 2 → ℝ := fun i => twoReal i i
  have hd : ∀ i, d i + 1 ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [d, twoReal]
  refine ⟨unitAttach twoReal d, (unitAttach_psd_iff _ _ hd).mpr twoReal_psd_rank_le.1,
    ?_, unitAttach_diag _ _ (fun i => rfl) hd, ?_, ?_⟩
  · rw [unitAttach_rank _ _ hd]
    have h := twoReal_psd_rank_le.2
    omega
  · norm_num [unitAttach_anchor, d, twoReal]
  · norm_num [unitAttach_anchor, d, twoReal]


theorem path_real_rank_exact :
    ∃ A : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ,
      A.PosSemidef ∧ A.rank = 2 ∧ (∀ i, A i i = 1) ∧
      A (Sum.inl 0) (Sum.inr 0) = 0 ∧ A (Sum.inl 0) (Sum.inr 1) = 1/3 := by
  obtain ⟨A, hp, hr, hd, h0, h1⟩ := path_real_rank_two
  let f : Fin 2 → Fin 1 ⊕ Fin 2 := ![Sum.inl 0, Sum.inr 0]
  have hs : A (Sum.inr 0) (Sum.inl 0) = 0 := by
    rw [(Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).apply (Sum.inl 0) (Sum.inr 0)]
    exact h0
  have he : A.submatrix f f = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f, Matrix.submatrix_apply, hd, h0, hs]
  have hsub := Matrix.rank_submatrix_le A f f
  rw [he, Matrix.rank_one] at hsub
  refine ⟨A, hp, ?_, hd, h0, h1⟩
  have hlow : 2 ≤ A.rank := by simpa using hsub
  omega

#print axioms separated_rank
#print axioms attach_rank
#print axioms attach_psd_iff
#print axioms unitAttach_rank
#print axioms unitAttach_anchor
#print axioms unitAttach_entry
#print axioms unitAttach_diag
#print axioms scale_unscale
#print axioms unscale_scale
#print axioms unscale_cancel
#print axioms unitAttach_psd_iff
#print axioms recover_unitAttach
#print axioms unitAttach_anchored
#print axioms scale_cancel
#print axioms unitAttach_recover
#print axioms recover_rank
#print axioms recover_psd_iff
#print axioms unitAttach_entry_eq_iff
#print axioms unitAttach_mask_iff
#print axioms realCast_unitAttach
#print axioms rational_unitAttach_psd_iff
#print axioms rational_recover_psd_iff
#print axioms masked_completion_rank_iff
#print axioms rational_two_diag_rank
#print axioms path_literal_edges
#print axioms path_no_rational_rank_two
#print axioms path_rational_rank_three
#print axioms twoReal_psd_rank_le
#print axioms path_real_rank_two
#print axioms path_real_rank_exact

end D5.S3.QuadraticForms.RationalGramAnchor
