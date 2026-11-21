/- GID: D5/S3/Quantum/Recovery/BKMFlagRefinementQutrit
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/BKMFlagRefinementQutrit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact spectra and condition numbers for refinements of a faithful retained qutrit. -/

import D5.S3.Quantum.Recovery.BKMFlagRefinement

/-! # Exact spectra and condition numbers for refinements of a faithful retained qutrit -/

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace D5.S3.Quantum.Recovery.BKMFlagRefinement

/-- The spectral condition number of a faithful matrix on a nonempty space. -/
def spectralCondition {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  sSup (spectrum ℝ A) / sInf (spectrum ℝ A)

theorem spectralCondition_of_extrema {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {a b : ℝ}
    (ha : IsLeast (spectrum ℝ A) a) (hb : IsGreatest (spectrum ℝ A) b) :
    spectralCondition A = b / a := by
  rw [spectralCondition, hb.csSup_eq, ha.csInf_eq]

theorem mem_spectrum_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (c x : ℝ) :
    x ∈ spectrum ℝ (c • A) ↔ ∃ y ∈ spectrum ℝ A, c * y = x := by
  rw [← cfc_smul_id (R := ℝ) c A, cfc_map_spectrum _ A hA.isSelfAdjoint]
  rfl

/-- The joint spectrum after dependent refinement, with every scaling factor explicit. -/
theorem mem_spectrum_refined {n ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    {J : ι → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (T : ι → Matrix n n ℂ) (hT : ∀ i, (T i).IsHermitian) (w : ∀ i, J i → ℝ)
    (x : ℝ) :
    x ∈ spectrum ℝ (joint (refinedBlocks w T)) ↔
      ∃ (i : ι) (j : J i) (y : ℝ), y ∈ spectrum ℝ (T i) ∧ w i j * y = x := by
  rw [mem_spectrum_joint]
  constructor
  · rintro ⟨⟨i, j⟩, h⟩
    obtain ⟨y, hy, he⟩ := (mem_spectrum_smul (hT i) (w i j) x).mp h
    exact ⟨i, j, y, hy, he⟩
  · rintro ⟨i, j, y, hy, he⟩
    exact ⟨⟨i, j⟩, (mem_spectrum_smul (hT i) (w i j) x).mpr ⟨y, hy, he⟩⟩

namespace SplitQutrit

abbrev Qutrit := Unit ⊕ Fin 2
abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
abbrev M₃ := Matrix Qutrit Qutrit ℂ

def p (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
def r (m : ℕ) : ℝ := (m : ℝ) / ((m : ℝ) + 1)
def Z (a b : ℝ) : ℝ := 1 + a + b

def a (L : ℝ) : ℝ := Real.exp (-L / 3)
def b (L : ℝ) : ℝ := Real.exp (-2 * L / 3)
def c (L : ℝ) : ℝ := Real.exp (-L)

def A (a b : ℝ) : M₂ := Matrix.diagonal ![(a : ℂ), (b : ℂ)]

def v (θ : ℝ) : Fin 2 → ℂ := ![(Real.cos θ : ℂ), (Real.sin θ : ℂ)]

def C (b c θ : ℝ) : M₂ :=
  b • (1 : M₂) + (c - b) • Matrix.vecMulVec (v θ) (star (v θ))

def D (m : ℕ) (a b c θ : ℝ) : M₂ :=
  (r m)⁻¹ • (A a b - p m • C b c θ)

def high (X : M₂) : M₃ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 X

def blocks (m : ℕ) (a b c θ : ℝ) : Bool → M₃
  | false => (p m / Z a b) • high (C b c θ)
  | true => (r m / Z a b) • high (D m a b c θ)

def K (θ : ℝ) : M₃ :=
  let k : Fin 2 → ℂ := ![((θ / 2 : ℝ) : ℂ), 1]
  let B : Matrix (Fin 2) Unit ℂ := Matrix.of (fun i _ => k i)
  Matrix.fromBlocks 0 Bᴴ B 0

abbrev splitBlocks (m : ℕ) (a b c θ : ℝ) :=
  uniformBlocks (blocks m a b c θ) true m

private theorem weights (m : ℕ) : p m + r m = 1 := by
  unfold p r
  rw [← add_div]
  rw [add_comm (1 : ℝ), div_self]
  positivity

private theorem p_pos (m : ℕ) : 0 < p m := by
  unfold p
  positivity

private theorem r_pos {m : ℕ} (hm : 0 < m) : 0 < r m := by
  unfold r
  positivity

private theorem p_le_r {m : ℕ} (hm : 1 ≤ m) : p m ≤ r m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_le_div_of_nonneg_right hm' (by positivity)

private theorem r_div_count {m : ℕ} (hm : 0 < m) : (m : ℝ)⁻¹ * r m = p m := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [r, p, div_eq_mul_inv, hm']

theorem marginal_blocks {m : ℕ} (hm : 0 < m) (a b c θ : ℝ) :
    marginal (blocks m a b c θ) = (Z a b)⁻¹ • high (A a b) := by
  rw [marginal_eq_sum, Fintype.sum_bool]
  have hr : r m ≠ 0 := (r_pos hm).ne'
  have hp := weights m
  ext i j
  cases i <;> cases j <;>
    simp [blocks, high, D, Matrix.smul_apply, Complex.ofReal_div, Complex.ofReal_inv,
      sub_eq_add_neg, add_comm]
  case inl.inl =>
    have hpC : (p m : ℂ) + (r m : ℂ) = 1 := by exact_mod_cast hp
    rw [← add_div, hpC, one_div]
  case inr.inr =>
    field_simp [show (r m : ℂ) ≠ 0 by exact_mod_cast hr]
    ring

private theorem high_hermitian {X : M₂} (h : X.IsHermitian) : (high X).IsHermitian := by
  change (high X)ᴴ = high X
  ext i j
  cases i <;> cases j <;> simp [high, Matrix.conjTranspose_apply, h.apply]

private theorem mem_spectrum_high (X : M₂) (x : ℝ) :
    x ∈ spectrum ℝ (high X) ↔ x = 1 ∨ x ∈ spectrum ℝ X := by
  have h : algebraMap ℝ M₃ x - high X =
      Matrix.fromBlocks (algebraMap ℝ (Matrix Unit Unit ℂ) x - 1) 0 0
        (algebraMap ℝ M₂ x - X) := by
    ext i j
    cases i <;> cases j <;>
      simp [high, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  rw [spectrum.mem_iff, h, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁]
  simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not, mul_eq_zero, Matrix.det_unique, Algebra.algebraMap_eq_smul_one]
  simp [sub_eq_zero]

private theorem C_hermitian (b c θ : ℝ) : (C b c θ).IsHermitian :=
  (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr (star_trivial _))).add
    ((Matrix.posSemidef_vecMulVec_self_star (v θ)).isHermitian.smul
      (isSelfAdjoint_iff.mpr (star_trivial _)))

private theorem mem_spectrum_C (b c θ x : ℝ) :
    x ∈ spectrum ℝ (C b c θ) ↔ x = b ∨ x = c := by
  have hdet : (algebraMap ℝ M₂ x - C b c θ).det = ((x - b : ℝ) : ℂ) * ((x - c : ℝ) : ℂ) := by
    have htrig := congrArg (fun t : ℝ => (t : ℂ)) (Real.cos_sq_add_sin_sq θ)
    simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] at htrig
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, C, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, Complex.ofReal_sub, Pi.star_apply]
    norm_num [v, Matrix.one_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    linear_combination -((x : ℂ) - b) * ((c : ℂ) - b) * htrig
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, hdet]
  simp only [isUnit_iff_ne_zero, not_not, mul_eq_zero, Complex.ofReal_eq_zero, sub_eq_zero]

private theorem spectrum_shift {X : M₂} (hX : X.IsHermitian) (d : ℝ) (x : ℝ) :
    x ∈ spectrum ℝ X →
      x - d ∈ spectrum ℝ (X - d • (1 : M₂)) ∧
      d - x ∈ spectrum ℝ (d • (1 : M₂) - X) := by
  intro hx
  have h₁ : cfc (fun y : ℝ => y - d) X = X - d • (1 : M₂) := by
    rw [cfc_sub, cfc_id' ℝ X hX.isSelfAdjoint, cfc_const d X hX.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have h₂ : cfc (fun y : ℝ => d - y) X = d • (1 : M₂) - X := by
    rw [cfc_sub, cfc_id' ℝ X hX.isSelfAdjoint, cfc_const d X hX.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [← h₁, ← h₂, cfc_map_spectrum _ X hX.isSelfAdjoint,
    cfc_map_spectrum _ X hX.isSelfAdjoint]
  exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩

private theorem spectrum_nonneg_iff {X : M₂} (hX : X.IsHermitian) :
    X.PosSemidef ↔ ∀ x ∈ spectrum ℝ X, 0 ≤ x := by
  rw [hX.posSemidef_iff_eigenvalues_nonneg, hX.spectrum_real_eq_range_eigenvalues]
  constructor
  · rintro hn x ⟨i, rfl⟩
    exact hn i
  · intro hn i
    exact hn _ ⟨i, rfl⟩

private theorem rare_bounds {m : ℕ} (hm : 0 < m)
    {a b c θ : ℝ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (har : a ≤ r m) :
    (D m a b c θ).IsHermitian ∧
    (∀ x ∈ spectrum ℝ (D m a b c θ), b ≤ x ∧ x ≤ 1) := by
  have hA : (A a b).IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    apply Pi.isSelfAdjoint.mpr
    intro i
    fin_cases i <;> simp [isSelfAdjoint_iff]
  have hC := C_hermitian b c θ
  have hCle : C b c θ ≤ b • (1 : M₂) := by
    rw [Matrix.le_iff]
    have he : b • (1 : M₂) - C b c θ =
        (b - c) • Matrix.vecMulVec (v θ) (star (v θ)) := by
      rw [C, sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul, neg_sub]
    rw [he]
    exact (Matrix.posSemidef_vecMulVec_self_star (v θ)).smul (sub_nonneg.mpr hcb.le)
  have hCpos : 0 ≤ C b c θ := by
    apply Matrix.PosSemidef.nonneg
    apply (spectrum_nonneg_iff hC).mpr
    intro x hx
    rcases (mem_spectrum_C b c θ x).mp hx with rfl | rfl
    · exact (hc.trans hcb).le
    · exact hc.le
  have hAl : b • (1 : M₂) ≤ A a b := by
    rw [Matrix.le_iff, show b • (1 : M₂) = Matrix.diagonal (fun _ => (b : ℂ)) by
      ext i j; by_cases h : i = j <;> simp [h]]
    rw [A, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp [hba.le]
  have hAu : A a b ≤ a • (1 : M₂) := by
    rw [Matrix.le_iff, show a • (1 : M₂) = Matrix.diagonal (fun _ => (a : ℂ)) by
      ext i j; by_cases h : i = j <;> simp [h]]
    rw [A, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp [hba.le]
  let : IsOrderedModule ℝ M₂ :=
    IsOrderedModule.of_smul_nonneg (fun t ht X hX => (hX.posSemidef.smul ht).nonneg)
  have hp : 0 ≤ p m := (p_pos m).le
  have hr : 0 < r m := r_pos hm
  have hD := (hA.sub (hC.smul (isSelfAdjoint_iff.mpr (star_trivial (p m))))).smul
    (isSelfAdjoint_iff.mpr (star_trivial ((r m)⁻¹)))
  have hrel : r m • D m a b c θ = A a b - p m • C b c θ := by
    rw [D, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hDl : b • (1 : M₂) ≤ D m a b c θ := by
    have hpC := smul_le_smul_of_nonneg_left hCle hp
    have hbr : r m • (b • (1 : M₂)) = b • (1 : M₂) - p m • (b • (1 : M₂)) := by
      conv_rhs => enter [1]; rw [← one_smul ℝ (b • (1 : M₂))]
      rw [← sub_smul, show (1 : ℝ) - p m = r m by linarith [weights m]]
    have ht := sub_le_sub hAl hpC
    rw [← hbr, ← hrel] at ht
    have h' := smul_le_smul_of_nonneg_left ht (inv_nonneg.mpr hr.le)
    simpa [← smul_smul, smul_smul (r m)⁻¹ (r m), inv_mul_cancel₀ hr.ne'] using h'
  have hDu : D m a b c θ ≤ (1 : M₂) := by
    have hq : A a b - p m • C b c θ ≤ r m • (1 : M₂) :=
      (sub_le_self _ (smul_nonneg hp hCpos)).trans
        (hAu.trans (smul_le_smul_of_nonneg_right har (by exact zero_le_one)))
    rw [← hrel] at hq
    have h' := smul_le_smul_of_nonneg_left hq (inv_nonneg.mpr hr.le)
    simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using h'
  refine ⟨hD, fun x hx => ?_⟩
  obtain ⟨hl, hu⟩ := spectrum_shift hD b x hx
  have hU := (spectrum_shift hD 1 x hx).2
  rw [Matrix.le_iff] at hDl hDu
  have hUp : 0 ≤ (1 : ℝ) • (1 : M₂) - D m a b c θ := by
    rw [one_smul]
    exact hDu.nonneg
  exact ⟨sub_nonneg.mp (spectrum_nonneg_of_nonneg hDl.nonneg hl),
    sub_nonneg.mp (spectrum_nonneg_of_nonneg hUp hU)⟩

/-- Exact least and greatest eigenvalues before and after the split. -/
theorem exact_extrema {m : ℕ} (hm : 0 < m)
    {a b c θ : ℝ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (har : a ≤ r m) :
    let α := p m / Z a b
    let β := r m / Z a b
    IsLeast (spectrum ℝ (joint (blocks m a b c θ))) (α * c) ∧
    IsGreatest (spectrum ℝ (joint (blocks m a b c θ))) β ∧
    IsLeast (spectrum ℝ (joint (splitBlocks m a b c θ))) (α * c) ∧
    IsGreatest (spectrum ℝ (joint (splitBlocks m a b c θ))) α := by
  dsimp only
  let α := p m / Z a b
  let β := r m / Z a b
  have hZ : 0 < Z a b := by unfold Z; linarith
  have hα : 0 < α := div_pos (p_pos m) hZ
  have hαβ : α ≤ β := div_le_div_of_nonneg_right (p_le_r hm) hZ.le
  have hb1 : b ≤ 1 := by
    have hr1 : r m ≤ 1 := by linarith [weights m, p_pos m]
    linarith
  obtain ⟨hD, hDb⟩ := rare_bounds hm hc hcb hba har (θ := θ)
  let U := high (C b c θ)
  let V := high (D m a b c θ)
  have hU := high_hermitian (C_hermitian b c θ)
  have hV := high_hermitian hD
  have hCmem (x : ℝ) : x ∈ spectrum ℝ U ↔ x = 1 ∨ x = b ∨ x = c := by
    change x ∈ spectrum ℝ (high (C b c θ)) ↔ _
    rw [mem_spectrum_high, mem_spectrum_C]
  have hVbounds (x : ℝ) (hx : x ∈ spectrum ℝ V) : x = 1 ∨ (b ≤ x ∧ x ≤ 1) :=
    (mem_spectrum_high _ _).mp hx |>.imp_right (hDb x)
  have hVone : (1 : ℝ) ∈ spectrum ℝ V := (mem_spectrum_high _ _).mpr (Or.inl rfl)
  have her (i : Bool) : (blocks m a b c θ i).IsHermitian := by
    cases i
    · exact hU.smul (isSelfAdjoint_iff.mpr (star_trivial α))
    · exact hV.smul (isSelfAdjoint_iff.mpr (star_trivial β))
  have hOld (x : ℝ) :
      x ∈ spectrum ℝ (joint (blocks m a b c θ)) ↔
      (∃ y, y ∈ spectrum ℝ U ∧ α * y = x) ∨
      (∃ y, y ∈ spectrum ℝ V ∧ β * y = x) := by
    rw [mem_spectrum_joint, Bool.exists_bool]
    change x ∈ spectrum ℝ (α • U) ∨ x ∈ spectrum ℝ (β • V) ↔ _
    rw [mem_spectrum_smul hU, mem_spectrum_smul hV]
  have hsβ : (m : ℝ)⁻¹ * β = α := by
    change (m : ℝ)⁻¹ * (r m / Z a b) = α
    rw [← mul_div_assoc, r_div_count hm]
  have hNew (x : ℝ) :
      x ∈ spectrum ℝ (joint (splitBlocks m a b c θ)) ↔
      (∃ y, y ∈ spectrum ℝ U ∧ α * y = x) ∨
      (∃ y, y ∈ spectrum ℝ V ∧ α * y = x) := by
    rw [mem_spectrum_refined _ her]
    constructor
    · rintro ⟨i, j, y, hy, hxy⟩
      cases i
      · obtain ⟨z, hz, he⟩ := (mem_spectrum_smul hU α y).mp hy
        exact Or.inl ⟨z, hz, he.trans (by simpa [uniformWeight] using hxy)⟩
      · obtain ⟨z, hz, he⟩ := (mem_spectrum_smul hV β y).mp hy
        refine Or.inr ⟨z, hz, ?_⟩
        rw [← hsβ, mul_assoc, he]
        simpa [uniformWeight] using hxy
    · intro h
      rcases h with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · refine ⟨false, ⟨0, by simp⟩, α * y, (mem_spectrum_smul hU α _).mpr ⟨y, hy, rfl⟩, ?_⟩
        simp [uniformWeight]
      · refine ⟨true, ⟨0, by simpa [UniformChild] using hm⟩, β * y,
          (mem_spectrum_smul hV β _).mpr ⟨y, hy, rfl⟩, ?_⟩
        simp [uniformWeight, ← mul_assoc, hsβ]
  have extrema (S : Set ℝ) (δ : ℝ) (hδ : α ≤ δ)
      (hS : ∀ x, x ∈ S ↔
        (∃ y, y ∈ spectrum ℝ U ∧ α * y = x) ∨
        (∃ y, y ∈ spectrum ℝ V ∧ δ * y = x)) :
      IsLeast S (α * c) ∧ IsGreatest S δ := by
    refine ⟨⟨(hS _).2 (Or.inl ⟨c, (hCmem _).2 (Or.inr (Or.inr rfl)), rfl⟩), ?_⟩,
      ⟨(hS _).2 (Or.inr ⟨1, hVone, mul_one δ⟩), ?_⟩⟩
    · intro x hx
      rcases (hS x).1 hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · have : c ≤ y := by rcases (hCmem _).1 hy with rfl | rfl | rfl <;> linarith
        exact mul_le_mul_of_nonneg_left this hα.le
      · have : c ≤ y := by rcases hVbounds _ hy with rfl | ⟨_, _⟩ <;> linarith
        exact (mul_le_mul_of_nonneg_right hδ hc.le).trans
          (mul_le_mul_of_nonneg_left this (hα.le.trans hδ))
    · intro x hx
      rcases (hS x).1 hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · have : y ≤ 1 := by rcases (hCmem _).1 hy with rfl | rfl | rfl <;> linarith
        exact (mul_le_mul_of_nonneg_left this hα.le).trans (by simpa using hδ)
      · have : y ≤ 1 := by rcases hVbounds _ hy with rfl | ⟨_, _⟩ <;> linarith
        simpa using mul_le_mul_of_nonneg_left this (hα.le.trans hδ)
  exact ⟨(extrema _ β hαβ hOld).1, (extrema _ β hαβ hOld).2,
    extrema _ α le_rfl hNew⟩


/-- A single explicit lower bound on L works for every m at least one. -/
theorem a_le_r_of_large {m : ℕ} (hm : 1 ≤ m) {L : ℝ}
    (hL : 3 * Real.log 2 ≤ L) : a L ≤ r m := by
  have ha : a L ≤ 1 / 2 := by
    have he : Real.exp (-L / 3) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr (by linarith)
    simpa [a, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div] using he
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : (1 : ℝ) / 2 ≤ r m := by
    unfold r
    apply (le_div_iff₀ (by positivity)).2
    linarith
  exact ha.trans hr

/-- For at least three refined flags, the same observable has equal physical
defects at actual log condition numbers L and L + log m. -/
theorem split_family {m : ℕ} (hm : 2 ≤ m) {L : ℝ} (hL : 0 < L)
    (hlarge : a L ≤ r m) (θ : ℝ) :
    let T := blocks m (a L) (b L) (c L) θ
    let R := splitBlocks m (a L) (b L) (c L) θ
    Fintype.card (Σ i : Bool, UniformChild true m i) = m + 1 ∧
    (joint T).PosDef ∧ (joint R).PosDef ∧
    (joint T).trace = 1 ∧ (joint R).trace = 1 ∧
    marginal T = (Z (a L) (b L))⁻¹ • high (A (a L) (b L)) ∧
    marginal R = marginal T ∧
    (K θ).IsHermitian ∧
    logDefect (joint R) (K θ) = logDefect (joint T) (K θ) ∧
    bkmGap (joint R) (K θ) = bkmGap (joint T) (K θ) ∧
    Real.log (spectralCondition (joint R)) = L ∧
    Real.log (spectralCondition (joint T)) = L + Real.log m := by
  dsimp only
  have hm0 : 0 < m := by omega
  have hc : 0 < c L := Real.exp_pos _
  have hcb : c L < b L := Real.exp_lt_exp.mpr (by linarith)
  have hba : b L < a L := Real.exp_lt_exp.mpr (by linarith)
  have hZ : 0 < Z (a L) (b L) := by unfold Z; linarith
  have hα : 0 < p m / Z (a L) (b L) := div_pos (p_pos m) hZ
  let T := blocks m (a L) (b L) (c L) θ
  let R := splitBlocks m (a L) (b L) (c L) θ
  obtain ⟨hlo, hhi, hlo', hhi'⟩ := exact_extrema hm0 hc hcb hba hlarge (θ := θ)
  have hT : ∀ i, (T i).PosDef := by
    obtain ⟨hD, hDb⟩ := rare_bounds hm0 hc hcb hba hlarge (θ := θ)
    intro i
    cases i
    · have h := high_hermitian (C_hermitian (b L) (c L) θ)
      apply Matrix.PosDef.smul _ hα
      apply h.posDef_iff_eigenvalues_pos.mpr
      intro j
      rcases (mem_spectrum_high _ _).mp (h.eigenvalues_mem_spectrum_real j) with he | he
      · rw [he]; norm_num
      · rcases (mem_spectrum_C _ _ _ _).mp he with he' | he' <;> rw [he']
        · exact hc.trans hcb
        · exact hc
    · have h := high_hermitian hD
      apply Matrix.PosDef.smul _ (div_pos (r_pos hm0) hZ)
      apply h.posDef_iff_eigenvalues_pos.mpr
      intro j
      rcases (mem_spectrum_high _ _).mp (h.eigenvalues_mem_spectrum_real j) with he | he
      · rw [he]; norm_num
      · exact (hc.trans hcb).trans_le (hDb _ he).1
  have hK : (K θ).IsHermitian := by
    change (K θ)ᴴ = K θ
    dsimp only [K]
    rw [Matrix.fromBlocks_conjTranspose]
    simp
  have hM : marginal T = _ := marginal_blocks hm0 (a L) (b L) (c L) θ
  have hTrace : (joint T).trace = 1 := by
    rw [← D5.S3.Quantum.Information.PartialTraceMutualInformation.trace_partialTraceRight]
    change (marginal T).trace = 1
    rw [hM]
    rw [Matrix.trace_smul]
    have hHigh : (high (A (a L) (b L))).trace = (Z (a L) (b L) : ℂ) := by
      simp [high, A, Z, Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_two, add_assoc]
    rw [hHigh]
    rw [Complex.real_smul, Complex.ofReal_inv]
    exact inv_mul_cancel₀ (show (Z (a L) (b L) : ℂ) ≠ 0 by exact_mod_cast hZ.ne')
  obtain ⟨hMarg, hMD, hG⟩ := uniform_refinement T hT true hm0 (K θ)
  have hTrace' : (joint R).trace = 1 := by
    rw [← D5.S3.Quantum.Information.PartialTraceMutualInformation.trace_partialTraceRight]
    change (marginal (uniformBlocks T true m)).trace = 1
    rw [hMarg, D5.S3.Quantum.Information.PartialTraceMutualInformation.trace_partialTraceRight, hTrace]
  have hR : (joint R).PosDef := by
    apply joint_posDef
    rintro ⟨i, j⟩
    apply (hT i).smul
    cases i <;> simp [uniformWeight, hm0]
  refine ⟨?_, joint_posDef T hT, hR, hTrace, hTrace', hM, hMarg, hK, hMD, hG, ?_, ?_⟩
  · simp [Fintype.card_sigma, UniformChild]
  · rw [spectralCondition_of_extrema hlo' hhi']
    rw [show (p m / Z (a L) (b L)) / (p m / Z (a L) (b L) * c L) = (c L)⁻¹ by
      field_simp [hα.ne', hc.ne', (p_pos m).ne']]
    simp [c, Real.log_inv, Real.log_exp]
  · rw [spectralCondition_of_extrema hlo hhi]
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm0
    have he : (r m / Z (a L) (b L)) / (p m / Z (a L) (b L) * c L) =
        (m : ℝ) / c L := by
      have hden : (m : ℝ) + 1 ≠ 0 := by positivity
      unfold r p
      field_simp [hden, hZ.ne', hc.ne']
    rw [he, Real.log_div hmR.ne' hc.ne']
    simp [c, Real.log_exp]
    ring

end SplitQutrit
end D5.S3.Quantum.Recovery.BKMFlagRefinement
