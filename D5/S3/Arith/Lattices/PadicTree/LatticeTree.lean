/- GID: D5/S3/Arith/Lattices/PadicTree/LatticeTree
   generality: G
   mirror-B: D5/B/S3/Arith/Lattices/PadicTree/LatticeTree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lattice classes in the p-adic plane form a tree with an explicit distance. -/

import D5.S3.Combinatorics.Graph.Distances.RootedTreeOverlap
import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# The tree of lattice classes in the p-adic plane

A lattice in `ℚ_p²` is spanned by the rows of an invertible matrix `M`; it is written `ℤ_p² M`. Two
lattices are homothetic if one is a scalar multiple of the other, and two classes are adjacent if
they have representatives with `p Λ ⊊ Λ' ⊊ Λ`.

* `isLeast_matContent`: the content of a matrix is the least valuation of an entry.
* `isTree_latticeGraph`: the graph is a tree, with an explicit formula for all distances, and
  `GL₂(ℚ_p)` acts on it by right multiplication.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Lattices.PadicTree.LatticeTree

open D5.S3.Combinatorics.Graph.Distances.RootedTreeOverlap
open Matrix
open scoped Pointwise

/-! ### Lattices in `ℚ_p²` and right multiplication by matrices -/

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- The standard lattice `ℤ_p²` in the space `ℚ_p²` of row vectors. -/
noncomputable def stdLattice : Submodule ℤ_[p] (Fin 2 → ℚ_[p]) :=
  LinearMap.range ((Algebra.linearMap ℤ_[p] ℚ_[p]).compLeft (Fin 2))

/-- Right multiplication `Λ ↦ Λ N` of a submodule of `ℚ_p²` by a matrix. -/
noncomputable def mulRight (N : Matrix (Fin 2) (Fin 2) ℚ_[p])
    (Λ : Submodule ℤ_[p] (Fin 2 → ℚ_[p])) : Submodule ℤ_[p] (Fin 2 → ℚ_[p]) :=
  Λ.map ((Matrix.vecMulLinear N).restrictScalars ℤ_[p])

private abbrev Mat (p : ℕ) [Fact p.Prime] := Matrix (Fin 2) (Fin 2) ℚ_[p]

private abbrev Sub (p : ℕ) [Fact p.Prime] := Submodule ℤ_[p] (Fin 2 → ℚ_[p])

private theorem mem_std {x : Fin 2 → ℚ_[p]} : x ∈ stdLattice p ↔ ∀ i, ‖x i‖ ≤ 1 := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact (y i).2
  · intro h
    exact ⟨fun i => ⟨x i, h i⟩, rfl⟩

private theorem mem_mulRight {N : Mat p} {Λ : Sub p} {x : Fin 2 → ℚ_[p]} :
    x ∈ mulRight N Λ ↔ ∃ y ∈ Λ, y ᵥ* N = x := by
  simp [mulRight, Submodule.mem_map]

private theorem mulRight_mulRight (M N : Mat p) (Λ : Sub p) :
    mulRight N (mulRight M Λ) = mulRight (M * N) Λ := by
  ext x
  simp only [mem_mulRight]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, (Matrix.vecMul_vecMul _ _ _).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, Matrix.vecMul_vecMul _ _ _⟩

private theorem mulRight_one (Λ : Sub p) : mulRight 1 Λ = Λ := by
  ext x; simp [mem_mulRight]

private theorem mul_inv_self' {N : Mat p} (h : N.det ≠ 0) : N * N⁻¹ = 1 :=
  Matrix.mul_nonsing_inv N (isUnit_iff_ne_zero.2 h)

private theorem inv_mul_self' {N : Mat p} (h : N.det ≠ 0) : N⁻¹ * N = 1 :=
  Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.2 h)

private theorem mulRight_mono (N : Mat p) {Λ Λ' : Sub p} (h : Λ ≤ Λ') :
    mulRight N Λ ≤ mulRight N Λ' := Submodule.map_mono h

private theorem mulRight_le_iff {N : Mat p} (h : N.det ≠ 0) {Λ Λ' : Sub p} :
    mulRight N Λ ≤ mulRight N Λ' ↔ Λ ≤ Λ' := by
  refine ⟨fun H => ?_, mulRight_mono N⟩
  have := mulRight_mono N⁻¹ H
  rwa [mulRight_mulRight, mulRight_mulRight, mul_inv_self' h, mulRight_one, mulRight_one] at this

private theorem mulRight_lt_iff {N : Mat p} (h : N.det ≠ 0) {Λ Λ' : Sub p} :
    mulRight N Λ < mulRight N Λ' ↔ Λ < Λ' := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, mulRight_le_iff h, mulRight_le_iff h]

private theorem smul_mulRight (c : ℚ_[p]) (N : Mat p) (Λ : Sub p) :
    c • mulRight N Λ = mulRight (c • N) Λ := by
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists]
  simp only [mem_mulRight]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, Matrix.vecMul_smul _ _ _⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, (Matrix.vecMul_smul _ _ _).symm⟩

private theorem smul_eq_mulRight (c : ℚ_[p]) (Λ : Sub p) :
    c • Λ = mulRight (c • (1 : Mat p)) Λ := by
  rw [← smul_mulRight, mulRight_one]

private theorem mulRight_smul (c : ℚ_[p]) (N : Mat p) (Λ : Sub p) :
    mulRight N (c • Λ) = c • mulRight N Λ := by
  rw [smul_eq_mulRight, mulRight_mulRight, smul_mulRight, smul_mul_assoc, one_mul]

private theorem det_smul_ne {c : ℚ_[p]} (hc : c ≠ 0) {N : Mat p} (h : N.det ≠ 0) :
    (c • N).det ≠ 0 := by
  rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hc) h

private theorem smul_lt_iff {c : ℚ_[p]} (hc : c ≠ 0) {Λ Λ' : Sub p} : c • Λ < c • Λ' ↔ Λ < Λ' := by
  rw [smul_eq_mulRight, smul_eq_mulRight, mulRight_lt_iff (det_smul_ne hc (by simp))]

/-! ### Integral matrices -/

private def IsInt (M : Mat p) : Prop := ∀ i j, ‖M i j‖ ≤ 1

private theorem norm_add_mul_le {a b c d : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hd : ‖d‖ ≤ 1) : ‖a * b + c * d‖ ≤ 1 := by
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hd

private theorem IsInt.mul {M N : Mat p} (hM : IsInt M) (hN : IsInt N) : IsInt (M * N) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact norm_add_mul_le (hM _ _) (hN _ _) (hM _ _) (hN _ _)

private theorem IsInt.norm_det_le {M : Mat p} (hM : IsInt M) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_fin_two, sub_eq_add_neg, ← neg_mul]
  exact norm_add_mul_le (hM _ _) (hM _ _) (by rw [norm_neg]; exact hM _ _) (hM _ _)

private theorem norm_inv_apply (M : Mat p) (i j : Fin 2) :
    ∃ i' j', ‖M⁻¹ i j‖ = ‖M.det‖⁻¹ * ‖M i' j'‖ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact ⟨1, 1, by simp⟩
  · exact ⟨0, 1, by simp⟩
  · exact ⟨1, 0, by simp⟩
  · exact ⟨0, 0, by simp⟩

private theorem IsInt.inv {M : Mat p} (hM : IsInt M) (hd : ‖M.det‖ = 1) : IsInt M⁻¹ := by
  intro i j
  obtain ⟨i', j', h⟩ := norm_inv_apply M i j
  simpa [h, hd] using hM _ _

private theorem mulRight_std_le_iff {M N : Mat p} (hN : N.det ≠ 0) :
    mulRight M (stdLattice p) ≤ mulRight N (stdLattice p) ↔ IsInt (M * N⁻¹) := by
  constructor
  · intro h i j
    have h1 : Pi.single i 1 ᵥ* M ∈ mulRight M (stdLattice p) := by
      refine mem_mulRight.2 ⟨_, mem_std.2 fun k => ?_, rfl⟩
      by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    obtain ⟨y, hy, hyx⟩ := mem_mulRight.1 (h h1)
    have h2 : y = Pi.single i 1 ᵥ* (M * N⁻¹) := by
      rw [← Matrix.vecMul_vecMul, ← hyx, Matrix.vecMul_vecMul, mul_inv_self' hN, Matrix.vecMul_one]
    have h3 := mem_std.1 hy j
    rwa [h2, Matrix.single_one_vecMul] at h3
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := mem_mulRight.1 hx
    refine mem_mulRight.2 ⟨y ᵥ* (M * N⁻¹), mem_std.2 fun j => ?_, ?_⟩
    · rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      exact norm_add_mul_le (mem_std.1 hy _) (h _ _) (mem_std.1 hy _) (h _ _)
    · rw [Matrix.vecMul_vecMul, mul_assoc, inv_mul_self' hN, mul_one]

/-! ### Content and index of a matrix -/

private theorem p_ne_zero : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero

private theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

private theorem norm_le_zpow_iff {x : ℚ_[p]} (hx : x ≠ 0) (c : ℤ) :
    ‖x‖ ≤ (p : ℝ) ^ (-c) ↔ c ≤ x.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hx, zpow_le_zpow_iff_right₀ one_lt_p, neg_le_neg_iff]

/-- The content of a matrix over `ℚ_p`: the largest `c` for which `p ^ c` divides every entry. -/
noncomputable def matContent (M : Matrix (Fin 2) (Fin 2) ℚ_[p]) : ℤ :=
  sSup {c : ℤ | ∀ i j, ‖M i j‖ ≤ (p : ℝ) ^ (-c)}

private theorem exists_content {M : Mat p} (hM : M ≠ 0) :
    ∃ i j, M i j ≠ 0 ∧ (∀ c : ℤ, (∀ i j, ‖M i j‖ ≤ (p : ℝ) ^ (-c)) ↔ c ≤ (M i j).valuation) := by
  obtain ⟨⟨i, j⟩, hij⟩ := Finite.exists_max fun q : Fin 2 × Fin 2 => ‖M q.1 q.2‖
  have h0 : M i j ≠ 0 := by
    intro h
    apply hM
    ext a b
    have := hij (a, b)
    rw [h, norm_zero] at this
    exact norm_le_zero_iff.1 this
  refine ⟨i, j, h0, fun c => ?_⟩
  rw [← norm_le_zpow_iff h0]
  exact ⟨fun h => h i j, fun h a b => (hij (a, b)).trans h⟩

private theorem le_matContent_iff {M : Mat p} (hM : M ≠ 0) (c : ℤ) :
    c ≤ matContent M ↔ ∀ i j, ‖M i j‖ ≤ (p : ℝ) ^ (-c) := by
  obtain ⟨i, j, -, h⟩ := exists_content hM
  have : matContent M = (M i j).valuation := by
    have h1 : {c : ℤ | ∀ i j, ‖M i j‖ ≤ (p : ℝ) ^ (-c)} = Set.Iic (M i j).valuation := by
      ext c; exact h c
    rw [matContent, h1, csSup_Iic]
  rw [this, h]

/-- The content of a nonzero matrix is the least valuation of a nonzero entry, and `p ^ c` divides
every entry exactly when `c` is at most the content. -/
theorem isLeast_matContent {M : Matrix (Fin 2) (Fin 2) ℚ_[p]} (hM : M ≠ 0) :
    IsLeast {v : ℤ | ∃ i j, M i j ≠ 0 ∧ (M i j).valuation = v} (matContent M) ∧
      ∀ c : ℤ, c ≤ matContent M ↔ ∀ i j, ‖M i j‖ ≤ (p : ℝ) ^ (-c) := by
  refine ⟨?_, le_matContent_iff hM⟩
  constructor
  · obtain ⟨i, j, h0, h⟩ := exists_content hM
    refine ⟨i, j, h0, le_antisymm ?_ ?_⟩
    · rw [le_matContent_iff hM, h]
    · rw [← h, ← le_matContent_iff hM]
  · rintro _ ⟨i, j, h0, rfl⟩
    rw [← norm_le_zpow_iff h0]
    exact (le_matContent_iff hM _).1 le_rfl i j

private theorem ne_zero_of_det {M : Mat p} (h : M.det ≠ 0) : M ≠ 0 := by
  rintro rfl
  exact h (by simp)

private theorem isInt_zpow_smul_iff {M : Mat p} (hM : M ≠ 0) (c : ℤ) :
    IsInt ((p : ℚ_[p]) ^ (-c) • M) ↔ c ≤ matContent M := by
  rw [le_matContent_iff hM]
  refine forall₂_congr fun i j => ?_
  have h1 : (0 : ℝ) < (p : ℝ) ^ c := zpow_pos (by linarith [one_lt_p (p := p)]) _
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p_zpow, neg_neg, zpow_neg, ← one_div,
    le_div_iff₀' h1]

private theorem matContent_le_mul {U M : Mat p} (hU : IsInt U) (hUM : U * M ≠ 0) :
    matContent M ≤ matContent (U * M) := by
  have hM : M ≠ 0 := right_ne_zero_of_mul hUM
  rw [← isInt_zpow_smul_iff hUM, ← mul_smul_comm]
  exact hU.mul ((isInt_zpow_smul_iff hM _).2 le_rfl)

private theorem matContent_smul {c : ℚ_[p]} (hc : c ≠ 0) {M : Mat p} (hM : M ≠ 0) :
    matContent (c • M) = matContent M + c.valuation := by
  have hcM : c • M ≠ 0 := smul_ne_zero hc hM
  have key : ∀ n : ℤ, n ≤ matContent (c • M) ↔ n - c.valuation ≤ matContent M := by
    intro n
    rw [le_matContent_iff hcM, le_matContent_iff hM]
    refine forall₂_congr fun i j => ?_
    have h1 : (0 : ℝ) < (p : ℝ) ^ (-c.valuation) := zpow_pos (by linarith [one_lt_p (p := p)]) _
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Padic.norm_eq_zpow_neg_valuation hc,
      show -n = -c.valuation + -(n - c.valuation) by ring,
      zpow_add₀ (by linarith [one_lt_p (p := p)] : (p : ℝ) ≠ 0), mul_le_mul_iff_right₀ h1]
  have h1 := (key _).1 le_rfl
  have h2 := (key (matContent M + c.valuation)).2 (by simp)
  omega

private noncomputable def level (M : Mat p) : ℤ := M.det.valuation - 2 * matContent M

private theorem valuation_det_smul {c : ℚ_[p]} (hc : c ≠ 0) {M : Mat p} (hM : M.det ≠ 0) :
    (c • M).det.valuation = M.det.valuation + 2 * c.valuation := by
  rw [Matrix.det_smul, Fintype.card_fin, Padic.valuation_mul (pow_ne_zero _ hc) hM,
    Padic.valuation_pow]
  push_cast
  ring

private theorem level_smul {c : ℚ_[p]} (hc : c ≠ 0) {M : Mat p} (hM : M.det ≠ 0) :
    level (c • M) = level M := by
  rw [level, level, valuation_det_smul hc hM, matContent_smul hc (ne_zero_of_det hM)]
  ring

/-- If the lattice of `N` lies in the lattice of `M`, its index is at least as large, and equality
of the indices forces equality of the lattices. -/
private theorem index_le {M N : Mat p} (hM : M.det ≠ 0) (hN : N.det ≠ 0)
    (h : mulRight N (stdLattice p) ≤ mulRight M (stdLattice p)) :
    M.det.valuation ≤ N.det.valuation ∧ matContent M ≤ matContent N ∧
      (N.det.valuation ≤ M.det.valuation →
        mulRight N (stdLattice p) = mulRight M (stdLattice p)) := by
  rw [mulRight_std_le_iff hM] at h
  have hU : N * M⁻¹ * M = N := by rw [mul_assoc, inv_mul_self' hM, mul_one]
  have hdet : (N * M⁻¹).det * M.det = N.det := by rw [← Matrix.det_mul, hU]
  have hU0 : (N * M⁻¹).det ≠ 0 := left_ne_zero_of_mul (hdet ▸ hN)
  have hval : N.det.valuation = (N * M⁻¹).det.valuation + M.det.valuation := by
    rw [← hdet, Padic.valuation_mul hU0 hM]
  have hpos := (Padic.norm_le_one_iff_val_nonneg _).1 h.norm_det_le
  refine ⟨by omega, ?_, fun hle => ?_⟩
  · conv_rhs => rw [← hU]
    exact matContent_le_mul h (by rw [hU]; exact ne_zero_of_det hN)
  · apply le_antisymm ((mulRight_std_le_iff hM).2 h)
    rw [mulRight_std_le_iff hN]
    have h1 : ‖(N * M⁻¹).det‖ = 1 := by
      rw [Padic.norm_eq_zpow_neg_valuation hU0, show (N * M⁻¹).det.valuation = 0 by omega]
      simp
    have h2 := h.inv h1
    have h3 : (N * M⁻¹)⁻¹ = M * N⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [mul_assoc, ← mul_assoc M⁻¹, inv_mul_self' hM, one_mul, mul_inv_self' hN]
    rwa [h3] at h2

private theorem level_congr {M N : Mat p} (hM : M.det ≠ 0) (hN : N.det ≠ 0)
    (h : mulRight N (stdLattice p) = mulRight M (stdLattice p)) : level N = level M := by
  obtain ⟨h1, h2, -⟩ := index_le hM hN h.le
  obtain ⟨h3, h4, -⟩ := index_le hN hM h.ge
  rw [level, level]
  omega

private theorem level_nonneg {M : Mat p} (hM : M.det ≠ 0) : 0 ≤ level M ∧
    (level M = 0 → mulRight ((p : ℚ_[p]) ^ (-matContent M) • M) (stdLattice p) = stdLattice p) := by
  have hc : (p : ℚ_[p]) ^ (-matContent M) ≠ 0 := zpow_ne_zero _ p_ne_zero
  have h1 : IsInt ((p : ℚ_[p]) ^ (-matContent M) • M) :=
    (isInt_zpow_smul_iff (ne_zero_of_det hM) _).2 le_rfl
  have h2 := (Padic.norm_le_one_iff_val_nonneg _).1 h1.norm_det_le
  rw [valuation_det_smul hc hM, Padic.valuation_zpow, Padic.valuation_p] at h2
  refine ⟨by rw [level]; linarith, fun h0 => ?_⟩
  have h3 : mulRight ((p : ℚ_[p]) ^ (-matContent M) • M) (stdLattice p) ≤
      mulRight 1 (stdLattice p) := by
    rw [mulRight_std_le_iff (by simp), inv_one, mul_one]
    exact h1
  have h4 := (index_le (by simp) (det_smul_ne hc hM) h3).2.2 (by
    rw [valuation_det_smul hc hM, Padic.valuation_zpow, Padic.valuation_p, Matrix.det_one,
      Padic.valuation_one]
    rw [level] at h0
    linarith)
  rw [h4, mulRight_one]

/-! ### Lattices and their matrices -/

private theorem isLattice_mulRight_std {M : Mat p} (hM : M.det ≠ 0) :
    Submodule.IsLattice ℚ_[p] (mulRight M (stdLattice p)) where
  fg := (Submodule.fg_range _).map _
  span_eq_top := by
    rw [eq_top_iff]
    intro z _
    have h1 : z = ∑ i, (z ᵥ* M⁻¹) i • (Pi.single i (1 : ℚ_[p]) ᵥ* M) := by
      have h2 : (z ᵥ* M⁻¹) ᵥ* M = z := by
        rw [Matrix.vecMul_vecMul, inv_mul_self' hM, Matrix.vecMul_one]
      conv_lhs => rw [← h2, Matrix.vecMul_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.single_one_vecMul]
      rfl
    rw [h1]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine mem_mulRight.2 ⟨_, mem_std.2 fun k => ?_, rfl⟩
    by_cases hk : k = i
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]

private theorem exists_matrix (Λ : Sub p) [Submodule.IsLattice ℚ_[p] Λ] :
    ∃ M : Mat p, M.det ≠ 0 ∧ Λ = mulRight M (stdLattice p) := by
  have hrank : Module.finrank ℤ_[p] Λ = 2 := by
    rw [Submodule.IsLattice.finrank_of_pi ℚ_[p] Λ, Fintype.card_fin]
  let b : Module.Basis (Fin 2) ℤ_[p] Λ := Module.finBasisOfFinrankEq ℤ_[p] Λ hrank
  let M : Mat p := Matrix.of fun i => ((b i : Λ) : Fin 2 → ℚ_[p])
  have hM : M.det ≠ 0 := by
    have h1 : LinearIndependent ℚ_[p] M.row := by
      have := (b.extendOfIsLattice ℚ_[p]).linearIndependent
      convert this using 1
      ext i j
      rw [Module.Basis.extendOfIsLattice_apply]
      rfl
    have h2 := Matrix.linearIndependent_row_iff_isUnit.1 h1
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h2).ne_zero
  refine ⟨M, hM, le_antisymm ?_ ?_⟩
  · intro x hx
    refine mem_mulRight.2 ⟨fun i => ((b.repr ⟨x, hx⟩ i : ℤ_[p]) : ℚ_[p]),
      mem_std.2 fun i => (b.repr ⟨x, hx⟩ i).2, ?_⟩
    have h1 := congrArg (Subtype.val) (b.sum_repr ⟨x, hx⟩)
    rw [Matrix.vecMul_eq_sum]
    conv_rhs => rw [← show ((⟨x, hx⟩ : Λ) : Fin 2 → ℚ_[p]) = x from rfl, ← h1]
    rw [Submodule.coe_sum]
    rfl
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_mulRight.1 hx
    rw [Matrix.vecMul_eq_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : y i • M i = (⟨y i, mem_std.1 hy i⟩ : ℤ_[p]) • ((b i : Λ) : Fin 2 → ℚ_[p]) := rfl
    rw [this]
    exact Λ.smul_mem _ (b i).2

/-! ### The graph of homothety classes of lattices -/

variable (p)

/-- The `ℤ_p`-lattices in `ℚ_p²`. -/
def PadicLattice : Type :=
  {Λ : Submodule ℤ_[p] (Fin 2 → ℚ_[p]) // Submodule.IsLattice ℚ_[p] Λ}

/-- Two lattices are homothetic if one is a nonzero multiple of the other. -/
def homothety : Setoid (PadicLattice p) where
  r Λ Λ' := ∃ c : ℚ_[p], c ≠ 0 ∧ Λ'.1 = c • Λ.1
  iseqv := by
    refine ⟨fun Λ => ⟨1, one_ne_zero, (one_smul _ _).symm⟩, ?_, ?_⟩
    · rintro Λ Λ' ⟨c, hc, h⟩
      exact ⟨c⁻¹, inv_ne_zero hc, by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
    · rintro Λ Λ' Λ'' ⟨c, hc, h⟩ ⟨c', hc', h'⟩
      exact ⟨c' * c, mul_ne_zero hc' hc, by rw [h', h, smul_smul]⟩

/-- The vertices of the Bruhat–Tits tree: homothety classes of lattices in `ℚ_p²`. -/
def LatticeVertex : Type := Quotient (homothety p)

variable {p}

private theorem mk_eq_mk_iff {Λ Λ' : PadicLattice p} :
    Quotient.mk (homothety p) Λ = Quotient.mk (homothety p) Λ' ↔
      ∃ c : ℚ_[p], c ≠ 0 ∧ Λ'.1 = c • Λ.1 :=
  Quotient.eq

private theorem index_lt {M N : Mat p} (hM : M.det ≠ 0) (hN : N.det ≠ 0)
    (h : mulRight N (stdLattice p) < mulRight M (stdLattice p)) :
    M.det.valuation < N.det.valuation := by
  by_contra hcon
  exact h.ne ((index_le hM hN h.le).2.2 (not_lt.1 hcon))

variable (p) in
/-- The graph of lattice classes: `[Λ]` and `[Λ']` are adjacent if the representatives can be chosen
with `p Λ ⊊ Λ' ⊊ Λ`. -/
def latticeGraph : SimpleGraph (LatticeVertex p) where
  Adj v w := ∃ Λ Λ' : PadicLattice p, Quotient.mk (homothety p) Λ = v ∧
    Quotient.mk (homothety p) Λ' = w ∧ (p : ℚ_[p]) • Λ.1 < Λ'.1 ∧ Λ'.1 < Λ.1
  symm := ⟨by
    rintro _ _ ⟨Λ, Λ', rfl, rfl, h1, h2⟩
    have := Λ.2
    have hL : Submodule.IsLattice ℚ_[p] ((p : ℚ_[p]) • Λ.1) := by
      obtain ⟨M, hM, h⟩ := exists_matrix Λ.1
      rw [h, smul_mulRight]
      exact isLattice_mulRight_std (det_smul_ne p_ne_zero hM)
    exact ⟨Λ', ⟨(p : ℚ_[p]) • Λ.1, hL⟩, rfl,
      (mk_eq_mk_iff.2 ⟨(p : ℚ_[p]), p_ne_zero, rfl⟩).symm, (smul_lt_iff p_ne_zero).2 h2, h1⟩⟩
  loopless := ⟨by
    rintro _ ⟨Λ, Λ', rfl, h, h1, h2⟩
    have := Λ.2
    obtain ⟨c, hc, hcΛ⟩ := mk_eq_mk_iff.1 h.symm
    obtain ⟨M, hM, hΛ⟩ := exists_matrix Λ.1
    rw [hcΛ, hΛ, smul_mulRight] at h2
    rw [hcΛ, hΛ, smul_mulRight, smul_mulRight] at h1
    have h3 := index_lt hM (det_smul_ne hc hM) h2
    have h4 := index_lt (det_smul_ne hc hM) (det_smul_ne p_ne_zero hM) h1
    rw [valuation_det_smul hc hM] at h3 h4
    rw [valuation_det_smul p_ne_zero hM, Padic.valuation_p] at h4
    omega⟩

/-- The class of the lattice `ℤ_p² M` spanned by the rows of an invertible matrix `M`. (For a
singular matrix the value is the class of `ℤ_p²`.) -/
noncomputable def vertexOf (M : Matrix (Fin 2) (Fin 2) ℚ_[p]) : LatticeVertex p :=
  open Classical in
  if h : M.det ≠ 0 then
    Quotient.mk (homothety p) ⟨mulRight M (stdLattice p), isLattice_mulRight_std h⟩
  else Quotient.mk (homothety p) ⟨mulRight 1 (stdLattice p), isLattice_mulRight_std (by simp)⟩

variable (p) in
/-- The root of the tree: the class of `ℤ_p²`. -/
noncomputable def rootVertex : LatticeVertex p := vertexOf 1

private theorem vertexOf_eq {M : Mat p} (h : M.det ≠ 0) :
    vertexOf M = Quotient.mk (homothety p) ⟨mulRight M (stdLattice p), isLattice_mulRight_std h⟩ :=
  dite_eq_left h

private theorem exists_vertexOf_eq (v : LatticeVertex p) :
    ∃ M : Mat p, M.det ≠ 0 ∧ vertexOf M = v := by
  induction v using Quotient.inductionOn with
  | h Λ =>
    have := Λ.2
    obtain ⟨M, hM, h⟩ := exists_matrix Λ.1
    refine ⟨M, hM, ?_⟩
    rw [vertexOf_eq hM]
    exact congrArg _ (Subtype.ext h.symm)

private theorem vertexOf_eq_iff {M N : Mat p} (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    vertexOf M = vertexOf N ↔
      ∃ c : ℚ_[p], c ≠ 0 ∧ mulRight N (stdLattice p) = c • mulRight M (stdLattice p) := by
  rw [vertexOf_eq hM, vertexOf_eq hN]
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

private theorem level_eq_of_vertexOf_eq {M N : Mat p} (hM : M.det ≠ 0) (hN : N.det ≠ 0)
    (h : vertexOf M = vertexOf N) : level M = level N := by
  obtain ⟨c, hc, hcN⟩ := (vertexOf_eq_iff hM hN).1 h
  rw [smul_mulRight] at hcN
  rw [level_congr (det_smul_ne hc hM) hN hcN, level_smul hc hM]

private theorem adj_vertexOf_iff {M : Mat p} (hM : M.det ≠ 0) (w : LatticeVertex p) :
    (latticeGraph p).Adj (vertexOf M) w ↔ ∃ N : Mat p, N.det ≠ 0 ∧ vertexOf N = w ∧
      (p : ℚ_[p]) • mulRight M (stdLattice p) < mulRight N (stdLattice p) ∧
      mulRight N (stdLattice p) < mulRight M (stdLattice p) := by
  constructor
  · rintro ⟨Λ, Λ', h1, h2, h3, h4⟩
    rw [vertexOf_eq hM] at h1
    obtain ⟨c, hc, hcΛ⟩ := Quotient.exact h1
    have := Λ'.2
    obtain ⟨N, hN, hΛ'⟩ := exists_matrix Λ'.1
    change mulRight M (stdLattice p) = c • Λ.1 at hcΛ
    refine ⟨c • N, det_smul_ne hc hN, ?_, ?_, ?_⟩
    · rw [← h2, ← vertexOf_eq_iff (det_smul_ne hc hN) hN |>.2 ⟨c⁻¹, inv_ne_zero hc, by
        rw [smul_mulRight, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩ |>.symm, vertexOf_eq hN]
      congr 1
      exact Subtype.ext hΛ'.symm
    · rw [hcΛ, ← smul_mulRight, ← hΛ', smul_comm, smul_lt_iff hc]
      exact h3
    · rw [hcΛ, ← smul_mulRight, ← hΛ', smul_lt_iff hc]
      exact h4
  · rintro ⟨N, hN, rfl, h1, h2⟩
    exact ⟨⟨_, isLattice_mulRight_std hM⟩, ⟨_, isLattice_mulRight_std hN⟩, (vertexOf_eq hM).symm,
      (vertexOf_eq hN).symm, h1, h2⟩

private theorem content_step {M N : Mat p} (hM : M.det ≠ 0) (hN : N.det ≠ 0)
    (h1 : (p : ℚ_[p]) • mulRight M (stdLattice p) < mulRight N (stdLattice p))
    (h2 : mulRight N (stdLattice p) < mulRight M (stdLattice p)) :
    N.det.valuation = M.det.valuation + 1 ∧
      (matContent N = matContent M ∨ matContent N = matContent M + 1) := by
  rw [smul_mulRight] at h1
  have hpM := det_smul_ne (p_ne_zero (p := p)) hM
  have h3 := index_lt hM hN h2
  have h4 := index_lt hN hpM h1
  have h5 := (index_le hM hN h2.le).2.1
  have h6 := (index_le hN hpM h1.le).2.1
  rw [valuation_det_smul p_ne_zero hM, Padic.valuation_p] at h4
  rw [matContent_smul p_ne_zero (ne_zero_of_det hM), Padic.valuation_p] at h6
  omega

private noncomputable def levelFn (v : LatticeVertex p) : ℕ :=
  (level (Classical.choose (exists_vertexOf_eq v))).toNat

private theorem levelFn_vertexOf {M : Mat p} (hM : M.det ≠ 0) :
    (levelFn (vertexOf M) : ℤ) = level M := by
  have h := Classical.choose_spec (exists_vertexOf_eq (vertexOf M))
  rw [levelFn, level_eq_of_vertexOf_eq h.1 hM h.2, Int.toNat_of_nonneg (level_nonneg hM).1]

/-- `L_M ≤ p ^ c ℤ_p²` in terms of the content. -/
private theorem le_smul_std_iff {M : Mat p} (hM : M.det ≠ 0) (c : ℤ) :
    mulRight M (stdLattice p) ≤ (p : ℚ_[p]) ^ c • stdLattice p ↔ c ≤ matContent M := by
  have hc : (p : ℚ_[p]) ^ c ≠ 0 := zpow_ne_zero _ p_ne_zero
  have hd : ((p : ℚ_[p]) ^ c • (1 : Mat p)).det ≠ 0 := det_smul_ne hc (by simp)
  rw [smul_eq_mulRight, mulRight_std_le_iff hd, ← isInt_zpow_smul_iff (ne_zero_of_det hM)]
  have : M * ((p : ℚ_[p]) ^ c • (1 : Mat p))⁻¹ = (p : ℚ_[p]) ^ (-c) • M := by
    have h1 : ((p : ℚ_[p]) ^ c • (1 : Mat p))⁻¹ = (p : ℚ_[p]) ^ (-c) • (1 : Mat p) := by
      apply Matrix.inv_eq_right_inv
      rw [smul_mul_smul_comm, one_mul, ← zpow_add₀ p_ne_zero, add_neg_cancel, zpow_zero, one_smul]
    rw [h1, mul_smul_comm, mul_one]
  rw [this]

/-- `p ^ m ℤ_p² ≤ L_M` in terms of the content. -/
private theorem smul_std_le_iff {M : Mat p} (hM : M.det ≠ 0) (m : ℤ) :
    (p : ℚ_[p]) ^ m • stdLattice p ≤ mulRight M (stdLattice p) ↔
      M.det.valuation - m ≤ matContent M := by
  rw [smul_eq_mulRight, mulRight_std_le_iff hM, smul_mul_assoc, one_mul,
    le_matContent_iff (ne_zero_of_det hM)]
  have hp0 : (0 : ℝ) < p := by linarith [one_lt_p (p := p)]
  have key : ∀ x : ℚ_[p], ‖(p : ℚ_[p]) ^ m‖ * (‖M.det‖⁻¹ * ‖x‖) ≤ 1 ↔
      ‖x‖ ≤ (p : ℝ) ^ (-(M.det.valuation - m)) := by
    intro x
    have h1 : (0 : ℝ) < (p : ℝ) ^ (M.det.valuation - m) := zpow_pos hp0 _
    rw [Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation hM, ← zpow_neg, neg_neg, ← mul_assoc,
      ← zpow_add₀ hp0.ne', show -m + M.det.valuation = M.det.valuation - m by ring, zpow_neg,
      ← one_div, le_div_iff₀' h1]
  have hadj : ∀ i j, ∃ i' j', ‖M i j‖ = ‖M.det‖ * ‖M⁻¹ i' j'‖ := by
    have hd : ‖M.det‖ ≠ 0 := norm_ne_zero_iff.2 hM
    intro i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact ⟨1, 1, by simp [hd]⟩
    · exact ⟨0, 1, by simp [hd]⟩
    · exact ⟨1, 0, by simp [hd]⟩
    · exact ⟨0, 0, by simp [hd]⟩
  constructor
  · intro h i j
    obtain ⟨i', j', hij⟩ := hadj i j
    rw [← key, hij, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hM), ← norm_mul]
    exact h i' j'
  · intro h i j
    obtain ⟨i', j', hij⟩ := norm_inv_apply M i j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hij, key]
    exact h i' j'

private theorem matContent_one : matContent (1 : Mat p) = 0 := by
  obtain ⟨⟨i, j, h0, h⟩, -⟩ := (isLeast_matContent (M := (1 : Mat p)) one_ne_zero).1
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Padic.valuation_one] at h
    exact h.symm
  · exact absurd (Matrix.one_apply_ne hij) h0

private theorem matContent_zpow_one (m : ℤ) : matContent ((p : ℚ_[p]) ^ m • (1 : Mat p)) = m := by
  rw [matContent_smul (zpow_ne_zero _ p_ne_zero) one_ne_zero, matContent_one, zero_add,
    Padic.valuation_zpow, Padic.valuation_p, mul_one]

private theorem isLevel_levelFn : IsLevel (latticeGraph p) (rootVertex p) levelFn where
  root v := by
    constructor
    · intro h
      obtain ⟨M, hM, rfl⟩ := exists_vertexOf_eq v
      have h1 := levelFn_vertexOf hM
      rw [h] at h1
      have h2 := (level_nonneg hM).2 (by simpa using h1.symm)
      have hc : (p : ℚ_[p]) ^ (-matContent M) ≠ 0 := zpow_ne_zero _ p_ne_zero
      rw [rootVertex, vertexOf_eq_iff hM (by simp)]
      exact ⟨_, hc, by rw [smul_mulRight, h2, mulRight_one]⟩
    · rintro rfl
      have h1 := levelFn_vertexOf (p := p) (M := 1) (by simp)
      rw [rootVertex]
      rw [level, matContent_one, Matrix.det_one, Padic.valuation_one] at h1
      omega
  adj v w h := by
    obtain ⟨M, hM, rfl⟩ := exists_vertexOf_eq v
    obtain ⟨N, hN, rfl, h1, h2⟩ := (adj_vertexOf_iff hM w).1 h
    obtain ⟨h3, h4⟩ := content_step hM hN h1 h2
    have h5 := levelFn_vertexOf hM
    have h6 := levelFn_vertexOf hN
    rw [level] at h5 h6
    omega
  exists_parent v hv := by
    obtain ⟨M, hM, rfl⟩ := exists_vertexOf_eq v
    have h5 := levelFn_vertexOf hM
    rw [level] at h5
    have := isLattice_mulRight_std hM
    have hS : Submodule.IsLattice ℚ_[p] ((p : ℚ_[p]) ^ (matContent M + 1) • stdLattice p) := by
      rw [smul_eq_mulRight]
      exact isLattice_mulRight_std (det_smul_ne (zpow_ne_zero _ p_ne_zero) (by simp))
    obtain ⟨N, hN, hNe⟩ := exists_matrix
      (mulRight M (stdLattice p) ⊓ (p : ℚ_[p]) ^ (matContent M + 1) • stdLattice p)
    have hpM := det_smul_ne (p_ne_zero (p := p)) hM
    have h7 : matContent ((p : ℚ_[p]) • M) = matContent M + 1 := by
      rw [matContent_smul p_ne_zero (ne_zero_of_det hM), Padic.valuation_p]
    have hle : (p : ℚ_[p]) • mulRight M (stdLattice p) ≤ mulRight M (stdLattice p) := by
      rw [smul_mulRight, mulRight_std_le_iff hM, smul_mul_assoc, mul_inv_self' hM]
      intro i j
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.one_apply]
      have := (Padic.norm_p_lt_one (p := p)).le
      split_ifs
      · rw [norm_one, mul_one]; exact this
      · rw [norm_zero, mul_zero]; exact zero_le_one
    have h1 : (p : ℚ_[p]) • mulRight M (stdLattice p) < mulRight N (stdLattice p) := by
      rw [← hNe]
      refine lt_of_le_not_ge (le_inf hle ?_) fun hcon => ?_
      · rw [smul_mulRight, le_smul_std_iff hpM, h7]
      · have h8 : (p : ℚ_[p]) ^ (M.det.valuation - matContent M) • stdLattice p ≤
            (p : ℚ_[p]) • mulRight M (stdLattice p) := by
          refine le_trans (le_inf ((smul_std_le_iff hM _).2 (by omega)) ?_) hcon
          rw [smul_eq_mulRight, le_smul_std_iff (det_smul_ne (zpow_ne_zero _ p_ne_zero) (by simp)),
            matContent_zpow_one]
          omega
        rw [smul_mulRight, smul_std_le_iff hpM, h7, valuation_det_smul p_ne_zero hM,
          Padic.valuation_p] at h8
        omega
    have h2 : mulRight N (stdLattice p) < mulRight M (stdLattice p) := by
      rw [← hNe]
      refine lt_of_le_not_ge inf_le_left fun hcon => ?_
      have := (le_smul_std_iff hM _).1 (hcon.trans inf_le_right)
      omega
    obtain ⟨h3, h4⟩ := content_step hM hN h1 h2
    have h9 : matContent M + 1 ≤ matContent N := by
      rw [← le_smul_std_iff hN, ← hNe]
      exact inf_le_right
    have h6 := levelFn_vertexOf hN
    rw [level] at h6
    exact ⟨vertexOf N, (adj_vertexOf_iff hM _).2 ⟨N, hN, rfl, h1, h2⟩, by omega⟩
  parent_unique v w w' hw hw' hl hl' := by
    obtain ⟨M, hM, rfl⟩ := exists_vertexOf_eq v
    obtain ⟨N, hN, rfl, h1, h2⟩ := (adj_vertexOf_iff hM w).1 hw
    obtain ⟨N', hN', rfl, h1', h2'⟩ := (adj_vertexOf_iff hM w').1 hw'
    obtain ⟨h3, h4⟩ := content_step hM hN h1 h2
    obtain ⟨h3', h4'⟩ := content_step hM hN' h1' h2'
    have h5 := levelFn_vertexOf hM
    have h6 := levelFn_vertexOf hN
    have h6' := levelFn_vertexOf hN'
    rw [level] at h5 h6 h6'
    have hc : matContent M + 1 ≤ matContent N := by omega
    have hc' : matContent M + 1 ≤ matContent N' := by omega
    have := isLattice_mulRight_std hN
    have := isLattice_mulRight_std hN'
    obtain ⟨K, hK, hKe⟩ := exists_matrix (mulRight N (stdLattice p) ⊔ mulRight N' (stdLattice p))
    have h7 : mulRight K (stdLattice p) < mulRight M (stdLattice p) := by
      rw [← hKe]
      refine lt_of_le_not_ge (sup_le h2.le h2'.le) fun hcon => ?_
      have h8 := hcon.trans (sup_le ((le_smul_std_iff hN _).2 hc) ((le_smul_std_iff hN' _).2 hc'))
      rw [le_smul_std_iff hM] at h8
      omega
    have h8 := index_lt hM hK h7
    have e1 := (index_le hK hN (hKe ▸ le_sup_left)).2.2 (by omega)
    have e2 := (index_le hK hN' (hKe ▸ le_sup_right)).2.2 (by omega)
    rw [vertexOf_eq_iff hN hN']
    exact ⟨1, one_ne_zero, by rw [one_smul, e1, e2]⟩

/-! ### The tree, its distances and its automorphisms -/

private theorem isTree_aux : (latticeGraph p).IsTree := ((isLevel_iff _).1 isLevel_levelFn).1

private theorem dist_rootVertex_vertexOf {M : Mat p} (hM : M.det ≠ 0) :
    ((latticeGraph p).dist (rootVertex p) (vertexOf M) : ℤ) =
      M.det.valuation - 2 * matContent M := by
  rw [← congrFun ((isLevel_iff _).1 isLevel_levelFn).2 (vertexOf M), levelFn_vertexOf hM, level]

private noncomputable def latticeMul (N : GL (Fin 2) ℚ_[p]) (Λ : PadicLattice p) : PadicLattice p :=
  ⟨mulRight N.1 Λ.1, by
    have := Λ.2
    obtain ⟨M, hM, h⟩ := exists_matrix Λ.1
    rw [h, mulRight_mulRight]
    refine isLattice_mulRight_std ?_
    rw [Matrix.det_mul]
    exact mul_ne_zero hM ((Matrix.isUnit_iff_isUnit_det _).1 N.isUnit).ne_zero⟩

private theorem det_GL_ne (N : GL (Fin 2) ℚ_[p]) : N.1.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 N.isUnit).ne_zero

private noncomputable def vertexMul (N : GL (Fin 2) ℚ_[p]) : LatticeVertex p → LatticeVertex p :=
  Quotient.map' (latticeMul N) (by
    rintro Λ Λ' ⟨c, hc, h⟩
    exact ⟨c, hc, by simp only [latticeMul, h, mulRight_smul]⟩)

private theorem vertexMul_mul (M N : GL (Fin 2) ℚ_[p]) (v : LatticeVertex p) :
    vertexMul N (vertexMul M v) = vertexMul (M * N) v := by
  induction v using Quotient.inductionOn with
  | h Λ =>
    refine congrArg (Quotient.mk (homothety p)) (Subtype.ext ?_)
    exact mulRight_mulRight _ _ _

private theorem vertexMul_one (v : LatticeVertex p) : vertexMul 1 v = v := by
  induction v using Quotient.inductionOn with
  | h Λ => exact congrArg (Quotient.mk (homothety p)) (Subtype.ext (mulRight_one _))

private theorem adj_vertexMul (N : GL (Fin 2) ℚ_[p]) {v w : LatticeVertex p}
    (h : (latticeGraph p).Adj v w) : (latticeGraph p).Adj (vertexMul N v) (vertexMul N w) := by
  obtain ⟨Λ, Λ', rfl, rfl, h1, h2⟩ := h
  refine ⟨latticeMul N Λ, latticeMul N Λ', rfl, rfl, ?_, ?_⟩
  · simp only [latticeMul]
    rw [← mulRight_smul, mulRight_lt_iff (det_GL_ne N)]
    exact h1
  · exact (mulRight_lt_iff (det_GL_ne N)).2 h2

/-- The action of `GL₂(ℚ_p)` on the tree by automorphisms, `[Λ] ↦ [Λ N]`. -/
noncomputable def translate (N : GL (Fin 2) ℚ_[p]) : latticeGraph p ≃g latticeGraph p where
  toFun := vertexMul N
  invFun := vertexMul N⁻¹
  left_inv v := by rw [vertexMul_mul, mul_inv_cancel, vertexMul_one]
  right_inv v := by rw [vertexMul_mul, inv_mul_cancel, vertexMul_one]
  map_rel_iff' {v w} := by
    refine ⟨fun h => ?_, adj_vertexMul N⟩
    have := adj_vertexMul N⁻¹ h
    simpa [vertexMul_mul, vertexMul_one] using this

private theorem dist_translate_le {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (e : G ≃g G)
    (v w : V) : G.dist (e v) (e w) ≤ G.dist v w := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v w
  rw [← hp, ← SimpleGraph.Walk.length_map e.toHom p]
  exact SimpleGraph.dist_le _

private theorem translate_aux (N : GL (Fin 2) ℚ_[p]) :
    (∀ M : Matrix (Fin 2) (Fin 2) ℚ_[p], M.det ≠ 0 →
      translate N (vertexOf M) = vertexOf (M * N.1)) ∧
    (∀ (M : GL (Fin 2) ℚ_[p]) (v : LatticeVertex p),
      translate N (translate M v) = translate (M * N) v) ∧
    ∀ v w : LatticeVertex p,
      (latticeGraph p).dist (translate N v) (translate N w) = (latticeGraph p).dist v w := by
  refine ⟨fun M hM => ?_, fun M v => vertexMul_mul M N v, fun v w => ?_⟩
  · have h : (M * N.1).det ≠ 0 := by
      rw [Matrix.det_mul]
      exact mul_ne_zero hM (det_GL_ne N)
    rw [vertexOf_eq hM, vertexOf_eq h]
    exact congrArg (Quotient.mk (homothety p)) (Subtype.ext (mulRight_mulRight _ _ _))
  · have hG := (isTree_aux (p := p)).connected
    apply le_antisymm (dist_translate_le hG (translate N) v w)
    have := dist_translate_le hG (translate N).symm (translate N v) (translate N w)
    simpa using this

variable (p) in
/-- **The tree of lattice classes.** The graph of homothety classes of lattices in `ℚ_p²` is a tree.
Every vertex is the class of `ℤ_p² M` for an invertible matrix `M`, and the distance between the
classes of `ℤ_p² M` and `ℤ_p² N` is `v_p(det U) - 2 c(U)`, where `U = N M⁻¹` and `c(U)` is the least
valuation of an entry of `U`. The automorphism attached to `N` in `GL₂(ℚ_p)` sends the class of
`ℤ_p² M` to the class of `ℤ_p² M N`; these automorphisms compose as a right action and preserve
distances. -/
theorem isTree_latticeGraph : (latticeGraph p).IsTree ∧
    (∀ v : LatticeVertex p, ∃ M : Matrix (Fin 2) (Fin 2) ℚ_[p], M.det ≠ 0 ∧ vertexOf M = v) ∧
    (∀ M N : Matrix (Fin 2) (Fin 2) ℚ_[p], M.det ≠ 0 → N.det ≠ 0 →
      ((latticeGraph p).dist (vertexOf M) (vertexOf N) : ℤ) =
        (N * M⁻¹).det.valuation - 2 * matContent (N * M⁻¹)) ∧
    ∀ N : GL (Fin 2) ℚ_[p],
      (∀ M : Matrix (Fin 2) (Fin 2) ℚ_[p], M.det ≠ 0 →
        translate N (vertexOf M) = vertexOf (M * N.1)) ∧
      (∀ (M : GL (Fin 2) ℚ_[p]) (v : LatticeVertex p),
        translate N (translate M v) = translate (M * N) v) ∧
      ∀ v w : LatticeVertex p,
        (latticeGraph p).dist (translate N v) (translate N w) = (latticeGraph p).dist v w := by
  refine ⟨isTree_aux, exists_vertexOf_eq, fun M N hM hN => ?_, translate_aux⟩
  obtain ⟨g, hg⟩ : ∃ g : GL (Fin 2) ℚ_[p], g.1 = M⁻¹ :=
    ⟨⟨M⁻¹, M, inv_mul_self' hM, mul_inv_self' hM⟩, rfl⟩
  obtain ⟨h1, -, h3⟩ := translate_aux g
  have hd : (N * M⁻¹).det ≠ 0 := by
    rw [← hg, Matrix.det_mul]
    exact mul_ne_zero hN (det_GL_ne g)
  rw [← h3, h1 M hM, h1 N hN, hg, mul_inv_self' hM]
  exact dist_rootVertex_vertexOf hd

end D5.S3.Arith.Lattices.PadicTree.LatticeTree
