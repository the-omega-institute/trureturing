/- GID: D5/S3/LinearAlgebra/Matrix/BinaryMinorDenominators
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Binary minor bounds clear the coordinates and objective of signed score systems. -/
module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Real.Basic
import D5.S3.Arith.AbsoluteValues.Heights.Hadamard
import Mathlib.Tactic

/-! Dimension bounds for denominators of signed integer linear systems. -/

namespace D5.S3.LinearAlgebra.Matrix.BinaryMinorDenominators

open _root_.Matrix Finset Set
open scoped _root_.Matrix Nat

@[expose] public def divisorLcm (N : ℕ) : ℕ :=
  (Finset.range N).lcm (fun i => i + 1)

public theorem divisor_lcm_pos (N : ℕ) : 0 < divisorLcm N := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (by simp)

public theorem dvd_divisor_lcm {d N : ℕ} (pos : 0 < d) (le : d ≤ N) :
    d ∣ divisorLcm N := by
  have mem : d - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have d' : d - 1 + 1 = d := by omega
  obtain ⟨multiple, eq⟩ := Finset.dvd_lcm (f := fun i : ℕ => i + 1) mem
  exact ⟨multiple, by simpa only [divisorLcm, d'] using eq⟩

@[expose] public def binaryMinorBound (d : ℕ) : ℕ :=
  Nat.sqrt ((d + 1) ^ (d + 1)) / 2 ^ d

public theorem binary_det_natAbs_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (binary : ∀ i j, A i j = 0 ∨ A i j = 1) :
    A.det.natAbs ≤ binaryMinorBound (Fintype.card n) := by
  classical
  let d := Fintype.card n
  let L : Matrix Unit n ℝ := fun _ _ => 1
  let C : Matrix n Unit ℝ := fun _ _ => 1
  let D : Matrix n n ℝ := fun i j => 1 - 2 * (A i j : ℝ)
  let H := Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) L C D
  have unit_entries (i j : Unit ⊕ n) : H i j * H i j = 1 := by
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simp [H]
    · change (1 : ℝ) * 1 = 1
      norm_num
    · change (1 : ℝ) * 1 = 1
      norm_num
    · change (1 - 2 * (A i j : ℝ)) * (1 - 2 * (A i j : ℝ)) = 1
      obtain h|h := binary i j <;> norm_num [h]
  have block_eq : D - C * L = (-2 : ℝ) • A.map (Int.castRingHom ℝ) := by
    ext i j
    change D i j - (C * L) i j = -2 * (A i j : ℝ)
    rw [Matrix.mul_apply]
    simp [D, C, L]
  have det_transform : H.det = (-2 : ℝ) ^ d * (A.det : ℝ) := by
    dsimp [H]
    rw [Matrix.det_fromBlocks_one₁₁, block_eq, Matrix.det_smul]
    have cast_eq : (A.det : ℝ) = (A.map (Int.castRingHom ℝ)).det :=
      (Int.castRingHom ℝ).map_det A
    rw [cast_eq]
  let e := (Fintype.equivFin (Unit ⊕ n)).symm
  let T := H.submatrix e e
  have det_gram : (T * Tᵀ).det = H.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, pow_two]
    change (H.submatrix e e).det * (H.submatrix e e).det = H.det * H.det
    rw [Matrix.det_submatrix_equiv_self]
  have row_norm (i : Fin (Fintype.card (Unit ⊕ n))) :
      T.row i ⬝ᵥ T.row i = (d + 1 : ℕ) := by
    simp only [Matrix.row, dotProduct]
    have terms (j : Fin (Fintype.card (Unit ⊕ n))) : T i j * T i j = 1 :=
      unit_entries (e i) (e j)
    simp [terms, d, Nat.add_comm]
  have gram_bound := Matrix.det_mul_transpose_self_le_prod T
  simp only [det_gram, row_norm, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_sum, Fintype.card_unit] at gram_bound
  have score : H.det ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ (d + 1) := by
    simpa only [d, Nat.add_comm] using gram_bound
  have magnitude : |H.det| = (2 : ℝ) ^ d * (A.det.natAbs : ℝ) := by
    rw [det_transform, abs_mul, abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have square : (2 ^ d * A.det.natAbs) ^ 2 ≤ (d + 1) ^ (d + 1) := by
    have castBound : ((2 : ℝ) ^ d * (A.det.natAbs : ℝ)) ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ (d + 1) := by
      rw [← magnitude, sq_abs]
      exact score
    exact_mod_cast castBound
  unfold binaryMinorBound
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [mul_comm]
  exact Nat.le_sqrt'.mpr square



@[expose] public def dimensionDenominatorBound (k : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup binaryMinorBound

private theorem minor_lcm_clears {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (b : m → ℤ) (x : n → ℝ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hAx : A.map (Int.castRingHom ℝ) *ᵥ x = fun i => (b i : ℝ))
    (hinj : Function.Injective (A.map (Int.castRingHom ℝ)).mulVec)
    {N : ℕ} (cap : ∀ B : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℤ,
      (∀ i j, B i j = 0 ∨ B i j = 1) → B.det.natAbs ≤ N) :
    ∃ z : n → ℤ, ∀ i, ((divisorLcm N : ℕ) : ℝ) * x i = z i := by
  classical
  let cst := Int.castRingHom ℝ
  let H := A.map cst
  have full : H.rank = Fintype.card n := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  have span_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range H.row)) = Fintype.card n :=
    H.rank_eq_finrank_span_row.symm.trans full
  obtain ⟨f, fromRows, _, independent⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range H.row)
  choose chooseRow chosen using fromRows
  let e : n ≃ Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range H.row))) :=
    Fintype.equivFinOfCardEq span_dim.symm
  let pick : n → m := chooseRow ∘ e
  let B : Matrix n n ℤ := A.submatrix pick id
  let c : n → ℤ := b ∘ pick
  have row_eq (i : n) : (B.map cst).row i = f (e i) := by
    exact chosen (e i)
  have li : LinearIndependent ℝ (B.map cst).row := by
    convert independent.comp e e.injective using 1
    funext i
    exact row_eq i
  have detR : (B.map cst).det ≠ 0 :=
    ((B.map cst).isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_row_iff_isUnit.mp li)).ne_zero
  have detZ : B.det ≠ 0 := by
    intro hz
    apply detR
    change (cst.mapMatrix B).det = 0
    rw [← cst.map_det, hz, map_zero]
  let reindex := (Fintype.equivFin n).symm
  have detCap : B.det.natAbs ≤ N := by
    simpa only [Matrix.det_submatrix_equiv_self] using
      cap (B.submatrix reindex reindex) (fun i j => binary (pick (reindex i)) (reindex j))
  have divides : B.det ∣ ((divisorLcm N : ℕ) : ℤ) := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_natCast] using dvd_divisor_lcm (Int.natAbs_pos.mpr detZ) detCap
  obtain ⟨scale, scale_eq⟩ := divides
  have scaled : ((divisorLcm N : ℕ) : ℝ) = (B.det : ℝ) * (scale : ℝ) := by
    exact_mod_cast scale_eq
  let z : n → ℤ := B.adjugate *ᵥ c
  have hB : cst.mapMatrix B *ᵥ x = cst ∘ c := by
    funext i
    exact congrFun hAx (pick i)
  have h : ((cst.mapMatrix B).adjugate * cst.mapMatrix B) *ᵥ x = cst ∘ z := by
    rw [← Matrix.mulVec_mulVec, hB, ← RingHom.map_adjugate]
    ext i
    exact (RingHom.map_mulVec cst B.adjugate c i).symm
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, ← RingHom.map_det] at h
  refine ⟨fun i => z i * scale, fun i => ?_⟩
  have coordinate : (B.det : ℝ) * x i = (z i : ℝ) := congrFun h i
  rw [scaled, Int.cast_mul, mul_right_comm, coordinate]


public theorem signed_score_rows_lcm_clears_of_bound {ι J : Type*} [Finite ι] [Fintype J]
    (A : Matrix ι J ℤ) (ref : ι)
    (sign : ∀ i j, A i j = 1 ∨ A i j = -1) (b : ι → ℤ)
    (parity : ∀ i, ∃ c : ℤ, b ref - b i = 2 * c)
    (x : J → ℝ) (objective : ℝ)
    (system : ∀ i, (∑ j, (A i j : ℝ) * x j) - objective = (b i : ℝ))
    (kernel : ∀ (v : J → ℝ) (s : ℝ), (∀ i, (∑ j, (A i j : ℝ) * v j) - s = 0) → v = 0)
    {N : ℕ} (cap : ∀ B : Matrix (Fin (Fintype.card J)) (Fin (Fintype.card J)) ℤ,
      (∀ i j, B i j = 0 ∨ B i j = 1) → B.det.natAbs ≤ N) :
    ∃ z : J → ℤ, (∀ j, (divisorLcm N : ℝ) * x j = z j) ∧
      ∃ t : ℤ, (divisorLcm N : ℝ) * objective = t := by
  classical
  letI := Fintype.ofFinite ι
  choose c hc using parity
  let B : Matrix ι J ℤ := fun i j => if A i j = A ref j then 0 else 1
  let cst := Int.castRingHom ℝ
  let flip (v : J → ℝ) : J → ℝ := fun j => (A ref j : ℝ) * v j
  have involution (v : J → ℝ) : flip (flip v) = v := by
    funext j
    obtain h|h := sign ref j <;> simp [flip, h]
  have identity (v : J → ℝ) (i : ι) :
      2 * ((B.map cst) *ᵥ flip v) i =
        (∑ j, (A ref j : ℝ) * v j) - ∑ j, (A i j : ℝ) * v j := by
    rw [← sum_sub_distrib, mulVec, dotProduct, mul_sum]
    apply sum_congr rfl
    intro j _
    change 2 * (((B i j : ℤ) : ℝ) * ((A ref j : ℝ) * v j)) =
      (A ref j : ℝ) * v j - (A i j : ℝ) * v j
    obtain left|left := sign i j <;> obtain right|right := sign ref j <;>
      simp [B, left, right] <;> ring
  have faithful : Function.Injective (B.map cst).mulVec := by
    intro u v eq
    let diff := flip (u - v)
    let s := ∑ j, (A ref j : ℝ) * diff j
    have zero : (B.map cst) *ᵥ flip diff = 0 := by
      change (B.map cst) *ᵥ flip (flip (u - v)) = 0
      rw [involution, mulVec_sub, eq, sub_self]
    have eliminated := kernel diff s (fun i => by
      have h := identity diff i
      rw [zero] at h
      change 2 * 0 = s - ∑ j, (A i j : ℝ) * diff j at h
      linarith)
    have flip_zero : flip 0 = 0 := by ext j; simp [flip]
    have unchanged := involution (u - v)
    change flip diff = u - v at unchanged
    rw [eliminated, flip_zero] at unchanged
    exact sub_eq_zero.mp unchanged.symm
  have represented : (B.map cst) *ᵥ flip x = fun i => (c i : ℝ) := by
    funext i
    have h := identity x i
    have rhs : (b ref : ℝ) - (b i : ℝ) = 2 * (c i : ℝ) := by exact_mod_cast hc i
    linarith only [h, system ref, system i, rhs]
  obtain ⟨w, units⟩ := minor_lcm_clears B c (flip x)
    (fun i j => by by_cases same : A i j = A ref j <;> simp [B, same])
    represented faithful cap
  let Q := divisorLcm N
  let z (j : J) := A ref j * w j
  have zx (j : J) : (Q : ℝ) * x j = z j := by
    change (Q : ℝ) * x j = ((A ref j * w j : ℤ) : ℝ)
    rw [Int.cast_mul, ← units j]
    change (Q : ℝ) * x j = (A ref j : ℝ) * ((Q : ℝ) * ((A ref j : ℝ) * x j))
    obtain hj|hj := sign ref j <;> simp [hj]
  refine ⟨z, zx, (∑ j, A ref j * z j) - (Q : ℤ) * b ref, ?_⟩
  push_cast
  simp_rw [← zx, mul_left_comm (A ref _ : ℝ) (Q : ℝ)]
  rw [← mul_sum, ← mul_sub, ← system ref]
  ring

public theorem signed_score_rows_lcm_clears {ι J : Type*} [Finite ι] [Fintype J]
    (A : Matrix ι J ℤ) (ref : ι)
    (sign : ∀ i j, A i j = 1 ∨ A i j = -1) (b : ι → ℤ)
    (parity : ∀ i, ∃ c : ℤ, b ref - b i = 2 * c)
    (x : J → ℝ) (objective : ℝ)
    (system : ∀ i, (∑ j, (A i j : ℝ) * x j) - objective = (b i : ℝ))
    (kernel : ∀ (v : J → ℝ) (s : ℝ), (∀ i, (∑ j, (A i j : ℝ) * v j) - s = 0) → v = 0) :
    ∃ z : J → ℤ, (∀ j, (divisorLcm (binaryMinorBound (Fintype.card J)) : ℝ) * x j = z j) ∧
      ∃ t : ℤ, (divisorLcm (binaryMinorBound (Fintype.card J)) : ℝ) * objective = t :=
  signed_score_rows_lcm_clears_of_bound A ref sign b parity x objective system kernel
    (fun B binary => by simpa only [Fintype.card_fin] using binary_det_natAbs_le B binary)

end D5.S3.LinearAlgebra.Matrix.BinaryMinorDenominators
