/- GID: D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQutritPositivity
   generality: I
   mirror-B: D5/B/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQutritPositivity
   mirror-E: none(waiver:kernel-checked-inner-product-proof)
   anchors: []
   utility: none
   digest: The compressed skew trace representer and a rank-three attainer give the sharp negative qutrit cutoff. -/

import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FinCases

/-! # Sharp negative qutrit-amplified positivity -/

open Matrix
open scoped BigOperators ComplexOrder

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli

noncomputable def negativeQutritSlope : ℝ := 1 + Real.sqrt 2 / 2
noncomputable def negativeQutritCutoff : ℝ := (2 - Real.sqrt 2) / 4

namespace NegativeQutrit

/-- The rank-three weighted trace coefficient, with `gSq = |g|²`. -/
private noncomputable def traceInverse (slope τ gSq : ℝ) : ℝ :=
  (3 - τ) / slope + gSq / (slope * (slope - 1 + τ / 2))

/-- The trace coefficient at `τ = 1` and `|vᵀv|² = 0`. -/
private noncomputable def traceInverseEndpoint (slope : ℝ) : ℝ :=
  1 / (slope - 1 / 2) + 1 / slope

private theorem traceInverse_pos {slope τ gSq : ℝ} (hslope : 1 < slope) (hτ₀ : 0 ≤ τ)
    (hτ₁ : τ ≤ 1) (hg : 0 ≤ gSq) : 0 < traceInverse slope τ gSq := by
  have hslope₀ : 0 < slope := by linarith
  have hden : 0 < slope - 1 + τ / 2 := by linarith
  exact add_pos_of_pos_of_nonneg (div_pos (by linarith) hslope₀)
    (div_nonneg hg (mul_pos hslope₀ hden).le)

/-- Here `transposeSq = |vᵀv|²`. The gap factors over the reals. -/
private theorem traceInverse_bound_gap {slope τ gSq transposeSq : ℝ}
    (hslope : 1 < slope) (hτ : 0 ≤ τ) (hg : gSq = (τ ^ 2 - transposeSq) / 2) :
    traceInverseEndpoint slope + (1 - τ) / slope - traceInverse slope τ gSq =
      ((1 - τ) * ((slope - 1) * (1 + τ) + τ / 2) + transposeSq * (slope - 1 + 1 / 2)) /
        (2 * slope * (slope - 1 + τ / 2) * (slope - 1 + 1 / 2)) := by
  have hslope₀ : 0 < slope := by linarith
  have hden : 0 < slope - 1 + τ / 2 := by linarith
  have hend : 0 < slope - 1 + 1 / 2 := by linarith
  have heq : slope - 1 / 2 = slope - 1 + 1 / 2 := by ring
  rw [traceInverseEndpoint, traceInverse, hg, heq]
  field_simp [hslope₀.ne', hden.ne', hend.ne']
  ring

private theorem traceInverse_closed_bound {slope τ gSq transposeSq : ℝ}
    (hslope : 1 < slope) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (htranspose : 0 ≤ transposeSq) (hg : gSq = (τ ^ 2 - transposeSq) / 2) :
    traceInverse slope τ gSq ≤ traceInverseEndpoint slope + (1 - τ) / slope := by
  have hslope₀ : 0 < slope := by linarith
  have hden : 0 < slope - 1 + τ / 2 := by linarith
  have hend : 0 < slope - 1 + 1 / 2 := by linarith
  have hshift : 0 ≤ slope - 1 := by linarith
  apply sub_nonneg.mp
  rw [traceInverse_bound_gap hslope hτ₀ hg]
  positivity

/-- The coefficient from completing the scalar trace square. -/
private noncomputable def traceGain (h : ℝ) : ℝ := h / (2 * (h + 2))

private theorem traceGain_sub_le {x y δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hδ : 0 ≤ δ) (hdiff : x ≤ y + δ) : traceGain x - traceGain y ≤ δ / 4 := by
  have hx₂ : 0 < x + 2 := by positivity
  have hy₂ : 0 < y + 2 := by positivity
  have heq : traceGain x - traceGain y = (x - y) / ((x + 2) * (y + 2)) := by
    unfold traceGain
    field_simp [hx₂.ne', hy₂.ne']
    ring
  rw [heq, div_le_iff₀ (mul_pos hx₂ hy₂)]
  have hfour : 4 ≤ (x + 2) * (y + 2) := by nlinarith [mul_nonneg hx hy]
  calc
    x - y ≤ δ / 4 * 4 := by linarith
    _ ≤ δ / 4 * ((x + 2) * (y + 2)) := mul_le_mul_of_nonneg_left hfour (by positivity)

private theorem sqrtTwo_sq : (Real.sqrt 2) ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private theorem one_lt_rankThreeSlope : 1 < negativeQutritSlope := by
  unfold negativeQutritSlope
  have hroot := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  linarith

private theorem traceInverseEndpoint_rankThreeSlope :
    traceInverseEndpoint negativeQutritSlope = Real.sqrt 2 := by
  have hslope := one_lt_rankThreeSlope
  have hfirst : 1 / (negativeQutritSlope - 1 / 2) = 2 * (Real.sqrt 2 - 1) := by
    apply (div_eq_iff (show negativeQutritSlope - 1 / 2 ≠ 0 by linarith)).2
    unfold negativeQutritSlope
    nlinarith only [sqrtTwo_sq]
  have hsecond : 1 / negativeQutritSlope = 2 - Real.sqrt 2 := by
    apply (div_eq_iff (show negativeQutritSlope ≠ 0 by linarith)).2
    unfold negativeQutritSlope
    nlinarith only [sqrtTwo_sq]
  rw [traceInverseEndpoint, hfirst, hsecond]
  ring

private theorem rankThree_traceInverse_closed_bound {τ gSq transposeSq : ℝ}
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (htranspose : 0 ≤ transposeSq) (hg : gSq = (τ ^ 2 - transposeSq) / 2) :
    traceInverse negativeQutritSlope τ gSq ≤ Real.sqrt 2 + (1 - τ) / negativeQutritSlope := by
  rw [← traceInverseEndpoint_rankThreeSlope]
  exact traceInverse_closed_bound one_lt_rankThreeSlope hτ₀ hτ₁ htranspose hg

private theorem rankThreeSlope_fixedPoint : 3 / 2 + traceGain (Real.sqrt 2) = negativeQutritSlope := by
  have heq : traceGain (Real.sqrt 2) = (Real.sqrt 2 - 1) / 2 := by
    unfold traceGain
    apply (div_eq_iff (by positivity)).2
    nlinarith only [sqrtTwo_sq]
  rw [heq, negativeQutritSlope]
  ring

private theorem weighted_pair {aSq zSq c q : ℝ} (ha : 0 ≤ aSq) (hz : 0 ≤ zSq)
    (hq : 0 < q) (hc : c ^ 2 ≤ aSq * zSq) :
    c ≤ q * zSq + aSq / (4 * q) := by
  let left := q * zSq
  let right := aSq / (4 * q)
  have hleft : 0 ≤ left := mul_nonneg hq.le hz
  have hright : 0 ≤ right := div_nonneg ha (by positivity)
  have hprod : 4 * left * right = aSq * zSq := by
    dsimp [left, right]
    field_simp
  change c ≤ left + right
  by_contra! h
  have hsum : 0 < c + (left + right) := by linarith
  nlinarith only [hc, hprod, sq_nonneg (left - right), mul_pos (sub_pos.mpr h) hsum]

/-- The real scalar sector deficit with its explicit `1 - τ` slack.
The inputs `aSq` and `zSq` encode squared magnitudes, `c` the mixed trace term,
and `s` the squared skew projection. -/
private theorem rankThree_trace_deficit {τ gSq transposeSq aSq zSq c n m s : ℝ}
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hg : gSq = (τ ^ 2 - transposeSq) / 2) (hg₀ : 0 ≤ gSq)
    (htranspose : 0 ≤ transposeSq) (hn : 0 ≤ n) (ha : 0 ≤ aSq) (hz : 0 ≤ zSq)
    (hsupport : aSq ≤ τ * n) (hpair : c ^ 2 ≤ aSq * zSq)
    (htrace : zSq / traceInverse negativeQutritSlope τ gSq ≤ negativeQutritSlope * m - s) :
    (1 - τ) * (negativeQutritSlope - τ / (4 * negativeQutritSlope)) * n ≤
      negativeQutritSlope * (n + m) - (3 / 2 * aSq + c - zSq / 2 + s) := by
  let h := traceInverse negativeQutritSlope τ gSq
  let q := 1 / 2 + 1 / h
  let k := 3 / 2 + traceGain h
  have hslope : 0 < negativeQutritSlope := lt_trans (by norm_num) one_lt_rankThreeSlope
  have hh : 0 < h := traceInverse_pos one_lt_rankThreeSlope hτ₀ hτ₁ hg₀
  have hq : 0 < q := by dsimp [q]; positivity
  have hk : 0 ≤ k := by dsimp [k, traceGain]; positivity
  have hδ : 0 ≤ (1 - τ) / negativeQutritSlope := by positivity
  have hcap : h ≤ Real.sqrt 2 + (1 - τ) / negativeQutritSlope :=
    rankThree_traceInverse_closed_bound hτ₀ hτ₁ htranspose hg
  have hGain := traceGain_sub_le hh.le (Real.sqrt_nonneg 2) hδ hcap
  have hkcap : k ≤ negativeQutritSlope + (1 - τ) / (4 * negativeQutritSlope) := by
    rw [show (1 - τ) / (4 * negativeQutritSlope) = ((1 - τ) / negativeQutritSlope) / 4 by ring]
    dsimp [k]
    linarith only [hGain, rankThreeSlope_fixedPoint]
  have hSinglet :
      k * aSq ≤ (negativeQutritSlope - (1 - τ) *
        (negativeQutritSlope - τ / (4 * negativeQutritSlope))) * n := by
    calc
      k * aSq ≤ k * (τ * n) := mul_le_mul_of_nonneg_left hsupport hk
      _ ≤ (negativeQutritSlope + (1 - τ) / (4 * negativeQutritSlope)) * (τ * n) :=
        mul_le_mul_of_nonneg_right hkcap (mul_nonneg hτ₀ hn)
      _ = _ := by ring
  have hInv : 1 / (4 * q) = traceGain h := by
    have hh₂ : 0 < h + 2 := by positivity
    rw [traceGain, div_eq_div_iff (show 4 * q ≠ 0 by positivity)
      (show 2 * (h + 2) ≠ 0 by positivity)]
    dsimp [q]
    field_simp [hh.ne']
    ring
  have hcross := weighted_pair ha hz hq hpair
  rw [← one_div_mul_eq_div, hInv] at hcross
  change zSq / h ≤ negativeQutritSlope * m - s at htrace
  have hqz : q * zSq = zSq / 2 + zSq / h := by dsimp [q]; ring
  rw [hqz] at hcross
  calc
    _ = negativeQutritSlope * n - (negativeQutritSlope - (1 - τ) *
          (negativeQutritSlope - τ / (4 * negativeQutritSlope))) * n := by ring
    _ ≤ negativeQutritSlope * n - k * aSq := sub_le_sub_left hSinglet _
    _ ≤ _ := by
      dsimp [k]
      rw [add_mul, mul_add]
      linarith only [hcross, htrace]

private theorem rankThree_scalar_bound {τ gSq transposeSq aSq zSq c n m s : ℝ}
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hg : gSq = (τ ^ 2 - transposeSq) / 2) (hg₀ : 0 ≤ gSq)
    (htranspose : 0 ≤ transposeSq) (hn : 0 ≤ n) (ha : 0 ≤ aSq) (hz : 0 ≤ zSq)
    (hsupport : aSq ≤ τ * n) (hpair : c ^ 2 ≤ aSq * zSq)
    (htrace : zSq / traceInverse negativeQutritSlope τ gSq ≤ negativeQutritSlope * m - s) :
    3 / 2 * aSq + c - zSq / 2 + s ≤ negativeQutritSlope * (n + m) := by
  have hslope := one_lt_rankThreeSlope
  have hden : 0 < 4 * negativeQutritSlope := by positivity
  have hquarter : τ / (4 * negativeQutritSlope) ≤ 1 / 4 := by
    apply (div_le_iff₀ hden).2
    linarith
  have hslack : 0 ≤ (1 - τ) * (negativeQutritSlope - τ / (4 * negativeQutritSlope)) * n :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hτ₁) (by linarith)) hn
  exact sub_nonneg.mp (hslack.trans (rankThree_trace_deficit hτ₀ hτ₁ hg hg₀ htranspose
    hn ha hz hsupport hpair htrace))

private theorem rankThreeCutoff_mul : negativeQutritCutoff * (4 * negativeQutritSlope) = 1 := by
  unfold negativeQutritCutoff negativeQutritSlope
  nlinarith only [sqrtTwo_sq]

private theorem rankThree_floor_factor (u : ℝ) :
    (1 - 4 * u * negativeQutritSlope) / 16 = (negativeQutritCutoff - u) * (negativeQutritSlope / 4) := by
  have hmul := rankThreeCutoff_mul
  linarith only [hmul]

private theorem rankThree_floor_nonneg_iff (u : ℝ) :
    0 ≤ (1 - 4 * u * negativeQutritSlope) / 16 ↔ u ≤ negativeQutritCutoff := by
  have hslope := one_lt_rankThreeSlope
  rw [rankThree_floor_factor, mul_nonneg_iff_of_pos_right (by positivity), sub_nonneg]

end NegativeQutrit
end D5.S3.Quantum.QuantumChannels.CyclicPauli

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli.NegativeQutrit

/-- Hermitian outer product. -/
private noncomputable def outer {n : Type*} (v : n → ℂ) : Matrix n n ℂ :=
  vecMulVec v (star v)

/-- The triplet projector, with the singlet at site zero. -/
private def T : Matrix Site Site ℂ :=
  diagonal ![0, 1, 1, 1]

/-- The orthogonal projector onto the complement of a unit vector q. -/
private noncomputable def P (q : Site → ℂ) : Matrix Site Site ℂ :=
  1 - outer q

/-- The representer of the trace on triplet rows with right support P. -/
private noncomputable def H (q : Site → ℂ) : Matrix Site Site ℂ :=
  T * P q

private def v (q : Site → ℂ) (i : Fin 3) : ℂ :=
  q i.succ

private noncomputable def τ (q : Site → ℂ) : ℝ :=
  ∑ i, Complex.normSq (v q i)

private noncomputable def α (q : Site → ℂ) : ℂ :=
  1 - (τ q : ℂ) / 2

/-- Frobenius pairing, conjugate-linear in its first argument. -/
private noncomputable def frobPair (A B : Matrix Site Site ℂ) : ℂ :=
  trace (Aᴴ * B)

private theorem T_star : Tᴴ = T := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [T, diagonal_apply]

private theorem T_idem : T * T = T := by
  rw [T, diagonal_mul_diagonal]
  congr
  funext i
  fin_cases i <;> norm_num

private theorem P_star (q : Site → ℂ) : (P q)ᴴ = P q := by
  simp [P, outer, conjTranspose_vecMulVec]

private theorem P_idem (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1) : P q * P q = P q := by
  have hd : outer q * outer q = outer q := by
    simp [outer, vecMulVec_mul_vecMulVec, hq]
  simp only [P, sub_mul, mul_sub, one_mul, mul_one, hd, sub_self, sub_zero]

private theorem frobPair_right (A B R : Matrix Site Site ℂ) (hR : Rᴴ = R) :
    frobPair (A * R) B = frobPair A (B * R) := by
  rw [frobPair, frobPair, conjTranspose_mul, hR, mul_assoc, trace_mul_comm R, mul_assoc]

/-- Orthogonal projection onto the matrices with triplet rows and right support P. -/
private noncomputable def supportProject (q : Site → ℂ) (A : Matrix Site Site ℂ) :
    Matrix Site Site ℂ :=
  T * A * P q

private theorem supportProject_fixed_iff (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1)
    (A : Matrix Site Site ℂ) : supportProject q A = A ↔ T * A = A ∧ A * P q = A := by
  constructor
  · intro h
    constructor
    · calc
        T * A = T * supportProject q A := by rw [h]
        _ = A := by rw [supportProject, ← mul_assoc T, ← mul_assoc T, T_idem, ← supportProject, h]
    · calc
        A * P q = supportProject q A * P q := by rw [h]
        _ = A := by rw [supportProject, mul_assoc, P_idem q hq, ← supportProject, h]
  · rintro ⟨hTA, hAP⟩
    rw [supportProject, hTA, hAP]

private theorem supportProject_idem (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1)
    (A : Matrix Site Site ℂ) : supportProject q (supportProject q A) = supportProject q A := by
  rw [supportProject_fixed_iff q hq, supportProject]
  constructor
  · rw [← mul_assoc T, ← mul_assoc T, T_idem]
  · rw [mul_assoc, P_idem q hq]

private theorem H_left (q : Site → ℂ) : T * H q = H q := by
  rw [H, ← mul_assoc, T_idem]

private theorem H_right (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1) : H q * P q = H q := by
  rw [H, mul_assoc, P_idem q hq]

private theorem H_pair (q : Site → ℂ) (C : Matrix Site Site ℂ)
    (hTC : T * C = C) (hCP : C * P q = C) : frobPair (H q) C = trace C := by
  rw [H, frobPair_right _ _ _ (P_star q), hCP, frobPair, T_star, hTC]

private theorem trace_H (q : Site → ℂ) : trace (H q) = 3 - (τ q : ℂ) := by
  simp [H, T, P, outer, τ, v, trace, Fin.sum_univ_four, Fin.sum_univ_three,
    diagonal_mul, vecMulVec_apply, Pi.star_apply, ← Complex.mul_conj]
  ring

private theorem H_pair_self (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1) :
    frobPair (H q) (H q) = 3 - (τ q : ℂ) := by
  rw [H_pair q _ (H_left q) (H_right q hq), trace_H]

private def axialLeft : Fin 3 → Site := ![2, 3, 1]
private def axialRight : Fin 3 → Site := ![3, 1, 2]

private def axial (i : Fin 3) : Matrix Site Site ℂ :=
  single (axialLeft i) (axialRight i) 1 - single (axialRight i) (axialLeft i) 1

/-- Real normalization of the skew basis, embedded in ℂ. -/
private noncomputable def scale : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private theorem scale_star : star scale = scale := by
  simp [scale]

private theorem scale_mul_scale : scale * scale = 2⁻¹ := by
  rw [scale, ← mul_inv]
  congr 1
  exact_mod_cast (show Real.sqrt 2 * Real.sqrt 2 = 2 by
    rw [Real.mul_self_sqrt (by norm_num)])

/-- Orthonormal skew basis in axial order (23, 31, 12). -/
private noncomputable def X (i : Fin 3) : Matrix Site Site ℂ :=
  scale • axial i

/-- Matrix whose columns are the vectorizations of the projected skew basis. -/
private noncomputable def J (q : Site → ℂ) : Matrix ChoiIndex (Fin 3) ℂ :=
  fun p i => (X i * P q).vec p

private theorem J_star_apply (q : Site → ℂ) (C : Matrix Site Site ℂ) (i : Fin 3) :
    ((J q)ᴴ *ᵥ C.vec) i = frobPair (X i * P q) C := by
  rw [frobPair, ← star_vec_dotProduct_vec]
  rfl

private theorem X_pair (C : Matrix Site Site ℂ) (i : Fin 3) :
    frobPair (X i) C =
      scale * (C (axialLeft i) (axialRight i) - C (axialRight i) (axialLeft i)) := by
  fin_cases i <;>
    norm_num [frobPair, X, conjTranspose_smul, scale_star, smul_mul, trace_smul,
      axial, axialLeft, axialRight, trace, mul_apply, single_apply, Fin.sum_univ_four] <;> ring

private theorem J_star_supported (q : Site → ℂ) (C : Matrix Site Site ℂ)
    (hCP : C * P q = C) (i : Fin 3) :
    ((J q)ᴴ *ᵥ C.vec) i =
      scale * (C (axialLeft i) (axialRight i) - C (axialRight i) (axialLeft i)) := by
  rw [J_star_apply, frobPair_right _ _ _ (P_star q), hCP, X_pair]

private theorem axial_gram (q : Site → ℂ) (i j : Fin 3) :
    trace ((axial i)ᴴ * (axial j * P q)) =
      (2 - (τ q : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j +
        v q i * star (v q j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [axial, axialLeft, axialRight, trace, mul_apply, single_apply, Fin.sum_univ_four,
      P, outer, vecMulVec_apply, Pi.star_apply, v, τ, Fin.sum_univ_three, Matrix.one_apply,
      ← Complex.mul_conj] <;> ring

/-- The compressed Gram operator in axial order. -/
private theorem gram_rank_one (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1) :
    (J q)ᴴ * J q = α q • 1 + (2 : ℂ)⁻¹ • outer (v q) := by
  ext i j
  change ((J q)ᴴ *ᵥ (X j * P q).vec) i = _
  rw [J_star_apply, frobPair_right _ _ _ (P_star q), mul_assoc, P_idem q hq,
    frobPair]
  simp only [X, conjTranspose_smul, scale_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    scale_mul_scale, trace_smul, axial_gram, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, outer, vecMulVec_apply, Pi.star_apply, α]
  ring

/-- Coordinates of the trace representer against the compressed skew basis. -/
private noncomputable def g (q : Site → ℂ) : Fin 3 → ℂ :=
  (J q)ᴴ *ᵥ (H q).vec

private theorem g_apply (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1) (i : Fin 3) :
    g q i = scale * (star (q (axialLeft i)) * q (axialRight i) -
      q (axialLeft i) * star (q (axialRight i))) := by
  rw [g, J_star_supported q _ (H_right q hq)]
  fin_cases i <;> norm_num [H, T, P, outer, axialLeft, axialRight, diagonal_mul,
    vecMulVec_apply, Pi.star_apply, Matrix.one_apply] <;> (left; ring)

private theorem g_axial (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1) :
    g q = ![
      scale * (star (v q 1) * v q 2 - v q 1 * star (v q 2)),
      scale * (star (v q 2) * v q 0 - v q 2 * star (v q 0)),
      scale * (star (v q 0) * v q 1 - v q 0 * star (v q 1))] := by
  funext i
  rw [g_apply q hq]
  fin_cases i <;> rfl

private theorem g_ortho (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1) :
    star (v q) ⬝ᵥ g q = 0 := by
  rw [g_axial q hq]
  simp [dotProduct, Fin.sum_univ_three]
  ring

private theorem gram_g (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1) :
    ((J q)ᴴ * J q) *ᵥ g q = α q • g q := by
  rw [gram_rank_one q hq, add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec,
    outer, vecMulVec_mulVec, g_ortho q hq]
  simp

private theorem normSq_scale : Complex.normSq scale = 1 / 2 := by
  have h : (Complex.normSq scale : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.mul_conj, ← Complex.star_def, scale_star, scale_mul_scale]
    norm_num
  exact_mod_cast h

/-- The invariant size of the skew trace coupling. The dot product v ⬝ᵥ v is bilinear. -/
private theorem g_sq (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1) :
    ∑ i, Complex.normSq (g q i) =
      ((τ q)^2 - Complex.normSq (v q ⬝ᵥ v q)) / 2 := by
  rw [g_axial q hq, Fin.sum_univ_three]
  change Complex.normSq (scale * (star (v q 1) * v q 2 - v q 1 * star (v q 2))) +
    Complex.normSq (scale * (star (v q 2) * v q 0 - v q 2 * star (v q 0))) +
    Complex.normSq (scale * (star (v q 0) * v q 1 - v q 0 * star (v q 1))) = _
  simp only [Complex.normSq_mul, normSq_scale]
  simp [dotProduct, τ, Fin.sum_univ_three, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem J_star_skewSq (q : Site → ℂ) (C : Matrix Site Site ℂ) (hCP : C * P q = C) :
    ∑ i, Complex.normSq (((J q)ᴴ *ᵥ C.vec) i) = tripletSkewSq C / 2 := by
  simp only [J_star_supported q C hCP, Fin.sum_univ_three]
  change Complex.normSq (scale * (C 2 3 - C 3 2)) +
    Complex.normSq (scale * (C 3 1 - C 1 3)) +
    Complex.normSq (scale * (C 1 2 - C 2 1)) = _
  rw [show C 3 1 - C 1 3 = -(C 1 3 - C 3 1) by ring]
  simp only [Complex.normSq_mul, Complex.normSq_neg, normSq_scale, tripletSkewSq]
  ring

private theorem unit_split (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1) :
    Complex.normSq (q 0) + τ q = 1 := by
  have h := congrArg Complex.re hq
  have hterm (z : ℂ) : (star z * z).re = Complex.normSq z := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  simp only [dotProduct, Fin.sum_univ_four, Pi.star_apply, Complex.add_re, hterm,
    Complex.one_re] at h
  simpa [τ, v, Fin.sum_univ_three, add_assoc] using h

private theorem P_singlet (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1) : P q 0 0 = (τ q : ℂ) := by
  simp only [P, Matrix.sub_apply, Matrix.one_apply_eq, outer, vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.mul_conj]
  have h : 1 - Complex.normSq (q 0) = τ q := by linarith [unit_split q hq]
  exact_mod_cast h

private theorem τ_bounds (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1) : 0 ≤ τ q ∧ τ q ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _, ?_⟩
  linarith [unit_split q hq, Complex.normSq_nonneg (q 0)]

end D5.S3.Quantum.QuantumChannels.CyclicPauli.NegativeQutrit

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli.NegativeQutrit

private noncomputable def vecSq {n : Type*} [Fintype n] (x : n → ℂ) : ℝ :=
  ∑ i, Complex.normSq (x i)

private theorem vecSq_nonneg {n : Type*} [Fintype n] (x : n → ℂ) : 0 ≤ vecSq x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem vecSq_pos {n : Type*} [Fintype n] {x : n → ℂ} (hx : x ≠ 0) :
    0 < vecSq x := by
  refine lt_of_le_of_ne (vecSq_nonneg x) (Ne.symm ?_)
  intro h
  apply hx
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Complex.normSq_nonneg (x j))).mp h i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp hi

private theorem dot_self {n : Type*} [Fintype n] (x : n → ℂ) :
    star x ⬝ᵥ x = (vecSq x : ℂ) := by
  simp only [dotProduct, Pi.star_apply, vecSq, Complex.ofReal_sum, Complex.star_def,
    Complex.normSq_eq_conj_mul_self]

private theorem vecSq_vec (A : Matrix Site Site ℂ) : vecSq A.vec = frobSq A := by
  simp only [vecSq, Matrix.vec, frobSq, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem dot_adjoint {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ)
    (x : n → ℂ) (y : m → ℂ) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
  rw [star_mulVec, dotProduct_mulVec]

private theorem dot_cs {n : Type*} [Fintype n] (x y : n → ℂ) :
    Complex.normSq (star x ⬝ᵥ y) ≤ vecSq x * vecSq y := by
  simp only [dotProduct, vecSq, Complex.normSq_eq_norm_sq]
  calc
    _ ≤ (∑ i, ‖star x i * y i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simp only [Pi.star_apply, norm_mul, norm_star]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)

private theorem J_contracts (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1) (x : Fin 3 → ℂ) :
    vecSq (J q *ᵥ x) ≤ vecSq x := by
  have hdot : (vecSq (J q *ᵥ x) : ℂ) =
      (α q) * (vecSq x : ℂ) + (2 : ℂ)⁻¹ * (Complex.normSq (star (v q) ⬝ᵥ x) : ℂ) := by
    rw [← dot_self, dot_adjoint, mulVec_mulVec, gram_rank_one q hq, add_mulVec,
      smul_mulVec, smul_mulVec, one_mulVec, outer, vecMulVec_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dot_self,
      star_dotProduct x (v q)]
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul,
      Complex.star_def, Complex.normSq_eq_conj_mul_self]
  have hreal : vecSq (J q *ᵥ x) =
      (1 - τ q / 2) * vecSq x + 1 / 2 * Complex.normSq (star (v q) ⬝ᵥ x) := by
    have hre := congrArg Complex.re hdot
    simpa [α, Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re] using hre
  rw [hreal]
  have hcs := dot_cs (v q) x
  change Complex.normSq (star (v q) ⬝ᵥ x) ≤ τ q * vecSq x at hcs
  linarith only [hcs]

private theorem J_adjoint_contracts (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1)
    (x : ChoiIndex → ℂ) : vecSq ((J q)ᴴ *ᵥ x) ≤ vecSq x := by
  let y := (J q)ᴴ *ᵥ x
  change vecSq y ≤ vecSq x
  have hdot : star (J q *ᵥ y) ⬝ᵥ x = (vecSq y : ℂ) := by
    rw [dot_adjoint]
    exact dot_self y
  have hcs := dot_cs (J q *ᵥ y) x
  rw [hdot, Complex.normSq_ofReal] at hcs
  have hmul := hcs.trans
    (mul_le_mul_of_nonneg_right (J_contracts q hq y) (vecSq_nonneg x))
  by_contra! h
  exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left h
    (lt_of_le_of_lt (vecSq_nonneg x) h))

/-- The positive weight for the joint triplet trace and skew estimate. -/
private noncomputable def traceWeight (q : Site → ℂ) (slope : ℝ) : Matrix ChoiIndex ChoiIndex ℂ :=
  (slope : ℂ) • 1 - J q * (J q)ᴴ

private theorem traceWeight_form (q : Site → ℂ) (slope : ℝ) (x : ChoiIndex → ℂ) :
    star x ⬝ᵥ (traceWeight q slope *ᵥ x) =
      ((slope * vecSq x - vecSq ((J q)ᴴ *ᵥ x) : ℝ) : ℂ) := by
  have hadj : star x ⬝ᵥ (J q *ᵥ ((J q)ᴴ *ᵥ x)) = (vecSq ((J q)ᴴ *ᵥ x) : ℂ) := by
    simpa only [conjTranspose_conjTranspose, dot_self] using
      (dot_adjoint (J q)ᴴ x ((J q)ᴴ *ᵥ x)).symm
  rw [traceWeight, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    dot_self, ← mulVec_mulVec, hadj, smul_eq_mul]
  push_cast
  rfl

private theorem traceWeight_posDef (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1)
    (slope : ℝ) (hslope : 1 < slope) : (traceWeight q slope).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · unfold traceWeight IsHermitian
    simp [conjTranspose_mul]
  · rw [traceWeight_form, ← Complex.ofReal_zero, Complex.real_lt_real]
    have hlt := mul_lt_mul_of_pos_right hslope (vecSq_pos hx)
    linarith only [J_adjoint_contracts q hq x, hlt]

/-- The explicit solution of the weighted trace representer equation. -/
private noncomputable def traceRepresenter (q : Site → ℂ) (slope : ℝ) : ChoiIndex → ℂ :=
  (slope : ℂ)⁻¹ • ((H q).vec + ((slope : ℂ) - α q)⁻¹ • (J q *ᵥ g q))

private theorem trace_denoms (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1)
    (slope : ℝ) (hslope : 1 < slope) :
    (slope : ℂ) ≠ 0 ∧ (slope : ℂ) - α q ≠ 0 := by
  have h₁ : slope ≠ 0 := by linarith
  have h₂ : slope - 1 + τ q / 2 ≠ 0 := by linarith [(τ_bounds q hq).1]
  refine ⟨by exact_mod_cast h₁, ?_⟩
  rw [show (slope : ℂ) - α q = ((slope - 1 + τ q / 2 : ℝ) : ℂ) by
    simp only [α]; push_cast; ring]
  exact_mod_cast h₂

private theorem traceWeight_mul_representer (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1)
    (slope : ℝ) (hslope : 1 < slope) :
    traceWeight q slope *ᵥ traceRepresenter q slope = (H q).vec := by
  obtain ⟨hs, hd⟩ := trace_denoms q hq slope hslope
  have hgram : (J q)ᴴ *ᵥ (J q *ᵥ g q) = α q • g q := by
    rw [mulVec_mulVec, gram_g q hq]
  have hg : (J q)ᴴ *ᵥ (H q).vec = g q := rfl
  unfold traceWeight traceRepresenter
  simp only [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_smul,
    mulVec_add, hg, hgram]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

private theorem traceRepresenter_pair (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1)
    (slope : ℝ) :
    star (H q).vec ⬝ᵥ traceRepresenter q slope =
      (traceInverse slope (τ q) (∑ i, Complex.normSq (g q i)) : ℂ) := by
  have h : star (H q).vec ⬝ᵥ (J q *ᵥ g q) = (vecSq (g q) : ℂ) := by
    rw [star_dotProduct, dot_adjoint, ← g, dot_self]
    simp
  have hH : star (H q).vec ⬝ᵥ (H q).vec = 3 - (τ q : ℂ) := by
    rw [star_vec_dotProduct_vec, ← frobPair, H_pair_self q hq]
  rw [traceRepresenter, dotProduct_smul, dotProduct_add, dotProduct_smul, h, hH]
  unfold traceInverse vecSq α
  push_cast
  simp only [smul_eq_mul]
  rw [show (slope : ℂ) - (1 - (τ q : ℂ) / 2) =
    (slope : ℂ) - 1 + (τ q : ℂ) / 2 by ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Inverse weighted-square bound for every supported triplet matrix. -/
private theorem trace_weighted_square (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1)
    (slope : ℝ) (hslope : 1 < slope) (C : Matrix Site Site ℂ)
    (hTC : T * C = C) (hCP : C * P q = C) :
    Complex.normSq (trace C) / traceInverse slope (τ q) (∑ i, Complex.normSq (g q i)) ≤
      slope * frobSq C - tripletSkewSq C / 2 := by
  let Y := traceRepresenter q slope
  let D := traceWeight q slope
  let h := traceInverse slope (τ q) (∑ i, Complex.normSq (g q i))
  have hD : D.PosDef := traceWeight_posDef q hq slope hslope
  have hDY : D *ᵥ Y = (H q).vec := traceWeight_mul_representer q hq slope hslope
  have hYY : star Y ⬝ᵥ (D *ᵥ Y) = (h : ℂ) := by
    rw [hDY, star_dotProduct, traceRepresenter_pair q hq slope]
    simp [h]
  have hYC : star Y ⬝ᵥ (D *ᵥ C.vec) = trace C := by
    rw [← hD.isHermitian.star_dotProduct_mulVec_comm C.vec Y, hDY, ← star_dotProduct,
      star_vec_dotProduct_vec, ← frobPair, H_pair q C hTC hCP]
  have hCC : star C.vec ⬝ᵥ (D *ᵥ C.vec) =
      ((slope * frobSq C - tripletSkewSq C / 2 : ℝ) : ℂ) := by
    change star C.vec ⬝ᵥ (traceWeight q slope *ᵥ C.vec) = _
    rw [traceWeight_form, vecSq_vec, vecSq, J_star_skewSq q C hCP]
  have hcs := hD.star_dotProduct_mulVec_mul_le Y C.vec
  rw [hYY, hYC, hCC, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.ofReal_mul, Complex.real_le_real] at hcs
  have hh : 0 < h := traceInverse_pos hslope (τ_bounds q hq).1 (τ_bounds q hq).2
    (vecSq_nonneg (g q))
  exact (div_le_iff₀ hh).mpr (by simpa only [mul_comm] using hcs)

/-- The singlet entry is controlled by the supported singlet row. -/
private theorem singlet_support_bound (q : Site → ℂ) (hq : star q ⬝ᵥ q = 1)
    (A : Matrix Site Site ℂ) (hAP : A * P q = A) :
    Complex.normSq (A 0 0) ≤ τ q * ∑ j, Complex.normSq (A 0 j) := by
  let e : Site → ℂ := Pi.single 0 1
  let p := P q *ᵥ e
  have hp : p = fun j => P q j 0 := mulVec_single_one _ _
  have hpp : (vecSq p : ℂ) = (τ q : ℂ) := by
    rw [← dot_self]
    change star (P q *ᵥ e) ⬝ᵥ p = _
    rw [dot_adjoint, P_star, show P q *ᵥ p = p by
      dsimp only [p]; rw [mulVec_mulVec, P_idem q hq]]
    rw [show star e = e by simp [e, Pi.star_single], hp]
    change Pi.single 0 (1 : ℂ) ⬝ᵥ (fun j => P q j 0) = _
    rw [single_one_dotProduct, P_singlet q hq]
  have hentry : star (star (A 0)) ⬝ᵥ p = A 0 0 := by
    rw [star_star, hp]
    exact congrArg (fun M : Matrix Site Site ℂ => M 0 0) hAP
  have h := dot_cs (star (A 0)) p
  rw [hentry, Complex.ofReal_injective hpp, mul_comm] at h
  simpa [vecSq] using h

/-- A rank-at-most-three matrix has right support in the complement of a unit kernel vector. -/
private theorem exists_rank_three_support (A : Matrix Site Site ℂ) (hr : A.rank ≤ 3) :
    ∃ q : Site → ℂ, star q ⬝ᵥ q = 1 ∧ A * P q = A := by
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) = _ at hdim
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have hker : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    intro hb
    have hzero := Submodule.finrank_eq_zero.mpr hb
    omega
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  change A *ᵥ x = 0 at hx
  let r := Real.sqrt (vecSq x)
  have hrpos : 0 < r := Real.sqrt_pos.2 (vecSq_pos hne)
  have hrsq : r ^ 2 = vecSq x := Real.sq_sqrt (vecSq_nonneg x)
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
  let q := (r : ℂ)⁻¹ • x
  have hrstar : star (r : ℂ) = (r : ℂ) := by simp
  have hq : star q ⬝ᵥ q = 1 := by
    dsimp only [q]
    rw [star_smul, star_inv₀, hrstar, smul_dotProduct, dotProduct_smul,
      dot_self, ← hrsq, Complex.ofReal_pow]
    simp only [smul_eq_mul]
    field_simp
  have hAx : A *ᵥ q = 0 := by
    dsimp only [q]
    rw [mulVec_smul, hx, smul_zero]
  refine ⟨q, hq, ?_⟩
  rw [P, outer, mul_sub, mul_one, mul_vecMulVec, hAx]
  simp

end D5.S3.Quantum.QuantumChannels.CyclicPauli.NegativeQutrit

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli

/-- The weighted singlet, circular triplet line, and third triplet axis in sector coordinates. -/
private noncomputable def circularTripletTest (a b d : ℝ) : Matrix Site Site ℂ :=
  let z : ℂ := (b : ℂ) / 2
  !![(a : ℂ), 0, 0, 0;
     0, z, z * (-Complex.I), 0;
     0, z * Complex.I, z, 0;
     0, 0, 0, (d : ℂ)]

/-- The reviewed witness on the singlet, `(e₁ + i e₂) / √2`, and `e₃`. -/
private noncomputable def negativeQutritSectorWitness : Matrix Site Site ℂ :=
  circularTripletTest (1 + Real.sqrt 2) (2 - Real.sqrt 2) (Real.sqrt 2 - 1)

private theorem sqrt_two_between : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)⟩

private theorem circularTripletTest_rank {a b d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    (circularTripletTest a b d).rank = 3 := by
  let z : ℂ := (b : ℂ) / 2
  let L : Matrix Site (Fin 3) ℂ := !![(a : ℂ), 0, 0; 0, z, 0; 0, z * Complex.I, 0; 0, 0, (d : ℂ)]
  let R : Matrix (Fin 3) Site ℂ := !![1, 0, 0, 0; 0, 1, -Complex.I, 0; 0, 0, 0, 1]
  have hfactor : L * R = circularTripletTest a b d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, R, z, circularTripletTest, Matrix.mul_apply, Fin.sum_univ_three]
    rw [mul_assoc, ← pow_two, Complex.I_sq, mul_neg_one, neg_neg]
  have hupper : (circularTripletTest a b d).rank ≤ 3 := by
    rw [← hfactor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  let pick : Fin 3 → Site := ![0, 1, 3]
  have hminor := Matrix.rank_submatrix_le (circularTripletTest a b d) pick pick
  have hdet : ((circularTripletTest a b d).submatrix pick pick).det ≠ 0 := by
    have hz : z ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr hb) (by norm_num)
    rw [Matrix.det_fin_three]
    simpa [Matrix.submatrix_apply, pick, circularTripletTest, z] using
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) hz)
        (Complex.ofReal_ne_zero.mpr hd)
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hminor
  exact le_antisymm hupper hminor

private theorem negativeQutritSectorWitness_rank : negativeQutritSectorWitness.rank = 3 := by
  obtain ⟨h₁, h₂⟩ := sqrt_two_between
  exact circularTripletTest_rank (by linarith) (by linarith) (by linarith)

private theorem circularTripletTest_frobSq (a b d : ℝ) :
    frobSq (circularTripletTest a b d) = a ^ 2 + b ^ 2 + d ^ 2 := by
  norm_num [circularTripletTest, frobSq, Fin.sum_univ_four, Complex.normSq_apply,
    Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]
  ring

private theorem negativeQutritSectorWitness_frobSq :
    frobSq negativeQutritSectorWitness = 12 - 4 * Real.sqrt 2 := by
  rw [negativeQutritSectorWitness, circularTripletTest_frobSq]
  nlinarith only [NegativeQutrit.sqrtTwo_sq]

private theorem circularTripletTest_sector (a b d : ℝ) :
    -(pairing sector2 (circularTripletTest a b d)).re / 2 =
      2 * a ^ 2 - (-a + b + d) ^ 2 / 2 + b ^ 2 / 2 := by
  have hs := sector_square_completion 0 (circularTripletTest a b d)
  simp only [zero_mul, zero_sub] at hs
  rw [show -(pairing sector2 (circularTripletTest a b d)).re / 2 =
    -((pairing sector2 (circularTripletTest a b d)).re / 2) by ring, hs]
  norm_num [weightedFrobSq, mixedSq, tripletSq, signedTrace, mixedSkewSq, tripletSkewSq,
    circularTripletTest, Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

private theorem negativeQutritSectorWitness_sector_value :
    -(pairing sector2 negativeQutritSectorWitness).re / 2 = 8 + 2 * Real.sqrt 2 := by
  rw [negativeQutritSectorWitness, circularTripletTest_sector]
  nlinarith only [NegativeQutrit.sqrtTwo_sq]

private theorem negativeQutritSectorWitness_sector :
    -(pairing sector2 negativeQutritSectorWitness).re / 2 =
      negativeQutritSlope * frobSq negativeQutritSectorWitness := by
  rw [negativeQutritSectorWitness_frobSq, negativeQutritSectorWitness_sector_value]
  unfold negativeQutritSlope
  nlinarith only [NegativeQutrit.sqrtTwo_sq]

/-- The normalized negative-ray test has exact rank three for either calibrated orientation. -/
theorem negative_qutrit_choi_witness_unit (c : Bool) (u : ℝ) :
    ∃ A : Matrix Site Site ℂ, A.rank = 3 ∧ frobSq A = 1 ∧
      pairing (normalizedChoi c (-u)) A = (((1 - 4 * u * negativeQutritSlope) / 16 : ℝ) : ℂ) := by
  let B := negativeQutritSectorWitness
  let A := unitFrame c * B * (unitFrame c)ᴴ
  obtain ⟨hr, hn, hp⟩ := normalized_rank_test_transport c (-u) B
  have hnA : frobSq A = frobSq negativeQutritSectorWitness := hn
  have hnpos : 0 < frobSq A := by
    rw [hnA, negativeQutritSectorWitness_frobSq]
    linarith only [sqrt_two_between.2]
  have hpA : pairing (normalizedChoi c (-u)) A =
      ((frobSq A * ((1 - 4 * u * negativeQutritSlope) / 16) : ℝ) : ℂ) := by
    change pairing (normalizedChoi c (-u)) A = _ at hp
    rw [hp, hnA]
    apply congrArg Complex.ofReal
    have hs : (pairing sector2 B).re = -2 * negativeQutritSlope * frobSq B := by
      change (pairing sector2 negativeQutritSectorWitness).re = _
      linarith only [negativeQutritSectorWitness_sector]
    rw [hs]
    change frobSq B / 16 - -u * (-2 * negativeQutritSlope * frobSq B) / 8 = _
    ring
  obtain ⟨W, hW, hunit, hvalue⟩ := exists_unit_rank_test_of_pos _ A _ hnpos hpA
  exact ⟨W, hW.trans (hr.trans negativeQutritSectorWitness_rank), hunit, hvalue⟩

/-- The physical Frobenius-unit witness has zero Choi pairing at the negative endpoint. -/
theorem negative_qutrit_choi_witness_at_cutoff (c : Bool) :
    ∃ A : Matrix Site Site ℂ, A.rank = 3 ∧ frobSq A = 1 ∧
      pairing (normalizedChoi c (-negativeQutritCutoff)) A = 0 := by
  simpa only [NegativeQutrit.rankThree_floor_factor, sub_self, zero_mul, Complex.ofReal_zero] using
    negative_qutrit_choi_witness_unit c negativeQutritCutoff

end D5.S3.Quantum.QuantumChannels.CyclicPauli

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli

namespace NegativeQutrit

private def mixedSymmetricSq (A : Matrix Site Site ℂ) : ℝ :=
  Complex.normSq (A 0 1 + A 1 0) + Complex.normSq (A 0 2 + A 2 0) +
    Complex.normSq (A 0 3 + A 3 0)

private theorem triplet_trace (A : Matrix Site Site ℂ) :
    trace (T * A) = A 1 1 + A 2 2 + A 3 3 := by
  norm_num [T, Matrix.trace, diagonal_mul, Fin.sum_univ_four]

private theorem triplet_skew (A : Matrix Site Site ℂ) :
    tripletSkewSq (T * A) = tripletSkewSq A := by
  norm_num [T, diagonal_mul, tripletSkewSq]

private theorem frobSq_row_split (A : Matrix Site Site ℂ) :
    frobSq A = (∑ j, Complex.normSq (A 0 j)) + frobSq (T * A) := by
  norm_num [T, diagonal_mul, frobSq, Fin.sum_univ_four]
  ring

private theorem sector_eq (A : Matrix Site Site ℂ) :
    -(pairing sector2 A).re / 2 =
      3 / 2 * Complex.normSq (A 0 0) +
        (star (A 0 0) * trace (T * A)).re - Complex.normSq (trace (T * A)) / 2 -
        mixedSymmetricSq A / 2 + tripletSkewSq (T * A) / 2 := by
  have h := sector_square_completion 0 A
  simp only [zero_mul, zero_sub] at h
  rw [show -(pairing sector2 A).re / 2 = -((pairing sector2 A).re / 2) by ring, h,
    triplet_trace, triplet_skew]
  norm_num [weightedFrobSq, mixedSq, mixedSkewSq, mixedSymmetricSq, signedTrace,
    Complex.normSq_apply, Complex.mul_re]
  ring

/-- The sharp negative sector inequality for all complex matrices of rank at most three. -/
private theorem negative_sector_rank_three_bound (A : Matrix Site Site ℂ) (hr : A.rank ≤ 3) :
    -(pairing sector2 A).re / 2 ≤ negativeQutritSlope * frobSq A := by
  obtain ⟨q, hq, hAP⟩ := exists_rank_three_support A hr
  let C := T * A
  let z := trace C
  let a := A 0 0
  have hC : C = supportProject q A := by rw [supportProject, mul_assoc, hAP]
  have hfixed : supportProject q C = C := by rw [hC, supportProject_idem q hq]
  obtain ⟨hTC, hCP⟩ := (supportProject_fixed_iff q hq C).mp hfixed
  obtain ⟨hτ₀, hτ₁⟩ := τ_bounds q hq
  have hcross : (star a * z).re ^ 2 ≤ Complex.normSq a * Complex.normSq z := by
    have haz : Complex.normSq (star a * z) = Complex.normSq a * Complex.normSq z := by
      rw [Complex.normSq_mul]
      simp
    rw [← haz, Complex.normSq_apply]
    nlinarith only [sq_nonneg (star a * z).im]
  have hs := rankThree_scalar_bound hτ₀ hτ₁ (g_sq q hq)
    (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (g q i))
    (Complex.normSq_nonneg _) (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (A 0 j))
    (Complex.normSq_nonneg a) (Complex.normSq_nonneg z) (singlet_support_bound q hq A hAP)
    hcross (trace_weighted_square q hq negativeQutritSlope one_lt_rankThreeSlope C hTC hCP)
  have hmixed : 0 ≤ mixedSymmetricSq A :=
    add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  rw [sector_eq, frobSq_row_split]
  change 3 / 2 * Complex.normSq a + (star a * z).re - Complex.normSq z / 2 -
    mixedSymmetricSq A / 2 + tripletSkewSq C / 2 ≤ negativeQutritSlope * (_ + frobSq C)
  linarith only [hmixed, hs]

end NegativeQutrit

/-- Lower bound for every physical rank-at-most-three Choi test on the negative ray. -/
theorem negative_normalizedChoi_rank_three_floor
    (c : Bool) (u : ℝ) (hu : 0 ≤ u) (A : Matrix Site Site ℂ) (hr : A.rank ≤ 3) :
    ((frobSq A * ((1 - 4 * u * negativeQutritSlope) / 16) : ℝ) : ℂ) ≤
      pairing (normalizedChoi c (-u)) A := by
  obtain ⟨B, hBrank, hnorm, hpair⟩ := normalized_rank_test c (-u) A
  rw [hpair, hnorm, Complex.real_le_real]
  have hbound := NegativeQutrit.negative_sector_rank_three_bound B (hBrank.trans hr)
  have hscale := mul_nonneg hu (sub_nonneg.mpr hbound)
  nlinarith only [hscale]

/-- The floor is attained by a unit test of rank exactly three. -/
theorem negative_normalizedChoi_rank_three_min (c : Bool) (u : ℝ) (hu : 0 ≤ u) :
    IsLeast {z : ℂ | ∃ A : Matrix Site Site ℂ, A.rank ≤ 3 ∧ frobSq A = 1 ∧
      pairing (normalizedChoi c (-u)) A = z}
      (((1 - 4 * u * negativeQutritSlope) / 16 : ℝ) : ℂ) := by
  obtain ⟨A, hr, hn, hp⟩ := negative_qutrit_choi_witness_unit c u
  refine ⟨⟨A, hr.le, hn, hp⟩, ?_⟩
  rintro z ⟨B, hBrank, hBnorm, rfl⟩
  simpa only [hBnorm, one_mul] using negative_normalizedChoi_rank_three_floor c u hu B hBrank

/-- The negative qutrit endpoint for each calibrated orientation. -/
theorem negative_qutrit_amplification_iff (c : Bool) (u : ℝ) (hu : 0 ≤ u) :
    (∀ M, M.PosSemidef → (amplify 3 c (-u) M).PosSemidef) ↔
      u ≤ negativeQutritCutoff := by
  rw [amplify_psd_iff_rank_test]
  constructor
  · intro h
    obtain ⟨A, hr, _, hp⟩ := negative_qutrit_choi_witness_unit c u
    have hnonneg := h A hr.le
    rw [hp] at hnonneg
    exact (NegativeQutrit.rankThree_floor_nonneg_iff u).mp (Complex.zero_le_real.mp hnonneg)
  · intro h A hr
    have hn : 0 ≤ frobSq A :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (A i j)
    have hcut := (NegativeQutrit.rankThree_floor_nonneg_iff u).mpr h
    exact (Complex.zero_le_real.mpr (mul_nonneg hn hcut)).trans
      (negative_normalizedChoi_rank_three_floor c u hu A hr)

end D5.S3.Quantum.QuantumChannels.CyclicPauli
