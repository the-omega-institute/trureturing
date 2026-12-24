/- GID: D5/S3/Quantum/AURICOmega/SevenSlotThreeCycle/RationalProjection
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rational fixed projection gives two heights and a quadratic norm identity. -/

import D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle.Frames
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import Mathlib.Algebra.Ring.Idempotent

open Matrix LinearMap

namespace D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle

section FiniteDimensional

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private theorem cyclotomic_endomorphism_has_no_dimension_one (T : V →ₗ[ℚ] V)
    (ann : ∀ v, T (T v) + T v + v = 0) :
    Module.finrank ℚ V ≠ 1 := by
  intro h
  obtain ⟨v, hv, spans⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨c, hc⟩ := spans (T v)
  have hz := ann v
  rw [← hc, map_smul, ← hc, smul_smul] at hz
  have hzero : (c * c + c + 1) • v = 0 := by simpa only [add_smul, one_smul] using hz
  have hh := (smul_eq_zero.mp hzero).resolve_right hv
  nlinarith [sq_nonneg (c + 1 / 2)]

private theorem cyclotomic_invariant_range_has_no_dimension_one (T S : V →ₗ[ℚ] V)
    (comm : Commute T S)
    (ann : ∀ v, T (T (S v)) + T (S v) + S v = 0) :
    Module.finrank ℚ (range S) ≠ 1 := by
  let T' : range S →ₗ[ℚ] range S := T.restrict (fun x hx => by
    obtain ⟨v, rfl⟩ := hx
    exact ⟨T v, congrArg (fun L : V →ₗ[ℚ] V => L v) comm.eq.symm⟩)
  apply cyclotomic_endomorphism_has_no_dimension_one T'
  intro v
  apply Subtype.ext
  change T (T (v : V)) + T (v : V) + (v : V) = 0
  obtain ⟨w, hw⟩ := v.2
  rw [← hw]
  exact ann w

variable [Module.Finite ℚ V]

private theorem fixed_rank_one_of_ternary_projection (P E T : V →ₗ[ℚ] V)
    (hp : IsIdempotentElem P) (he : IsIdempotentElem E) (comm : Commute P E)
    (tr : LinearMap.trace ℚ V P = 3)
    (fixed_ne : P * E ≠ 0) (moving_ne : P * (1 - E) ≠ 0)
    (comm_move : Commute T (P * (1 - E)))
    (ann : ∀ v, T (T ((P * (1 - E)) v)) + T ((P * (1 - E)) v) +
      (P * (1 - E)) v = 0) :
    Module.finrank ℚ (range (P * E)) = 1 := by
  have hr := IsIdempotentElem.mul_of_commute comm hp he
  have hm := IsIdempotentElem.mul_of_commute ((Commute.one_right P).sub_right comm) hp he.one_sub
  have trace_split : LinearMap.trace ℚ V (P * E) +
      LinearMap.trace ℚ V (P * (1 - E)) = 3 := by
    rw [← map_add, mul_sub, mul_one, add_sub_cancel, tr]
  rw [hr.isProj_range.trace, hm.isProj_range.trace] at trace_split
  have ranks : Module.finrank ℚ (range (P * E)) +
      Module.finrank ℚ (range (P * (1 - E))) = 3 := by exact_mod_cast trace_split
  have rank_fixed : Module.finrank ℚ (range (P * E)) ≠ 0 := by
    intro h
    apply fixed_ne
    apply hr.eq_zero_of_trace_eq_zero
    simp [hr.isProj_range.trace, h]
  have rank_moving : Module.finrank ℚ (range (P * (1 - E))) ≠ 0 := by
    intro h
    apply moving_ne
    apply hm.eq_zero_of_trace_eq_zero
    simp [hm.isProj_range.trace, h]
  have rank_moving_one := cyclotomic_invariant_range_has_no_dimension_one T (P * (1 - E)) comm_move ann
  omega

end FiniteDimensional

private theorem toLin_on_single {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℚ) (j : n) (i : n) : M.toLin' (Pi.single j 1) i = M i j := by
  simp [Matrix.toLin'_apply]

/-- A symmetric rank-one matrix is determined by any column with nonzero diagonal entry. -/
private theorem rank_one_of_nonzero_column {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℚ) (j : n) (rank : Module.finrank ℚ (range M.toLin') = 1)
    (symm : M.transpose = M) (hdiag : M j j ≠ 0) (a b : n) :
    M a b = M a j * M b j / M j j := by
  let w (i : n) : range M.toLin' := ⟨M.toLin' (Pi.single i 1), ⟨_, rfl⟩⟩
  have hw : w j ≠ 0 := by
    intro h
    apply hdiag
    have hz := congrArg (fun z : range M.toLin' => (z : n → ℚ) j) h
    change M.toLin' (Pi.single j 1) j = 0 at hz
    simpa only [toLin_on_single] using hz
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (w j) hw).1 rank (w b)
  have entry (i : n) : c * M i j = M i b := by
    have hi := congrArg (fun z : range M.toLin' => (z : n → ℚ) i) hc
    change c * M.toLin' (Pi.single j 1) i = M.toLin' (Pi.single b 1) i at hi
    simpa only [toLin_on_single] using hi
  have hsym : M b j = M j b := congrArg (fun A : Matrix n n ℚ => A j b) symm
  rw [hsym, ← entry a, ← entry j]
  field_simp

/-- A normalized circulant residual with trace three yields a binary norm identity. -/
private theorem norm_from_residual_row (a b c₀ c₁ c₂ u : ℚ)
    (heights : a ^ 2 + b ^ 2 = 4 / 9)
    (within : (1 - a ^ 2) + 2 * u = 0)
    (cross : c₀ + c₁ + c₂ = 0)
    (rowSq : (1 - a ^ 2) ^ 2 + 2 * u ^ 2 + c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 =
      (7 / 3) * (1 - a ^ 2)) :
    (1 - a ^ 2) * (1 - b ^ 2) = c₀ ^ 2 + 3 * ((c₁ - c₂) / 3) ^ 2 := by
  have hu : u = -(1 - a ^ 2) / 2 := by linarith only [within]
  have hc : c₂ = -c₀ - c₁ := by linarith only [cross]
  rw [hu, hc] at rowSq
  rw [hc]
  linear_combination (a ^ 2 - 1) * heights - (2 / 3 : ℚ) * rowSq

private abbrev SlotVector := Fin 7 → ℚ

private def shift : SlotVector →ₗ[ℚ] SlotVector where
  toFun v i := v (orbit i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_cubed (v : SlotVector) : shift (shift (shift v)) = v := by
  funext i
  exact congrArg v (cycle.left_inv i)

private def average : SlotVector →ₗ[ℚ] SlotVector := (1 / 3 : ℚ) • (1 + shift + shift * shift)

private theorem average_apply (v : SlotVector) :
    average v = (1 / 3 : ℚ) • (v + shift v + shift (shift v)) := rfl

private theorem average_fixed (v : SlotVector) : shift (average v) = average v := by
  rw [average_apply, map_smul, map_add, map_add, shift_cubed]
  abel

private theorem average_of_fixed {v : SlotVector} (h : shift v = v) : average v = v := by
  have hsum : v + v + v = (3 : ℚ) • v := by
    rw [show (3 : ℚ) = 2 + 1 by norm_num, add_smul, two_smul, one_smul]
  rw [average_apply, h, h, hsum, smul_smul]
  norm_num

private theorem average_idempotent : IsIdempotentElem average := by
  apply LinearMap.ext
  intro v
  exact average_of_fixed (average_fixed v)

private theorem commute_shift_projection {P : Matrix (Fin 7) (Fin 7) ℚ}
    (h : ∀ i j, P (orbit i) (orbit j) = P i j) :
    Commute shift P.toLin' := by
  apply LinearMap.ext
  intro v
  funext i
  change (∑ j : Fin 7, P (orbit i) j * v j) =
    ∑ j : Fin 7, P i j * v (orbit j)
  calc
    _ = ∑ j : Fin 7, P (orbit i) (orbit j) * v (orbit j) :=
      (Equiv.sum_comp cycle (fun j => P (orbit i) j * v j)).symm
    _ = _ := by simp [h]

private def repeatOrbits : (Fin 3 → ℚ) →ₗ[ℚ] SlotVector where
  toFun x := ![x 0, x 0, x 0, x 1, x 1, x 1, x 2]
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

private theorem repeatOrbits_fixed (x : Fin 3 → ℚ) : shift (repeatOrbits x) = repeatOrbits x := by
  funext i
  fin_cases i <;> rfl

private def representative (v : SlotVector) : Fin 3 → ℚ := ![v 0, v 3, v 6]

private theorem reconstruction {v : SlotVector} (h : shift v = v) :
    repeatOrbits (representative v) = v := by
  have h01 : v 1 = v 0 := congrFun h 0
  have h12 : v 2 = v 1 := congrFun h 1
  have h34 : v 4 = v 3 := congrFun h 3
  have h45 : v 5 = v 4 := congrFun h 4
  funext i
  fin_cases i <;> simp [repeatOrbits, representative, h01, h12, h34, h45]

private def fixedRangeEquiv : (Fin 3 → ℚ) ≃ₗ[ℚ] range average where
  toFun x := ⟨repeatOrbits x, ⟨repeatOrbits x, average_of_fixed (repeatOrbits_fixed x)⟩⟩
  invFun v := representative v.1
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv v := by
    apply Subtype.ext
    apply reconstruction
    obtain ⟨w, hw⟩ := v.2
    rw [← hw]
    exact average_fixed w
  map_add' x y := Subtype.ext (map_add repeatOrbits x y)
  map_smul' c x := Subtype.ext (map_smul repeatOrbits c x)

private theorem average_rank : Module.finrank ℚ (range average) = 3 := by
  rw [← fixedRangeEquiv.finrank_eq]
  simp

private def axialVector : SlotVector := Pi.single (6 : Fin 7) 1

private theorem axial_fixed : shift axialVector = axialVector := by
  funext i
  fin_cases i <;> decide

private theorem axial_average : average axialVector = axialVector :=
  average_of_fixed axial_fixed

private theorem diagonal_axial_value (P : Matrix (Fin 7) (Fin 7) ℚ) :
    P.toLin' axialVector 6 = P 6 6 := by
  simp [axialVector, Matrix.toLin'_apply]

private theorem commute_average_projection {P : Matrix (Fin 7) (Fin 7) ℚ}
    (h : ∀ i j, P (orbit i) (orbit j) = P i j) : Commute P.toLin' average := by
  have ht := (commute_shift_projection h).symm
  exact ((Commute.one_right P.toLin').add_right ht |>.add_right (ht.mul_right ht)).smul_right _

private theorem commute_shift_average : Commute shift average := by
  exact ((Commute.one_right shift).add_right (Commute.refl shift) |>.add_right
    ((Commute.refl shift).mul_right (Commute.refl shift))).smul_right _

private theorem average_orthogonal_ann (v : SlotVector) :
    shift (shift ((1 - average) v)) + shift ((1 - average) v) + (1 - average) v = 0 := by
  change shift (shift (v - average v)) + shift (v - average v) + (v - average v) = 0
  have triple (x : SlotVector) : x + x + x = (3 : ℚ) • x := by
    rw [show (3 : ℚ) = 2 + 1 by norm_num, add_smul, two_smul, one_smul]
  have hsum : average v + average v + average v = v + shift v + shift (shift v) := by
    rw [triple, average_apply, smul_smul]
    norm_num
  calc
    _ = (v + shift v + shift (shift v)) - (average v + average v + average v) := by
      simp only [map_sub, average_fixed]
      abel
    _ = 0 := by rw [hsum, sub_self]

private theorem concrete_fixed_rank_one (P : Matrix (Fin 7) (Fin 7) ℚ)
    (hP : FixedProjection P) : Module.finrank ℚ (range (P.toLin' * average)) = 1 := by
  obtain ⟨_, hPP, hdiag, horbit⟩ := hP
  have hp : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hPP]
  have tr : LinearMap.trace ℚ SlotVector P.toLin' = 3 := by
    rw [Matrix.trace_toLin'_eq]
    norm_num [Matrix.trace, Matrix.diag, hdiag]
  have hpRank : Module.finrank ℚ (range P.toLin') = 3 := by
    have ht := hp.isProj_range.trace
    rw [tr] at ht
    exact_mod_cast ht.symm
  have comm := commute_average_projection horbit
  have fixed_ne : P.toLin' * average ≠ 0 := by
    intro hz
    have hv := congrArg (fun F : SlotVector →ₗ[ℚ] SlotVector => F axialVector 6) hz
    change P.toLin' (average axialVector) 6 = 0 at hv
    rw [axial_average, diagonal_axial_value, hdiag] at hv
    norm_num at hv
  have moving_ne : P.toLin' * (1 - average) ≠ 0 := by
    intro h
    have hs : P.toLin' * average = P.toLin' := by
      rw [mul_sub, mul_one, sub_eq_zero] at h
      exact h.symm
    have included : range P.toLin' ≤ range average := by
      rintro _ ⟨x, rfl⟩
      refine ⟨P.toLin' x, ?_⟩
      change (average * P.toLin') x = _
      rw [← comm.eq, hs]
    have same := Submodule.eq_of_le_of_finrank_eq included (hpRank.trans average_rank.symm)
    have hav : axialVector ∈ range average := ⟨axialVector, axial_average⟩
    rw [← same] at hav
    have hv := hp.isProj_range.2 axialVector hav
    have last := congrFun hv 6
    rw [diagonal_axial_value, hdiag] at last
    norm_num [axialVector] at last
  have comm_move : Commute shift (P.toLin' * (1 - average)) :=
    (commute_shift_projection horbit).mul_right ((Commute.one_right shift).sub_right commute_shift_average)
  apply fixed_rank_one_of_ternary_projection P.toLin' average shift hp average_idempotent
    comm tr fixed_ne moving_ne comm_move
  intro v
  have hpShift := commute_shift_projection horbit
  have hApp (w : SlotVector) : shift (P.toLin' w) = P.toLin' (shift w) :=
    congrArg (fun F : SlotVector →ₗ[ℚ] SlotVector => F w) hpShift.eq
  change shift (shift (P.toLin' ((1 - average) v))) + shift (P.toLin' ((1 - average) v)) +
    P.toLin' ((1 - average) v) = 0
  simp_rw [hApp]
  rw [← map_add, ← map_add, average_orthogonal_ann, map_zero]

private def orbitAverageMatrix : Matrix (Fin 7) (Fin 7) ℚ := LinearMap.toMatrix' average

private theorem orbitAverageMatrix_toLin : orbitAverageMatrix.toLin' = average :=
  Matrix.toLin'_toMatrix' _

private theorem orbitAverageMatrix_symmetric :
    orbitAverageMatrix.transpose = orbitAverageMatrix := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [orbitAverageMatrix, LinearMap.toMatrix'_apply, Matrix.transpose_apply,
      average_apply, shift, orbit, Pi.single_apply]

private theorem orbitAverageMatrix_idempotent :
    orbitAverageMatrix * orbitAverageMatrix = orbitAverageMatrix := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, orbitAverageMatrix_toLin]
  exact average_idempotent

private theorem commute_matrix_average {P : Matrix (Fin 7) (Fin 7) ℚ}
    (h : ∀ i j, P (orbit i) (orbit j) = P i j) : Commute P orbitAverageMatrix := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, orbitAverageMatrix_toLin]
  exact commute_average_projection h

private theorem averaged_last_column (P : Matrix (Fin 7) (Fin 7) ℚ) (i : Fin 7) :
    (P * orbitAverageMatrix) i 6 = P i 6 := by
  have heq : (P * orbitAverageMatrix).toLin' axialVector i = P.toLin' axialVector i := by
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, orbitAverageMatrix_toLin, axial_average]
  simpa only [axialVector, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply] using heq

private theorem averaged_projection_formula (P : Matrix (Fin 7) (Fin 7) ℚ)
    (hP : FixedProjection P) (i j : Fin 7) :
    (P * orbitAverageMatrix) i j = P i 6 * P j 6 / (3 / 7) := by
  have r := concrete_fixed_rank_one P hP
  obtain ⟨hsymm, _, hdiag, horbit⟩ := hP
  have symm : (P * orbitAverageMatrix).transpose = P * orbitAverageMatrix := by
    rw [Matrix.transpose_mul, orbitAverageMatrix_symmetric, hsymm, ← (commute_matrix_average horbit).eq]
  have hr : Module.finrank ℚ (range (P * orbitAverageMatrix).toLin') = 1 := by
    rw [Matrix.toLin'_mul, orbitAverageMatrix_toLin]
    exact r
  have hn : (P * orbitAverageMatrix) 6 6 ≠ 0 := by
    rw [averaged_last_column, hdiag]
    norm_num
  rw [rank_one_of_nonzero_column _ 6 hr symm hn i j,
    averaged_last_column, averaged_last_column, averaged_last_column, hdiag]

private theorem last_orbit : orbit (6 : Fin 7) = 6 := by decide

private theorem last_column_invariant (P : Matrix (Fin 7) (Fin 7) ℚ)
    (h : ∀ i j, P (orbit i) (orbit j) = P i j) (i : Fin 7) : P (orbit i) 6 = P i 6 := by
  simpa only [last_orbit] using h i 6

private def residual (P : Matrix (Fin 7) (Fin 7) ℚ) : Matrix (Fin 7) (Fin 7) ℚ :=
  (7 / 3 : ℚ) • (P - P * orbitAverageMatrix)

private theorem residual_average_zero (P : Matrix (Fin 7) (Fin 7) ℚ) :
    residual P * orbitAverageMatrix = 0 := by
  rw [residual, Matrix.smul_mul, sub_mul, Matrix.mul_assoc, orbitAverageMatrix_idempotent,
    sub_self, smul_zero]

private theorem residual_symmetric (P : Matrix (Fin 7) (Fin 7) ℚ) (h : FixedProjection P) :
    (residual P).transpose = residual P := by
  obtain ⟨hs, _, _, ho⟩ := h
  rw [residual, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
    hs, orbitAverageMatrix_symmetric, ← (commute_matrix_average ho).eq]

private theorem residual_square (P : Matrix (Fin 7) (Fin 7) ℚ) (h : FixedProjection P) :
    residual P * residual P = (7 / 3 : ℚ) • residual P := by
  obtain ⟨_, hp, _, ho⟩ := h
  have he : IsIdempotentElem orbitAverageMatrix := orbitAverageMatrix_idempotent
  have hc := (Commute.one_right P).sub_right (commute_matrix_average ho)
  have hi := IsIdempotentElem.mul_of_commute hc (show IsIdempotentElem P from hp) he.one_sub
  rw [residual, ← mul_one_sub, Matrix.smul_mul, Matrix.mul_smul, hi.eq]

private theorem residual_height (P : Matrix (Fin 7) (Fin 7) ℚ)
    (h : FixedProjection P) (i : Fin 7) :
    residual P i i = 1 - ((7 / 3 : ℚ) * P i 6) ^ 2 := by
  rw [residual, Matrix.smul_apply, Matrix.sub_apply, averaged_projection_formula P h,
    h.2.2.1 i]
  change (7 / 3 : ℚ) * (3 / 7 - P i 6 * P i 6 / (3 / 7)) = _
  ring

private theorem residual_axial (P : Matrix (Fin 7) (Fin 7) ℚ) (i : Fin 7) :
    residual P i 6 = 0 := by
  simp [residual, averaged_last_column, Matrix.smul_apply, Matrix.sub_apply]

private theorem residual_invariant (P : Matrix (Fin 7) (Fin 7) ℚ)
    (h : FixedProjection P) (i j : Fin 7) :
    residual P (orbit i) (orbit j) = residual P i j := by
  have hi := last_column_invariant P h.2.2.2 i
  have hj := last_column_invariant P h.2.2.2 j
  rw [residual, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply,
    averaged_projection_formula P h, averaged_projection_formula P h, hi, hj, h.2.2.2 i j]

private theorem rational_height_relation (P : Matrix (Fin 7) (Fin 7) ℚ)
    (h : FixedProjection P) :
    ((7 / 3 : ℚ) * P 0 6) ^ 2 + ((7 / 3 : ℚ) * P 3 6) ^ 2 = 4 / 9 := by
  have hp := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 6 6) h.2.1
  have hs (i : Fin 7) : P 6 i = P i 6 :=
    congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M i 6) h.1
  have hi₁ : P 1 6 = P 0 6 := last_column_invariant P h.2.2.2 0
  have hi₂ : P 2 6 = P 1 6 := last_column_invariant P h.2.2.2 1
  have hi₄ : P 4 6 = P 3 6 := last_column_invariant P h.2.2.2 3
  have hi₅ : P 5 6 = P 4 6 := last_column_invariant P h.2.2.2 4
  simp [Matrix.mul_apply, Fin.sum_univ_succ, hs, hi₁, hi₂, hi₄, hi₅, h.2.2.1 6] at hp
  linear_combination (49 / 27 : ℚ) * hp

private theorem orbitAverageMatrix_entry (i j : Fin 7) :
    orbitAverageMatrix i j =
      ((Pi.single j 1 : SlotVector) i + (Pi.single j 1 : SlotVector) (orbit i) +
        (Pi.single j 1 : SlotVector) (orbit (orbit i))) / 3 := by
  rw [orbitAverageMatrix, LinearMap.toMatrix'_apply, average_apply]
  change (1 / 3 : ℚ) *
      ((Pi.single j 1 : SlotVector) i + (Pi.single j 1 : SlotVector) (orbit i) +
        (Pi.single j 1 : SlotVector) (orbit (orbit i))) = _
  ring

private theorem residual_block_sums (P : Matrix (Fin 7) (Fin 7) ℚ) :
    (residual P 0 0 + residual P 0 1 + residual P 0 2 = 0) ∧
      (residual P 0 3 + residual P 0 4 + residual P 0 5 = 0) := by
  have at₀ := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 0 0) (residual_average_zero P)
  have at₃ := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 0 3) (residual_average_zero P)
  simp [Matrix.mul_apply, Fin.sum_univ_succ, orbitAverageMatrix_entry, orbit, Pi.single_apply] at at₀ at₃
  constructor
  · linear_combination (3 : ℚ) * at₀
  · linear_combination (3 : ℚ) * at₃

theorem rational_projection_yields_norm_identity (P : Matrix (Fin 7) (Fin 7) ℚ)
    (h : FixedProjection P) :
    ∃ a b x y : ℚ, a ^ 2 + b ^ 2 = 4 / 9 ∧
      (1 - a ^ 2) * (1 - b ^ 2) = x ^ 2 + 3 * y ^ 2 := by
  let a := (7 / 3 : ℚ) * P 0 6
  let b := (7 / 3 : ℚ) * P 3 6
  let Q := residual P
  have hdiag : Q 0 0 = 1 - a ^ 2 := residual_height P h 0
  have hsym (i j : Fin 7) : Q j i = Q i j :=
    congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M i j) (residual_symmetric P h)
  have h₁ : Q 1 2 = Q 0 1 := residual_invariant P h 0 1
  have h₂ : Q 2 0 = Q 1 2 := residual_invariant P h 1 2
  have heq : Q 0 2 = Q 0 1 := (hsym 0 2).symm.trans (h₂.trans h₁)
  have heights : a ^ 2 + b ^ 2 = 4 / 9 := rational_height_relation P h
  obtain ⟨first, cross⟩ := residual_block_sums P
  change Q 0 0 + Q 0 1 + Q 0 2 = 0 at first
  have within : (1 - a ^ 2) + 2 * Q 0 1 = 0 := by
    rw [hdiag, heq] at first
    linear_combination first
  have hs := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 0 0) (residual_square P h)
  change (Q * Q) 0 0 = ((7 / 3 : ℚ) • Q) 0 0 at hs
  have hzero : Q 0 6 = 0 := residual_axial P 0
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.smul_apply,
    smul_eq_mul, hsym 0, hdiag] at hs
  change (1 - a ^ 2) * (1 - a ^ 2) + (Q 0 1 * Q 0 1 +
    (Q 0 2 * Q 0 2 + (Q 0 3 * Q 0 3 + (Q 0 4 * Q 0 4 +
      (Q 0 5 * Q 0 5 + (Q 0 6 * Q 0 6 + 0)))))) =
    7 / 3 * (1 - a ^ 2) at hs
  rw [heq, hzero] at hs
  have rowSq : (1 - a ^ 2) ^ 2 + 2 * Q 0 1 ^ 2 + Q 0 3 ^ 2 +
      Q 0 4 ^ 2 + Q 0 5 ^ 2 = (7 / 3) * (1 - a ^ 2) := by
    linear_combination hs
  refine ⟨a, b, Q 0 3, (Q 0 4 - Q 0 5) / 3, heights, ?_⟩
  exact norm_from_residual_row a b (Q 0 3) (Q 0 4) (Q 0 5) (Q 0 1)
    heights within cross rowSq

end D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle
