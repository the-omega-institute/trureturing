/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/GapArithmetic
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integer incidence bounds and irrationality give a quantitative two-square deficit. -/

import OmegaBuild.Commands
import D5.S3.Arith.AbsoluteValues.Heights.Hadamard
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

compile_only_with_mathlib

/-! # Quantitative two-square deficit -/

open scoped BigOperators Matrix
open Matrix Set

namespace OctagonReconstruction

/-- The quantitative deficit for a system with at most `m` incidence coordinates. -/
noncomputable def incidenceGap (m : ℕ) : ℝ :=
  (Real.sqrt 2 - 1) / (4 * ((m : ℝ) + 1)^2 * (4 : ℝ)^m)

theorem incidenceGap_pos (m : ℕ) : 0 < incidenceGap m := by
  have ht : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact div_pos (sub_pos.mpr ht) (by positivity)

private noncomputable def castMatrix {R I : Type*} (a : Matrix R I ℤ) : Matrix R I ℝ :=
  a.map Int.cast

private def polytope {R I : Type*} [Fintype I] (a : Matrix R I ℤ) : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ (∀ r, ∑ i, (a r i : ℝ) * x i = 0)}

private theorem polytope_compact {R I : Type*} [Fintype I] (a : Matrix R I ℤ) :
    IsCompact (polytope a) := by
  classical
  have hBox : IsCompact (Icc (0 : I → ℝ) 1) := isCompact_Icc
  have hSum : IsClosed {x : I → ℝ | (∑ i, x i) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hKer : IsClosed {x : I → ℝ | ∀ r, ∑ i, (a r i : ℝ) * x i = 0} := by
    rw [show {x : I → ℝ | ∀ r, ∑ i, (a r i : ℝ) * x i = 0} =
      ⋂ r, {x : I → ℝ | ∑ i, (a r i : ℝ) * x i = 0} by ext; simp]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  convert hBox.inter_right (hSum.inter hKer) using 1
  ext x
  change ((∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ (∀ r, ∑ i, (a r i : ℝ) * x i = 0)) ↔
    ((∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1)) ∧ (∑ i, x i) = 1 ∧
      (∀ r, ∑ i, (a r i : ℝ) * x i = 0)
  constructor
  · rintro ⟨hx, hsum, hker⟩
    refine ⟨⟨hx, fun i => ?_⟩, hsum, hker⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
  · rintro ⟨⟨hx, _⟩, hsum, hker⟩
    exact ⟨hx, hsum, hker⟩

private theorem polytope_convex {R I : Type*} [Fintype I] (a : Matrix R I ℤ) :
    Convex ℝ (polytope a) := by
  intro x hx y hy c d hc hd hcd
  obtain ⟨hx, hsx, hkx⟩ := hx
  obtain ⟨hy, hsy, hky⟩ := hy
  refine ⟨fun i => add_nonneg (mul_nonneg hc (hx i)) (mul_nonneg hd (hy i)), ?_, ?_⟩
  · change (∑ i, (c * x i + d * y i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsx, hsy]
    simpa using hcd
  · intro r
    change (∑ i, (a r i : ℝ) * (c * x i + d * y i)) = 0
    simp only [mul_add, mul_left_comm (a _ _ : ℝ) c, mul_left_comm (a _ _ : ℝ) d,
      Finset.sum_add_distrib, ← Finset.mul_sum, hkx, hky, mul_zero, add_zero]

/-- A zero-sum kernel perturbation supported where an extreme point is positive must vanish. -/
private theorem extreme_kernel_direction {R I : Type*} [Fintype I] (a : Matrix R I ℤ)
    {x : I → ℝ} (hx : x ∈ (polytope a).extremePoints ℝ)
    (w : I → ℝ) (hw : ∀ i, x i = 0 → w i = 0) (hws : (∑ i, w i) = 0)
    (hwk : ∀ r, (∑ i, (a r i : ℝ) * w i) = 0) : w = 0 := by
  classical
  obtain ⟨⟨hxn, hxs, hxk⟩, hext⟩ := mem_extremePoints_iff_left.mp hx
  let s := (∑ i, |w i| / x i)
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hxn i)
  let d := (1 + s)⁻¹
  have hd : 0 < d := inv_pos.mpr (by linarith)
  have hb (i : I) : d * |w i| ≤ x i := by
    by_cases hi : x i = 0
    · simp [hi, hw i hi]
    have hxi : 0 < x i := lt_of_le_of_ne (hxn i) (Ne.symm hi)
    have hterm : |w i| / x i ≤ s := Finset.single_le_sum
      (fun j _ => div_nonneg (abs_nonneg _) (hxn j)) (Finset.mem_univ i)
    have hterm' : |w i| ≤ (1 + s) * x i :=
      (div_le_iff₀ hxi).mp (hterm.trans (by linarith))
    change (1 + s)⁻¹ * |w i| ≤ x i
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ (by linarith : 0 < 1 + s)).2 (by simpa [mul_comm] using hterm')
  let y i := x i + d * w i
  let z i := x i - d * w i
  have hy : y ∈ polytope a := by
    refine ⟨fun i => ?_, ?_, fun r => ?_⟩
    · have := mul_le_mul_of_nonneg_left (neg_le_abs (w i)) hd.le
      dsimp [y]
      linarith [hb i]
    · simp [y, Finset.sum_add_distrib, ← Finset.mul_sum, hxs, hws]
    · simp [y, mul_add, mul_left_comm (a _ _ : ℝ) d, Finset.sum_add_distrib,
        ← Finset.mul_sum, hxk, hwk]
  have hz : z ∈ polytope a := by
    refine ⟨fun i => ?_, ?_, fun r => ?_⟩
    · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (le_abs_self (w i)) hd.le).trans (hb i))
    · simp [z, Finset.sum_sub_distrib, ← Finset.mul_sum, hxs, hws]
    · simp [z, mul_sub, mul_left_comm (a _ _ : ℝ) d, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hxk, hwk]
  have hyx : y = x := hext y hy z hz ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by
    ext i
    change (1/2 : ℝ) * (x i + d * w i) + (1/2 : ℝ) * (x i - d * w i) = x i
    ring⟩
  ext i
  have hi : x i + d * w i = x i := congrFun hyx i
  have hm : d * w i = 0 := by linarith
  exact (mul_eq_zero.mp hm).resolve_left hd.ne'

private theorem sum_positive_support {I : Type*} [Fintype I] {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) {A : Type*} [AddCommMonoid A] (f : I → A)
    (hf : ∀ i, x i = 0 → f i = 0) :
    (∑ i : {i // 0 < x i}, f i) = ∑ i, f i := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => 0 < x i) (fun _ => by simp) f]
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro i hi hif
  exact hf i (le_antisymm (le_of_not_gt fun h => hif (Finset.mem_filter.mpr ⟨hi, h⟩)) (hx i))

private theorem exists_independent_rows {R : Type*} [Fintype R] {n : ℕ}
    (a : Matrix R (Fin n) ℝ) (ha : Function.Injective a.mulVec) :
    ∃ e : Fin n ↪ R, ((a.submatrix e id).det ≠ 0) := by
  classical
  obtain ⟨J, f, hf, hspan, hli⟩ := exists_linearIndependent' ℝ a.row
  letI : Finite J := Finite.of_injective f hf
  letI : Fintype J := Fintype.ofFinite J
  have hrank : a.rank = n := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj (show Function.Injective a.mulVecLin from ha),
      Module.finrank_pi, Fintype.card_fin]
  have hcard : Fintype.card J = n := by
    rw [← finrank_span_eq_card hli, hspan, ← a.rank_eq_finrank_span_row, hrank]
  let e : Fin n ≃ J := (Fintype.equivFinOfCardEq hcard).symm
  let i : Fin n ↪ R := ⟨f ∘ e, hf.comp e.injective⟩
  refine ⟨i, ?_⟩
  have hli' : LinearIndependent ℝ (a.submatrix i id).row := hli.comp e e.injective
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli'))

private theorem abs_det_submatrix_le {R I : Type*} [Fintype R]
    (a : Matrix R I ℤ) (ha : ∀ j, (∑ r, (a r j : ℝ)^2) ≤ 4) {n : ℕ}
    (r : Fin n ↪ R) (col : Fin n → I) :
    |((a.submatrix r col).det : ℝ)| ≤ (2 : ℝ)^n := by
  classical
  let b := (castMatrix a).submatrix r col
  have hgram := Matrix.det_mul_transpose_self_le_prod bᵀ
  have hdet : b.det = ((a.submatrix r col).det : ℝ) := by
    rw [Int.cast_det]
    rfl
  have hcol (j : Fin n) : (bᵀ.row j ⬝ᵥ bᵀ.row j) ≤ 4 := by
    simp only [dotProduct, row, transpose_apply, Matrix.submatrix_apply, castMatrix,
      Matrix.map_apply, ← pow_two]
    calc
      _ ≤ ∑ i : R, (a i (col j) : ℝ)^2 := by
        calc
          _ = ∑ i ∈ Finset.univ.map r, (a i (col j) : ℝ)^2 :=
            (Finset.sum_map _ _ _).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => sq_nonneg _)
      _ ≤ 4 := ha _
  have hprod : (∏ j : Fin n, bᵀ.row j ⬝ᵥ bᵀ.row j) ≤ (4 : ℝ)^n := by
    calc
      _ ≤ ∏ _ : Fin n, (4 : ℝ) := Finset.prod_le_prod₀
        (fun j _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun j _ => hcol j)
      _ = _ := by simp
  have hsquare : b.det ^ 2 ≤ (4 : ℝ)^n := by
    simpa only [Matrix.det_mul, Matrix.transpose_transpose, Matrix.det_transpose, pow_two] using
      hgram.trans hprod
  have hsquare' : |b.det| ^ 2 ≤ ((2 : ℝ)^n)^2 := by
    rw [pow_abs, abs_of_nonneg (sq_nonneg _), ← pow_mul, mul_comm n, pow_mul]
    norm_num
    exact hsquare
  rw [← hdet]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsquare'

private theorem cofactors_kernel {n : ℕ} (b : Matrix (Fin n) (Fin (n+1)) ℤ) (i : Fin n) :
    (∑ j, b i j * ((-1 : ℤ) ^ j.val * (b.submatrix id j.succAbove).det)) = 0 := by
  let c : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := fun k j => Fin.cases (b i j) (fun r => b r j) k
  have hzero : c.det = 0 := Matrix.det_zero_of_row_eq
    (i.succ_ne_zero.symm) (funext fun j => by simp [c])
  have hsub (j : Fin (n+1)) : c.submatrix Fin.succ j.succAbove = b.submatrix id j.succAbove := by
    ext r k
    change Fin.cases (b i (j.succAbove k)) (fun p => b p (j.succAbove k)) r.succ =
      b r (j.succAbove k)
    exact Fin.cases_succ r
  rw [Matrix.det_succ_row_zero] at hzero
  have hrow (j : Fin (n+1)) : c 0 j = b i j := by simp [c]
  simp only [hsub, hrow] at hzero
  simpa only [mul_assoc, mul_left_comm (b i _)] using hzero

private theorem integral_extreme_ray {R I : Type*} [Fintype R] [Fintype I]
    (a : Matrix R I ℤ) (ha : ∀ j, (∑ r, (a r j : ℝ)^2) ≤ 4)
    {x : I → ℝ} (hx : x ∈ (polytope a).extremePoints ℝ) :
    ∃ (p : I → ℤ) (t : ℝ), 0 < t ∧ (∀ i, (p i : ℝ) = t * x i) ∧
      (∑ i, (p i : ℝ)) ≤ ((Fintype.card R : ℝ) + 1) * (2 : ℝ)^Fintype.card R := by
  classical
  obtain ⟨hxn, hxs, hxk⟩ := extremePoints_subset hx
  let S := {i // 0 < x i}
  have hS : Nonempty S := by
    by_contra! h
    have hz (i : I) : x i = 0 := le_antisymm
      (le_of_not_gt fun hi => h.false ⟨i, hi⟩) (hxn i)
    simp [hz] at hxs
  letI : Nonempty S := hS
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero : Fintype.card S ≠ 0)
  let e : Fin (n+1) ≃ S := (Fintype.equivFinOfCardEq hn).symm
  let y (j : Fin (n+1)) := x (e j)
  let A : Matrix R (Fin (n+1)) ℤ := a.submatrix id (fun j => (e j).val)
  have hy₀ (j : Fin (n+1)) : 0 < y j := (e j).property
  have hys : (∑ j, y j) = 1 :=
    ((Fintype.sum_equiv e _ _ fun _ => rfl).trans
      (sum_positive_support hxn x fun _ h => h)).trans hxs
  have hyk (r : R) : (∑ j, (A r j : ℝ) * y j) = 0 :=
    ((Fintype.sum_equiv e _ _ fun _ => rfl).trans
      (sum_positive_support hxn (fun i => (a r i : ℝ) * x i) fun i h => by rw [h, mul_zero])).trans
      (hxk r)
  have hker (w : Fin (n+1) → ℝ) (hws : (∑ j, w j) = 0)
      (hwk : ∀ r, (∑ j, (A r j : ℝ) * w j) = 0) : w = 0 := by
    let v (i : I) : ℝ := if hi : 0 < x i then w (e.symm ⟨i, hi⟩) else 0
    have hv (j : Fin (n+1)) : v (e j) = w j := by simp [v, (e j).property]
    have hvz (i : I) (hi : x i = 0) : v i = 0 := by simp [v, hi]
    have hvs : (∑ i, v i) = 0 := by
      rw [← sum_positive_support hxn v hvz, ← Fintype.sum_equiv e (fun j => v (e j)) _ (fun _ => rfl)]
      simp only [hv, hws]
    have hvk (r : R) : (∑ i, (a r i : ℝ) * v i) = 0 := by
      rw [← sum_positive_support hxn _ (fun i hi => by rw [hvz i hi, mul_zero])]
      rw [← Fintype.sum_equiv e (fun j => (A r j : ℝ) * v (e j)) _
        (fun _ => rfl)]
      simp only [hv, hwk]
    have he := extreme_kernel_direction a hx v hvz hvs hvk
    funext j
    exact (hv j).symm.trans (congrFun he (e j))
  have hline (w : Fin (n+1) → ℝ) (hwk : ∀ r, (∑ j, (A r j : ℝ) * w j) = 0) :
      w = (∑ j, w j) • y := by
    let d := ∑ j, w j
    suffices w - d • y = 0 from sub_eq_zero.mp this
    refine hker _ ?_ (fun r => ?_)
    · change (∑ j, (w j - d * y j)) = 0
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hys, d]
    · change (∑ j, (A r j : ℝ) * (w j - d * y j)) = 0
      simp [mul_sub, Finset.sum_sub_distrib, mul_left_comm (A _ _ : ℝ) d,
        ← Finset.mul_sum, hwk, hyk]
  let C : Matrix R (Fin n) ℝ := (castMatrix A).submatrix id Fin.succ
  have hinj : Function.Injective C.mulVec := by
    intro u v huv
    let w : Fin (n+1) → ℝ := Fin.cons 0 (u-v)
    have hwk (r : R) : (∑ j, (A r j : ℝ) * w j) = 0 := by
      rw [Fin.sum_univ_succ]
      have he := congrFun (show C *ᵥ (u-v) = 0 by rw [Matrix.mulVec_sub, huv, sub_self]) r
      simpa [w, C, castMatrix, Matrix.mulVec, dotProduct] using he
    have h := hline w hwk
    have hzero : (∑ j, w j) = 0 := by
      have he : 0 = (∑ j, w j) * y 0 := congrFun h 0
      exact (mul_eq_zero.mp he.symm).resolve_right (hy₀ 0).ne'
    simp [hzero] at h
    funext j
    have hj : u j - v j = 0 := congrFun h j.succ
    exact sub_eq_zero.mp hj
  obtain ⟨r, hr⟩ := exists_independent_rows C hinj
  have hnR : n ≤ Fintype.card R := by
    simpa using Fintype.card_le_of_injective r r.injective
  let B : Matrix (Fin n) (Fin (n+1)) ℤ := A.submatrix r id
  let z (j : Fin (n+1)) : ℤ := (-1 : ℤ) ^ j.val * (B.submatrix id j.succAbove).det
  have hzker (i : Fin n) : (∑ j, (B i j : ℝ) * (z j : ℝ)) = 0 := by
    exact_mod_cast cofactors_kernel B i
  have hzone : (z 0 : ℝ) ≠ 0 := by
    convert hr using 1
    simp [z, B, C, castMatrix, Int.cast_det, Matrix.submatrix_submatrix]
    rfl
  have hzscale (j : Fin (n+1)) : (z j : ℝ) = ((z 0 : ℝ) / y 0) * y j := by
    let d := (z 0 : ℝ) / y 0
    let w (j : Fin (n+1)) : ℝ := (z j : ℝ) - d * y j
    have hw0 : w 0 = 0 := by
      simp [w, d, div_mul_cancel₀ _ (hy₀ 0).ne']
    have hwmul : (C.submatrix r id) *ᵥ (fun j => w j.succ) = 0 := by
      funext i
      have hsum : ∑ j, (B i j : ℝ) * w j = 0 := by
        simp [w, mul_sub, mul_left_comm (B _ _ : ℝ) d, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hzker, show (∑ j, (B i j : ℝ) * y j) = 0 from hyk (r i)]
      simpa [Fin.sum_univ_succ, hw0, C, B, castMatrix, Matrix.mulVec, dotProduct] using hsum
    have hw : ∀ j, w j = 0 := by
      intro j
      refine Fin.cases hw0 (fun i => ?_) j
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hr hwmul) i
    exact sub_eq_zero.mp (hw j)
  let t := |(z 0 : ℝ)| / y 0
  have ht : 0 < t := div_pos (abs_pos.mpr hzone) (hy₀ 0)
  have hcast (j : Fin (n+1)) : ((|z j| : ℤ) : ℝ) = t * y j := by
    rw [Int.cast_abs, hzscale, abs_mul, abs_div, abs_of_pos (hy₀ 0), abs_of_pos (hy₀ j)]
  have hzbound (j : Fin (n+1)) : ((|z j| : ℤ) : ℝ) ≤ (2 : ℝ)^n := by
    rw [Int.cast_abs]
    have hh := abs_det_submatrix_le a ha r (fun k => (e (j.succAbove k)).val)
    simpa [z, B, A, Matrix.submatrix_submatrix, Function.comp_def, abs_mul, abs_pow] using hh
  let p i : ℤ := if hi : 0 < x i then |z (e.symm ⟨i, hi⟩)| else 0
  have hp (i : I) : (p i : ℝ) = t * x i := by
    by_cases hi : 0 < x i
    · simpa [p, hi, y] using hcast (e.symm ⟨i, hi⟩)
    have hxi : x i = 0 := le_antisymm (le_of_not_gt hi) (hxn i)
    simp [p, hi, hxi]
  refine ⟨p, t, ht, hp, ?_⟩
  calc
    (∑ i, (p i : ℝ)) = ∑ j : Fin (n+1), ((|z j| : ℤ) : ℝ) := by
      rw [← sum_positive_support hxn _ (fun i hi => by simp [hp, hi])]
      refine (Fintype.sum_equiv e _ _ fun j => ?_).symm
      simp [p, (e j).property]
    _ ≤ ∑ _ : Fin (n+1), (2 : ℝ)^n := Finset.sum_le_sum fun j _ => hzbound j
    _ = ((n : ℝ) + 1) * (2 : ℝ)^n := by simp [nsmul_eq_mul, Nat.cast_add]
    _ ≤ _ := by
      apply mul_le_mul
      · exact add_le_add_left (by exact_mod_cast hnR : (n : ℝ) ≤ Fintype.card R) _
      · exact pow_le_pow_right₀ (by norm_num) hnR
      · positivity
      · positivity

private theorem pell_product {A D : ℤ} (hM : 0 < (A : ℝ) + Real.sqrt 2 * D) :
    1 ≤ |(A : ℝ) - Real.sqrt 2 * D| * ((A : ℝ) + Real.sqrt 2 * D) := by
  have ht2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : ((A : ℝ) - Real.sqrt 2 * D) * ((A : ℝ) + Real.sqrt 2 * D) =
      (A : ℝ)^2 - 2 * (D : ℝ)^2 := by nlinarith
  have hn : A ^ 2 - 2 * D ^ 2 ≠ 0 := by
    intro h
    have hr : (A : ℝ)^2 - 2 * (D : ℝ)^2 = 0 := by exact_mod_cast h
    have hroot := (mul_eq_zero.mp (hmul.trans hr)).resolve_right hM.ne'
    by_cases hd : D = 0
    · simp [hd] at hroot hM
      linarith
    have hir : Irrational ((D : ℝ) * Real.sqrt 2) := irrational_sqrt_two.intCast_mul hd
    exact (hir.ne_int A) (by linarith)
  have habs : (1 : ℤ) ≤ |A ^ 2 - 2 * D ^ 2| := by
    have := abs_pos.mpr hn
    omega
  rw [← abs_of_pos hM, ← abs_mul, hmul]
  exact_mod_cast habs

private theorem integral_two_square_deficit {I : Type*} [Fintype I] (m : ℕ)
    (axial : I → Bool) (v : I → ℝ) (p : I → ℤ) (hpn : ∀ i, 0 ≤ p i)
    (hpsum : (∑ i, (p i : ℝ)) ≤ ((m : ℝ) + 1) * (2 : ℝ)^m)
    (h₁ : (∑ i, (p i : ℝ) * v i) ≤ ∑ i, (p i : ℝ) * (if axial i then 1 else 2))
    (h₂ : (∑ i, (p i : ℝ) * v i) ≤ ∑ i, (p i : ℝ) *
      (if axial i then Real.sqrt 2 else Real.sqrt 2)) :
    (∑ i, (p i : ℝ) * v i) ≤ ((1 + Real.sqrt 2) / 2 - incidenceGap m) *
      ∑ i, (p i : ℝ) * (if axial i then 1 else Real.sqrt 2) := by
  classical
  let A : ℤ := ∑ i, if axial i then p i else 0
  let D : ℤ := ∑ i, if axial i then 0 else p i
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => by split <;> simp [hpn i]
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => by split <;> simp [hpn i]
  let t := Real.sqrt 2
  let M := (A : ℝ) + t * D
  let L := (1 + t) / 2
  let N := ∑ i, (p i : ℝ) * v i
  have ht0 : 0 ≤ t := Real.sqrt_nonneg 2
  have ht2 : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht1 : 1 < t := by nlinarith
  have hsum (r s : ℝ) :
      (∑ i, (p i : ℝ) * (if axial i then r else s)) = r * A + s * D := by
    simp only [A, D, Int.cast_sum, Int.cast_ite, Int.cast_zero, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp [mul_comm]
  have hN₁ : N ≤ (A : ℝ) + 2 * D := by rw [hsum, one_mul] at h₁; exact h₁
  have hN₂ : N ≤ t * A + t * D := by simpa only [hsum] using h₂
  have hmass : (∑ i, (p i : ℝ) * (if axial i then 1 else t)) = M := by rw [hsum, one_mul]
  have hsumAD : (∑ i, (p i : ℝ)) = (A : ℝ) + D := by simpa only [ite_self, mul_one, one_mul] using hsum 1 1
  have hAM : 0 ≤ (A : ℝ) := Int.cast_nonneg_iff.mpr hA
  have hDM : 0 ≤ (D : ℝ) := Int.cast_nonneg_iff.mpr hD
  have hM : 0 ≤ M := by positivity
  change N ≤ (L - incidenceGap m) * _
  rw [hmass]
  rcases hM.eq_or_lt with hm | hm
  · have hDA : (D : ℝ) = 0 := by
      have he : t * (D : ℝ) ≤ 0 := by dsimp [M] at hm; linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right he (by linarith)) hDM
    dsimp [M] at hm
    rw [hDA, mul_zero, add_zero] at hm
    rw [← show 0 = M from by simp [M, hDA, hm.symm], mul_zero]
    simpa [hDA, hm.symm] using hN₁
  have hgap : (t - 1) / 2 * |(A : ℝ) - t * D| ≤ L * M - N := by
    have hcalc₁ : L * M - ((A : ℝ) + 2 * D) = (t - 1) / 2 * ((A : ℝ) - t * D) := by
      dsimp [L, M]
      linear_combination (D : ℝ) * ht2
    have hcalc₂ : L * M - (t * A + t * D) = (t - 1) / 2 * (-((A : ℝ) - t * D)) := by
      dsimp [L, M]
      ring
    rcases le_total 0 ((A : ℝ) - t * D) with h | h
    · rw [abs_of_nonneg h, ← hcalc₁]
      linarith
    · rw [abs_of_nonpos h, ← hcalc₂]
      linarith
  have hpell := pell_product hm
  have hMs : M ≤ t * (((m : ℝ) + 1) * (2 : ℝ)^m) := calc
    _ ≤ t * ((A : ℝ) + D) := by dsimp [M]; nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rwa [← hsumAD]) ht0
  have hMsq : M^2 ≤ 2 * ((m : ℝ) + 1)^2 * (4 : ℝ)^m := by
    have hs := pow_le_pow_left₀ hM hMs 2
    rw [mul_pow, ht2, mul_pow, ← pow_mul, mul_comm m, pow_mul] at hs
    norm_num at hs
    convert hs using 1 <;> ring
  have hpart : incidenceGap m * M ≤ (t - 1) / 2 * |(A : ℝ) - t * D| := by
    apply (le_of_mul_le_mul_right ?_ hm)
    calc
      incidenceGap m * M * M = incidenceGap m * M^2 := by ring
      _ ≤ incidenceGap m * (2 * ((m : ℝ) + 1)^2 * (4 : ℝ)^m) :=
        mul_le_mul_of_nonneg_left hMsq (incidenceGap_pos m).le
      _ = (t - 1) / 2 := by
        dsimp [incidenceGap, t]
        field_simp
        <;> ring
      _ ≤ (t - 1) / 2 * |(A : ℝ) - t * D| * M := by
        rw [mul_assoc]
        exact le_mul_of_one_le_right (by linarith : 0 ≤ (t - 1) / 2) hpell
  linarith

/-- Two simultaneous square bounds for all nonnegative balanced weights give an explicit deficit.
The incidence matrix uses integer rays and each column has Euclidean length at most two. -/
theorem balanced_two_square_deficit {R I : Type*} [Fintype R] [Fintype I]
    (a : Matrix R I ℤ) (ha : ∀ i, (∑ r, (a r i : ℝ)^2) ≤ 4)
    (axial : I → Bool) (v : I → ℝ)
    (h₁ : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∀ r, ∑ i, (a r i : ℝ) * w i = 0) →
      (∑ i, w i * v i) ≤ ∑ i, w i * (if axial i then 1 else 2))
    (h₂ : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∀ r, ∑ i, (a r i : ℝ) * w i = 0) →
      (∑ i, w i * v i) ≤ ∑ i, w i * (if axial i then Real.sqrt 2 else Real.sqrt 2))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hk : ∀ r, ∑ i, (a r i : ℝ) * w i = 0) :
    (∑ i, w i * v i) ≤ ((1 + Real.sqrt 2) / 2 - incidenceGap (Fintype.card R)) *
      ∑ i, w i * (if axial i then 1 else Real.sqrt 2) := by
  classical
  let U := (1 + Real.sqrt 2) / 2 - incidenceGap (Fintype.card R)
  let b (i : I) := if axial i then 1 else Real.sqrt 2
  let C : Set (I → ℝ) := {x | (∑ i, x i * v i) ≤ U * ∑ i, x i * b i}
  have hC : Convex ℝ C := by
    intro x hx y hy c d hc hd _
    change (∑ i, (c*x i+d*y i) * v i) ≤ U * ∑ i, (c*x i+d*y i)*b i
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hx' : (∑ i, x i * v i) ≤ U * ∑ i, x i * b i := hx
    have hy' : (∑ i, y i * v i) ≤ U * ∑ i, y i * b i := hy
    nlinarith [mul_le_mul_of_nonneg_left hx' hc, mul_le_mul_of_nonneg_left hy' hd]
  have hCC : IsClosed C := isClosed_le (by fun_prop) (by fun_prop)
  have hE : (polytope a).extremePoints ℝ ⊆ C := by
    intro x hx
    obtain ⟨hxn, _, hxk⟩ := extremePoints_subset hx
    obtain ⟨p, t, ht, hp, hsize⟩ := integral_extreme_ray a ha hx
    have hpn (i : I) : 0 ≤ p i := Int.cast_nonneg_iff.mp (by rw [hp]; exact mul_nonneg ht.le (hxn i))
    have hpk (r : R) : (∑ i, (a r i : ℝ) * (p i : ℝ)) = 0 := by
      simp [hp, mul_left_comm (a _ _ : ℝ) t, ← Finset.mul_sum, hxk]
    have h := integral_two_square_deficit _ axial v p hpn hsize
      (h₁ (fun i => (p i : ℝ)) (fun i => Int.cast_nonneg_iff.mpr (hpn i)) hpk)
      (h₂ (fun i => (p i : ℝ)) (fun i => Int.cast_nonneg_iff.mpr (hpn i)) hpk)
    change (∑ i, (p i : ℝ) * v i) ≤ U * ∑ i, (p i : ℝ) * b i at h
    simp only [hp, mul_assoc, ← Finset.mul_sum] at h
    change (∑ i, x i * v i) ≤ U * ∑ i, x i * b i
    apply le_of_mul_le_mul_left _ ht
    convert h using 1 <;> ring
  have hP : polytope a ⊆ C := by
    rw [← closure_convexHull_extremePoints (polytope_compact a) (polytope_convex a)]
    exact closure_minimal (convexHull_min hE hC) hCC
  let s := ∑ i, w i
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => hw i
  rcases hs.eq_or_lt with hs | hs
  · have hz : ∀ i, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw i).mp hs.symm i (Finset.mem_univ i)
    simp [hz]
  let u i := w i / s
  have hu : u ∈ polytope a := by
    refine ⟨fun i => div_nonneg (hw i) hs.le, ?_, fun r => ?_⟩
    · simp [u, ← Finset.sum_div, s, hs.ne']
    · simp only [u, mul_div_assoc', ← Finset.sum_div, hk, zero_div]
  have huC := hP hu
  change (∑ i, u i * v i) ≤ U * ∑ i, u i * b i at huC
  simp only [u, div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc] at huC
  exact (div_le_div_iff_of_pos_right hs).mp huC

/-- A finite family of affine inequalities is feasible when every nonnegative balanced
normalized weight has strict negative pairing and the coefficient columns occur in opposite pairs. -/
theorem exists_strict_fit_of_balanced {R I : Type*} [Fintype R] [Fintype I]
    (a : Matrix R I ℤ) (b : I → ℝ)
    (hopp : ∀ i, ∃ j, ∀ r, a r j = -a r i)
    (hbal : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ r, ∑ i, (a r i : ℝ) * w i = 0) → (∑ i, w i * b i) < 0) :
    ∃ u : R → ℝ, ∀ i, b i + ∑ r, u r * (a r i : ℝ) < 0 := by
  classical
  by_cases hi : Nonempty I
  swap
  · exact ⟨0, fun i => False.elim (hi ⟨i⟩)⟩
  let E := (R → ℝ) × ℝ
  let atom (i : I) : E := (fun r => (a r i : ℝ), b i)
  let H := convexHull ℝ (range atom)
  let P : Set E := {x | x.1 = 0 ∧ 0 ≤ x.2}
  have hP : Convex ℝ P := by
    intro x hx y hy l r hl hr _
    change (l • x.1 + r • y.1 = 0) ∧ (0 ≤ l * x.2 + r * y.2)
    exact ⟨by rw [hx.1, hy.1, smul_zero, smul_zero, add_zero],
      add_nonneg (mul_nonneg hl hx.2) (mul_nonneg hr hy.2)⟩
  have hPclosed : IsClosed P :=
    (isClosed_eq continuous_fst continuous_const).inter (isClosed_le continuous_const continuous_snd)
  have hdisj : Disjoint H P := by
    rw [Set.disjoint_left]
    intro x hx hp
    change x ∈ convexHull ℝ (range atom) at hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hnon, hsum, haff⟩ := hx
    rw [affineCombination_eq_centerMass hsum, Finset.centerMass_eq_of_sum_1 _ _ hsum] at haff
    let w' i := if i ∈ s then w i else 0
    have hnorm : (∑ i, w' i) = 1 := by simpa [w'] using hsum
    have hval : (∑ i, w' i • atom i) = x := by simpa [w', ite_smul] using haff
    have hfirst (r : R) : (∑ i, (a r i : ℝ) * w' i) = 0 := by
      let ev : E →+ ℝ :=
        ⟨⟨fun y => y.1 r, rfl⟩, fun _ _ => rfl⟩
      have hpoint (i : I) : ev (w' i • atom i) = (a r i : ℝ) * w' i := by
        change w' i * (a r i : ℝ) = _
        rw [mul_comm]
      have hx : ev x = 0 := by change x.1 r = 0; rw [hp.1]; rfl
      have he : (∑ i, ev (w' i • atom i)) = 0 := by rw [← map_sum, hval, hx]
      simpa only [hpoint] using he
    have hthird : (∑ i, w' i * b i) = x.2 := by
      let ev : E →+ ℝ :=
        ⟨⟨fun y => y.2, rfl⟩, fun _ _ => rfl⟩
      have hpoint (i : I) : ev (w' i • atom i) = w' i * b i := rfl
      have he : (∑ i, ev (w' i • atom i)) = x.2 := by
        rw [← map_sum, hval]
        rfl
      simpa only [hpoint] using he
    have hmem : w' ∈ polytope a := ⟨fun i => by
      by_cases h : i ∈ s
      · simpa [w', h] using hnon i h
      · simp [w', h], hnorm, hfirst⟩
    exact (by simpa [hthird] using hbal w' hmem.1 hmem.2.1 hmem.2.2 : x.2 < 0).not_ge hp.2
  obtain ⟨f, l, r, hfl, hlr, hfr⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) ((Set.finite_range atom).isCompact_convexHull ℝ) hP hPclosed hdisj
  have hr : r < 0 := by simpa using hfr (0 : E) ⟨rfl, le_rfl⟩
  let c := f (0, 1)
  have hc₀ : 0 ≤ c := by
    by_contra! hc
    have hscale := hfr (0, (r - 1) / c) ⟨rfl, div_nonneg_of_nonpos (by linarith) hc.le⟩
    change r < f (0, (r - 1) / c) at hscale
    have hrewrite : f (0, (r - 1) / c) = (r - 1) / c * c := by
      have he : ((0, (r - 1) / c) : E) = ((r - 1) / c) • ((0, 1) : E) := by
        ext <;> simp
      rw [he, map_smul, smul_eq_mul]
    rw [hrewrite, div_mul_cancel₀ _ hc.ne] at hscale
    linarith
  have hneg (i : I) : f (atom i) < 0 :=
    (hfl _ (subset_convexHull ℝ _ (mem_range_self i))).trans (hlr.trans hr)
  have hsplit (v : R → ℝ) (d : ℝ) : f (v, d) = f (v, 0) + d * c := by
    have he : ((v, d) : E) = (v, 0) + d • ((0, 1) : E) := by ext <;> simp
    rw [he, map_add, map_smul, smul_eq_mul]
  have hc : 0 < c := by
    by_contra! hc
    have hcz := le_antisymm hc hc₀
    obtain ⟨i⟩ := hi
    obtain ⟨j, hj⟩ := hopp i
    have hv : ((fun r => (a r j : ℝ)), (0 : ℝ)) =
        -(((fun r => (a r i : ℝ)), (0 : ℝ)) : E) := by
      ext r <;> simp [hj]
    have h₁ := hneg i
    have h₂ := hneg j
    change f ((fun r => (a r i : ℝ)), b i) < 0 at h₁
    change f ((fun r => (a r j : ℝ)), b j) < 0 at h₂
    rw [hsplit, hcz, mul_zero, add_zero] at h₁
    rw [hsplit, hcz, mul_zero, add_zero, hv, map_neg] at h₂
    linarith
  let u (r : R) := f (Pi.single r 1, 0) / c
  refine ⟨u, fun i => ?_⟩
  have hlinear : f ((fun r => (a r i : ℝ)), 0) = ∑ r, (a r i : ℝ) * f (Pi.single r 1, 0) := by
    have he : (((fun r => (a r i : ℝ)), 0) : E) =
        ∑ r, (a r i : ℝ) • ((Pi.single r 1, 0) : E) := by
      ext r
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq']
      · simp [Prod.snd_sum]
    conv_lhs => rw [he]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hh := hneg i
  change f ((fun r => (a r i : ℝ)), b i) < 0 at hh
  rw [hsplit, hlinear] at hh
  apply (mul_lt_mul_iff_left₀ hc).mp
  rw [add_mul, Finset.sum_mul, zero_mul]
  have hv (r : R) : u r * (a r i : ℝ) * c = (a r i : ℝ) * f (Pi.single r 1, 0) := by
    dsimp [u]
    rw [mul_right_comm, div_mul_cancel₀ _ hc.ne', mul_comm]
  simp_rw [hv]
  linarith


end OctagonReconstruction
