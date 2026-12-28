/- GID: D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction
   mirror-E: none(waiver:symbolic-identification)
   anchors: []
   utility: none
   digest: Hyperplane identification of positively oriented affine maps with orthogonal columns. -/

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Matrix

namespace D5.S3.LinearAlgebra.Matrix.OrthogonalAffineRestriction

variable {I K : Type*} [Fintype I] [DecidableEq I]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Matrix and offset of an affine map in the fixed coordinates. -/
abbrev Coefficients (I K : Type*) := Matrix I I K × (I → K)

/-- Positive determinant and pairwise orthogonal columns. -/
def Admissible (P : Coefficients I K) : Prop :=
  0 < P.1.det ∧ (P.1ᵀ * P.1).IsDiag

/-- Evaluation of the affine map. -/
def evaluate (P : Coefficients I K) (p : I → K) : I → K :=
  P.1 *ᵥ p + P.2

/-- The points with specified value of the normal functional. -/
def hyperplane (n : I → K) (c : K) : Set (I → K) :=
  {p | n ⬝ᵥ p = c}

/-- Agreement on these points forces equality of admissible maps. -/
def Identifies (S : Set (I → K)) : Prop :=
  ∀ P Q : Coefficients I K, Admissible P → Admissible Q →
    Set.EqOn (evaluate P) (evaluate Q) S → P = Q

/-- The number of nonzero coordinates of the normal in the fixed basis. -/
noncomputable def supportCount (n : I → K) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => n i ≠ 0)).card

omit [DecidableEq I] [IsStrictOrderedRing K] in
private theorem support_three (n : I → K) : 3 ≤ supportCount n ↔
    ∃ a b c, n a ≠ 0 ∧ n b ≠ 0 ∧ n c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  unfold supportCount
  rw [show 3 ≤ (Finset.univ.filter (fun i => n i ≠ 0)).card ↔
      2 < (Finset.univ.filter (fun i => n i ≠ 0)).card by omega]
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    (Finset.two_lt_card_iff (s := Finset.univ.filter (fun i => n i ≠ 0)))

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem one_add_outer_det (w n : I → K) :
    ((1 : Matrix I I K) + vecMulVec w n).det = 1 + n ⬝ᵥ w := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]

omit [DecidableEq I] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem outer_mulVec (w n x : I → K) :
    vecMulVec w n *ᵥ x = (n ⬝ᵥ x) • w := by
  ext i
  rw [vecMulVec_mulVec]
  change w i * (n ⬝ᵥ x) = (n ⬝ᵥ x) * w i
  exact mul_comm _ _

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem gram_update (A : Matrix I I K) (w n : I → K) (i j : I) :
    ((A + vecMulVec w n)ᵀ * (A + vecMulVec w n)) i j =
      (Aᵀ * A) i j + (w ᵥ* A) i * n j + n i * (w ᵥ* A) j +
        (w ⬝ᵥ w) * n i * n j := by
  rw [transpose_add, transpose_vecMulVec, add_mul, mul_add, mul_add,
    mul_vecMulVec, vecMulVec_mul, vecMulVec_mul_vecMulVec]
  rw [show Aᵀ *ᵥ w = w ᵥ* A by rw [← vecMul_transpose, transpose_transpose]]
  simp only [Matrix.add_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem collapse {n u : I → K} (h : 3 ≤ supportCount n)
    (hpair : ∀ i j, i ≠ j → u i * n j + n i * u j = 0) : u = 0 := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (support_three n).mp h
  have relation (i j : I) (hi : n i ≠ 0) (hj : n j ≠ 0) (hne : i ≠ j) :
      u i / n i + u j / n j = 0 := by
    field_simp [hi, hj]
    linarith [hpair i j hne]
  have hz : u a / n a = 0 := by
    linarith [relation a b ha hb hab, relation a c ha hc hac, relation b c hb hc hbc]
  have hua : u a = 0 := by
    calc
      _ = (u a / n a) * n a := (div_mul_cancel₀ _ ha).symm
      _ = 0 := by rw [hz, zero_mul]
  funext i
  change u i = 0
  by_cases hi : i = a
  · simpa [hi] using hua
  · have hp := hpair i a hi
    simp only [hua, mul_zero, add_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_right ha

private def reflect (w : I → K) : Matrix I I K :=
  1 + vecMulVec w ((-2 / (w ⬝ᵥ w)) • w)

private theorem det_reflect {w : I → K} (hw : w ≠ 0) : (reflect w).det = -1 := by
  have hd : w ⬝ᵥ w ≠ 0 := by simpa [dotProduct_self_eq_zero] using hw
  rw [reflect, one_add_outer_det, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hd]
  ring

private theorem admissible_update_rigid (A : Matrix I I K) (w n : I → K)
    (hA : 0 < A.det ∧ (Aᵀ * A).IsDiag)
    (hB : 0 < (A + vecMulVec w n).det ∧
      ((A + vecMulVec w n)ᵀ * (A + vecMulVec w n)).IsDiag)
    (hn : 3 ≤ supportCount n) : w = 0 := by
  let s := w ⬝ᵥ w
  let u : I → K := (w ᵥ* A) + (s / 2) • n
  have pair : ∀ i j, i ≠ j → u i * n j + n i * u j = 0 := by
    intro i j hij
    have h : ((A + vecMulVec w n)ᵀ * (A + vecMulVec w n)) i j = 0 := hB.2 hij
    have ha : (Aᵀ * A) i j = 0 := hA.2 hij
    rw [gram_update, ha, zero_add] at h
    simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, s]
    linear_combination h
  have hu := collapse hn pair
  by_contra hw
  have hs : s ≠ 0 := by simpa [s, dotProduct_self_eq_zero] using hw
  have uv (i : I) : (w ᵥ* A) i = -(s / 2) * n i := by
    have hh := congrFun hu i
    simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
    linarith
  have eq_reflection : A + vecMulVec w n = reflect w * A := by
    rw [reflect, add_mul, one_mul, vecMulVec_mul, smul_vecMul]
    congr 1
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, uv]
    change n i = (-2 / s) * (-(s / 2) * n i)
    field_simp [hs]
  have hb := hB.1
  rw [eq_reflection, det_mul, det_reflect hw] at hb
  linarith [hA.1]

private theorem matrix_update_of_agree {n : I → K} {c : K} (hn : n ≠ 0)
    (P Q : Coefficients I K) (h : Set.EqOn (evaluate P) (evaluate Q) (hyperplane n c)) :
    ∃ w, Q.1 = P.1 + vecMulVec w n := by
  obtain ⟨k, hk⟩ : ∃ k, n k ≠ 0 := by
    by_contra! hzero
    exact hn (funext hzero)
  let r : I → K := Pi.single k (n k)⁻¹
  have hr : n ⬝ᵥ r = 1 := by simp [r, dotProduct_single, hk]
  let D := Q.1 - P.1
  let w := D *ᵥ r
  have level (x : I → K) (hx : n ⬝ᵥ x = c) : D *ᵥ x = P.2 - Q.2 := by
    have he := h hx
    funext i
    have he_i := congrFun he i
    simp only [evaluate, Pi.add_apply] at he_i
    simp only [D, sub_mulVec, Pi.sub_apply]
    linarith
  have h0 := level (c • r) (by simp [dotProduct_smul, hr])
  have diff : D = vecMulVec w n := by
    ext i j
    have h_n : n ⬝ᵥ (Pi.single j 1 + (c - n j) • r) = c := by
      rw [dotProduct_add, dotProduct_single, dotProduct_smul, hr]
      simp
    have hi := congrFun (level (Pi.single j 1 + (c - n j) • r) h_n) i
    have h0i := congrFun h0 i
    simp only [mulVec_add, mulVec_smul, mulVec_single_one, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, col] at hi h0i
    change D i j = w i * n j
    change D i j + (c - n j) * w i = _ at hi
    change c * w i = _ at h0i
    linear_combination hi - h0i
  exact ⟨w, by simpa [D, sub_eq_iff_eq_add, add_comm] using diff⟩

private theorem rigid_hyperplane {n : I → K} (hn : 3 ≤ supportCount n) (c : K) :
    Identifies (hyperplane n c) := by
  intro P Q hP hQ h
  have hn0 : n ≠ 0 := by
    obtain ⟨i, _, _, hi, _⟩ := (support_three n).mp hn
    intro hzero
    exact hi (congrFun hzero i)
  obtain ⟨w, hw⟩ := matrix_update_of_agree hn0 P Q h
  have hQ' : 0 < (P.1 + vecMulVec w n).det ∧
      ((P.1 + vecMulVec w n)ᵀ * (P.1 + vecMulVec w n)).IsDiag := by
    simpa [Admissible, hw] using hQ
  have hw0 := admissible_update_rigid P.1 w n hP hQ' hn
  have hmat : Q.1 = P.1 := by simp [hw, hw0]
  obtain ⟨i, _, _, hi, _⟩ := (support_three n).mp hn
  have hmem : Pi.single i (c / n i) ∈ hyperplane n c := by
    change n ⬝ᵥ Pi.single i (c / n i) = c
    rw [dotProduct_single, mul_div_cancel₀ _ hi]
  have he := h hmem
  simp only [evaluate, hmat] at he
  exact Prod.ext hmat.symm (add_left_cancel he)

private theorem collision_of_update (n w : I → K) (c : K) (hn : n ≠ 0) (hw : w ≠ 0)
    (hdet : 0 < 1 + n ⬝ᵥ w)
    (hoff : ∀ i j, i ≠ j →
      w i * n j + n i * w j + (w ⬝ᵥ w) * n i * n j = 0) :
    ¬ Identifies (hyperplane n c) := by
  intro h
  let P : Coefficients I K := (1, 0)
  let Q : Coefficients I K := (1 + vecMulVec w n, (-c) • w)
  have hP : Admissible P := by
    simp [Admissible, P, isDiag_one]
  have hQ : Admissible Q := by
    refine ⟨by simpa only [Q, one_add_outer_det] using hdet, ?_⟩
    intro i j hij
    change (((1 : Matrix I I K) + vecMulVec w n)ᵀ * (1 + vecMulVec w n)) i j = 0
    rw [gram_update, transpose_one, one_mul, one_apply_ne hij, zero_add, vecMul_one]
    exact hoff i j hij
  have hfit : Set.EqOn (evaluate P) (evaluate Q) (hyperplane n c) := by
    intro x hx
    change n ⬝ᵥ x = c at hx
    simp only [evaluate, P, Q, one_mulVec, add_zero, add_mulVec, outer_mulVec, hx]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have he : (1 : Matrix I I K) = 1 + vecMulVec w n := congrArg Prod.fst (h P Q hP hQ hfit)
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! hh
    exact hw (funext hh)
  obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
    by_contra! hh
    exact hn (funext hh)
  have heij := congrArg (fun A : Matrix I I K => A i j) he
  simp only [Matrix.add_apply, vecMulVec_apply] at heij
  exact mul_ne_zero hi hj (by linarith)

private theorem one_axis_collision (n : I → K) (c : K) (i : I) (hi : n i ≠ 0)
    (hzero : ∀ j, j ≠ i → n j = 0) : ¬ Identifies (hyperplane n c) := by
  let w : I → K := Pi.single i (n i)⁻¹
  have hn : n ≠ 0 := fun h => hi (congrFun h i)
  have hw : w ≠ 0 := by
    intro h
    have he := congrFun h i
    simp only [w, Pi.single_eq_same, Pi.zero_apply, inv_eq_zero] at he
    exact hi he
  refine collision_of_update n w c hn hw ?_ ?_
  · simp [w, dotProduct_single, hi]
  · intro p q hpq
    by_cases hp : p = i
    · subst p
      simp [w, hzero q hpq.symm, Pi.single_eq_of_ne hpq.symm]
    · simp [w, hzero p hp, Pi.single_eq_of_ne hp]

private theorem two_axis_collision (n : I → K) (c : K) (i j : I)
    (hi : n i ≠ 0) (hj : n j ≠ 0) (hij : i ≠ j)
    (hzero : ∀ k, k ≠ i → k ≠ j → n k = 0) : ¬ Identifies (hyperplane n c) := by
  let den : K := 4 * n i ^ 2 + n j ^ 2
  have hden : 0 < den := add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (sq_pos_of_ne_zero hi))
    (sq_nonneg _)
  let w : I → K := Pi.single i (-2 * n i / den) + Pi.single j (n j / den)
  have wi : w i = -2 * n i / den := by
    simp [w, Pi.single_eq_of_ne hij]
  have wj : w j = n j / den := by
    simp [w, Pi.single_eq_of_ne hij.symm]
  have wz (k : I) (hki : k ≠ i) (hkj : k ≠ j) : w k = 0 := by
    simp [w, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  have hn : n ≠ 0 := fun h => hi (congrFun h i)
  have hw : w ≠ 0 := by
    intro h
    have he := congrFun h i
    rw [wi] at he
    exact div_ne_zero (mul_ne_zero (by norm_num) hi) (ne_of_gt hden) he
  have nw : n ⬝ᵥ w = n i * (-2 * n i / den) + n j * (n j / den) := by
    simp [w, dotProduct_add, dotProduct_single]
  have ww : w ⬝ᵥ w = (-2 * n i / den)^2 + (n j / den)^2 := by
    conv_lhs => arg 2; change Pi.single i (-2 * n i / den) + Pi.single j (n j / den)
    rw [dotProduct_add, dotProduct_single, dotProduct_single, wi, wj]
    ring
  refine collision_of_update n w c hn hw ?_ ?_
  · have hs : 0 < (2 * (n i ^ 2 + n j ^ 2)) / den :=
      div_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi)
        (sq_nonneg _))) hden
    convert hs using 1
    rw [nw]
    field_simp [ne_of_gt hden]
    dsimp [den]
    ring
  · have core : w i * n j + n i * w j + (w ⬝ᵥ w) * n i * n j = 0 := by
      rw [wi, wj, ww]
      field_simp [ne_of_gt hden]
      dsimp [den]
      ring
    intro a b hab
    by_cases ha : a = i ∨ a = j
    · by_cases hb : b = i ∨ b = j
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact core
        · linear_combination core
        · exact (hab rfl).elim
      · push Not at hb
        simp [wz b hb.1 hb.2, hzero b hb.1 hb.2]
    · push Not at ha
      simp [wz a ha.1 ha.2, hzero a ha.1 ha.2]

/-- A hyperplane identifies exactly when its normal uses at least three coordinates. -/
theorem hyperplane_identifies_iff (n : I → K) (hn : n ≠ 0) (c : K) :
    Identifies (hyperplane n c) ↔ 3 ≤ supportCount n := by
  constructor
  · intro h
    by_contra hsmall
    obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra! hzero
      exact hn (funext hzero)
    by_cases hex : ∃ j, j ≠ i ∧ n j ≠ 0
    · obtain ⟨j, hji, hj⟩ := hex
      have hzero (k : I) (hki : k ≠ i) (hkj : k ≠ j) : n k = 0 := by
        by_contra hk
        exact hsmall ((support_three n).mpr ⟨i, j, k, hi, hj, hk, hji.symm, hki.symm, hkj.symm⟩)
      exact two_axis_collision n c i j hi hj hji.symm hzero h
    · push Not at hex
      exact one_axis_collision n c i hi hex h
  · exact fun h => rigid_hyperplane h c

#print axioms hyperplane_identifies_iff

private theorem reflect_gram {w : I → K} (hw : w ≠ 0) :
    (reflect w)ᵀ * reflect w = 1 := by
  have hs : w ⬝ᵥ w ≠ 0 := by simpa [dotProduct_self_eq_zero] using hw
  ext i j
  rw [reflect, gram_update, transpose_one, one_mul, vecMul_one]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hs]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem reflect_mulVec (w x : I → K) :
    reflect w *ᵥ x = x + ((-2 / (w ⬝ᵥ w)) * (w ⬝ᵥ x)) • w := by
  rw [reflect, add_mulVec, one_mulVec, outer_mulVec, smul_dotProduct, smul_eq_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem reflect_fixed (w x : I → K) (ho : w ⬝ᵥ x = 0) : reflect w *ᵥ x = x := by
  simp [reflect_mulVec, ho]

private theorem reflect_neg {w : I → K} (hw : w ≠ 0) : reflect w *ᵥ w = -w := by
  have hs : w ⬝ᵥ w ≠ 0 := by simpa [dotProduct_self_eq_zero] using hw
  rw [reflect_mulVec, div_mul_cancel₀ _ hs]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

private theorem collision_of_two_normals (S : Set (I → K)) (p n v : I → K)
    (hn : n ≠ 0) (hv : v ≠ 0) (hnv : n ⬝ᵥ v = 0)
    (hS : ∀ x ∈ S, n ⬝ᵥ (x - p) = 0 ∧ v ⬝ᵥ (x - p) = 0) :
    ¬ Identifies S := by
  intro h
  let R := reflect n * reflect v
  have hdet : R.det = 1 := by simp [R, det_mul, det_reflect hn, det_reflect hv]
  have hgram : Rᵀ * R = 1 := by
    calc
      _ = (reflect v)ᵀ * (((reflect n)ᵀ * reflect n) * reflect v) := by
        simp [R, transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [reflect_gram hn, one_mul, reflect_gram hv]
  have hx (x : I → K) (hx : x ∈ S) : R *ᵥ (x - p) = x - p := by
    change (reflect n * reflect v) *ᵥ (x - p) = _
    rw [← mulVec_mulVec, reflect_fixed v _ (hS x hx).2, reflect_fixed n _ (hS x hx).1]
  let P : Coefficients I K := (1, 0)
  let Q : Coefficients I K := (R, p - R *ᵥ p)
  have hP : Admissible P := by simp [Admissible, P, isDiag_one]
  have hQ : Admissible Q := by simp [Admissible, Q, hdet, hgram, isDiag_one]
  have he : Set.EqOn (evaluate P) (evaluate Q) S := by
    intro x hx'
    have hlin := hx x hx'
    rw [mulVec_sub] at hlin
    simp only [evaluate, P, Q, one_mulVec, add_zero]
    rw [← add_sub_assoc, add_comm (R *ᵥ x) p, add_sub_assoc, hlin]
    abel
  have hr : R = 1 := (congrArg Prod.fst (h P Q hP hQ he)).symm
  have horth : v ⬝ᵥ n = 0 := by rwa [dotProduct_comm]
  have hp : R *ᵥ n = -n := by
    change (reflect n * reflect v) *ᵥ n = _
    rw [← mulVec_mulVec, reflect_fixed v n horth, reflect_neg hn]
  rw [hr, one_mulVec] at hp
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra! hh
    exact hn (funext hh)
  have hp_i := congrFun hp i
  simp only [Pi.neg_apply] at hp_i
  exact hi (by linarith)

private def asAffine (P : Coefficients I K) : (I → K) →ᵃ[K] (I → K) :=
  AffineMap.mk' (evaluate P) P.1.mulVecLin 0 (by intro x; simp [evaluate])

omit [IsStrictOrderedRing K] in
private theorem identifies_span_iff (S : Set (I → K)) :
    Identifies (affineSpan K S : Set (I → K)) ↔ Identifies S := by
  constructor
  · intro h P Q hP hQ he
    have he' : Set.EqOn (asAffine P) (asAffine Q) S := he
    exact h P Q hP hQ (AffineMap.eqOn_affineSpan he')
  · intro h P Q hP hQ he
    exact h P Q hP hQ (he.mono (subset_affineSpan K S))

private theorem univ_identifies : Identifies (Set.univ : Set (I → K)) := by
  intro P Q _ _ he
  have ht := he (Set.mem_univ (0 : I → K))
  simp only [evaluate, mulVec_zero, zero_add] at ht
  apply Prod.ext _ ht
  ext i j
  have hh := he (Set.mem_univ (Pi.single j (1 : K)))
  simp only [evaluate, mulVec_single_one, ht] at hh
  exact congrFun (add_right_cancel hh) i

private def normalOf (f : (I → K) →ₗ[K] K) : I → K :=
  fun i => f (Pi.single i 1)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem normalOf_dot (f : (I → K) →ₗ[K] K) (x : I → K) :
    normalOf f ⬝ᵥ x = f x := by
  have hx : ∑ i, Pi.single i (x i) = x := Finset.univ_sum_single x
  rw [dotProduct]
  conv_rhs => rw [← hx, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : Pi.single i (x i) = x i • Pi.single i (1 : K) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj]
  rw [he, map_smul, smul_eq_mul]
  simp [normalOf, mul_comm]

/-- A nonempty observation set identifies precisely when its affine span is full
or a hyperplane with at least three nonzero normal coordinates. -/
theorem affineSpan_identifies_iff (S : Set (I → K)) (hS : S.Nonempty) :
    Identifies S ↔ (affineSpan K S = ⊤) ∨
      ∃ (n : I → K) (c : K), 3 ≤ supportCount n ∧
        (affineSpan K S : Set (I → K)) = hyperplane n c := by
  rw [← identifies_span_iff S]
  let A := affineSpan K S
  constructor
  · intro h
    by_cases htop : A = ⊤
    · exact .inl htop
    · obtain ⟨p, hp⟩ := hS
      have hpA : p ∈ A := subset_affineSpan K S hp
      have hdtop : A.direction < ⊤ :=
        lt_top_iff_ne_top.mpr (fun he => htop ((A.direction_eq_top_iff_of_nonempty ⟨p, hpA⟩).mp he))
      obtain ⟨f, hf, hker⟩ := A.direction.exists_le_ker_of_lt_top hdtop
      let n : I → K := normalOf f
      have hn : n ≠ 0 := by
        intro he
        apply hf
        apply LinearMap.ext
        intro x
        rw [← normalOf_dot f, show normalOf f = 0 from he, zero_dotProduct]
        rfl
      by_cases he : A.direction = f.ker
      · have hplane : (A : Set (I → K)) = hyperplane n (f p) := by
          ext x
          change x ∈ A ↔ n ⬝ᵥ x = f p
          rw [show n ⬝ᵥ x = f x from normalOf_dot f x]
          constructor
          · intro hx
            have hd : x - p ∈ A.direction := A.vsub_mem_direction hx hpA
            have hfx : f (x - p) = 0 := hker hd
            rwa [map_sub, sub_eq_zero] at hfx
          · intro hfx
            have hd : x - p ∈ A.direction := by
              rw [he, LinearMap.mem_ker, map_sub, hfx, sub_self]
            have hh := A.vadd_mem_of_mem_direction hd hpA
            simpa [vadd_eq_add, sub_add_cancel] using hh
        exact .inr ⟨n, f p, (hyperplane_identifies_iff n hn (f p)).mp (hplane ▸ h), hplane⟩
      · obtain ⟨x, hxk, hxA⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hker he)
        obtain ⟨g, hgx, hgker⟩ := Submodule.exists_le_ker_of_notMem hxA
        let m : I → K := normalOf g
        let v : I → K := m - ((n ⬝ᵥ m) / (n ⬝ᵥ n)) • n
        have hs : n ⬝ᵥ n ≠ 0 := by simpa [dotProduct_self_eq_zero] using hn
        have hnv : n ⬝ᵥ v = 0 := by
          simp [v, dotProduct_sub, dotProduct_smul, div_mul_cancel₀ _ hs]
        have hnx : n ⬝ᵥ x = 0 := (normalOf_dot f x).trans hxk
        have hv : v ≠ 0 := by
          intro hv0
          have hh : v ⬝ᵥ x = g x := by
            simp [v, sub_dotProduct, smul_dotProduct, hnx, m, normalOf_dot]
          rw [hv0, zero_dotProduct] at hh
          exact hgx hh.symm
        have hA (y : I → K) (hy : y ∈ A) :
            n ⬝ᵥ (y - p) = 0 ∧ v ⬝ᵥ (y - p) = 0 := by
          have hd : y - p ∈ A.direction := A.vsub_mem_direction hy hpA
          have hfz := (normalOf_dot f (y - p)).trans (hker hd)
          have hgz := (normalOf_dot g (y - p)).trans (hgker hd)
          change n ⬝ᵥ (y - p) = 0 at hfz
          change m ⬝ᵥ (y - p) = 0 at hgz
          exact ⟨hfz, by simp only [v, sub_dotProduct, smul_dotProduct, smul_eq_mul,
            hfz, hgz, mul_zero, sub_zero]⟩
        exact (collision_of_two_normals A p n v hn hv hnv hA h).elim
  · rintro (ht | ⟨n, c, hn, hplane⟩)
    · rw [ht, AffineSubspace.top_coe]
      exact univ_identifies
    · rw [hplane]
      exact rigid_hyperplane hn c

#print axioms affineSpan_identifies_iff

end D5.S3.LinearAlgebra.Matrix.OrthogonalAffineRestriction
