/- GID: D5/S3/QuadraticForms/RationalPsdRankThreeWitness
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/RationalPsdRankThreeWitness
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal six-order integer matrix has real PSD rank three and excludes rational size-three PSD factorization. -/
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Real.Irrational
noncomputable section
open Matrix
open scoped Matrix MatrixOrder BigOperators
set_option autoImplicit false
namespace D5.S3.QuadraticForms.RationalPsdRankThreeWitness
private theorem psd_mul_eq_zero_of_trace {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : (A * B).trace = 0) : A * B = 0 := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  obtain ⟨Y,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  have hz : ((X * Yᴴ)ᴴ * (X * Yᴴ)).trace = 0 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [← Matrix.star_eq_conjTranspose] at *
    calc
      (Y * star X * (X * star Y)).trace =
          (Y * (star X * (X * star Y))).trace := by simp [mul_assoc]
      _ =
          ((star X * (X * star Y)) * Y).trace := Matrix.trace_mul_comm _ _
      _ = 0 := by simpa [mul_assoc] using h
  have hxy : X * Yᴴ = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz
  simp only [Matrix.star_eq_conjTranspose] at *
  calc
    Xᴴ * X * (Yᴴ * Y) = Xᴴ * (X * Yᴴ) * Y := by simp [mul_assoc]
    _ = 0 := by rw [hxy, mul_zero, zero_mul]

private theorem minor_zero_of_rank_le_one {m n : Type*} [Fintype n]
    (M : Matrix m n ℚ) (hr : M.rank ≤ 1)
    (i j : m) (p q : n) : M i p * M j q = M i q * M j p := by
  let r : Fin 2 → m := ![i,j]
  let s : Fin 2 → n := ![p,q]
  let N := M.submatrix r s
  by_contra h
  have hd : N.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change M i p * M j q - M i q * M j p ≠ 0
    exact sub_ne_zero.mpr h
  have h2 := Matrix.rank_of_det_ne_zero hd
  have hh := Matrix.rank_submatrix_le M r s
  change N.rank ≤ M.rank at hh
  simp at h2
  omega

private theorem rank_le_one_of_two_kernels
    (A B C D : Matrix (Fin 3) (Fin 3) ℚ)
    (hAB : A * B = 0) (hAC : A * C = 0)
    (hDB : D * B ≠ 0) (hDC : D * C = 0) (hC : C ≠ 0) :
    A.rank ≤ 1 := by
  let N : Matrix (Fin 3) (Sum (Fin 3) (Fin 3)) ℚ :=
    fun i j => Sum.elim (B i) (C i) j
  have hAN : A * N = 0 := by
    ext i j
    rcases j with j|j
    · change (∑ k, A i k * B k j) = 0
      simpa only [Matrix.mul_apply,Matrix.zero_apply] using congrFun (congrFun hAB i) j
    · change (∑ k, A i k * C k j) = 0
      simpa only [Matrix.mul_apply,Matrix.zero_apply] using congrFun (congrFun hAC i) j
  by_contra ha
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hAN
  simp at hr
  have hn : N.rank ≤ 1 := by omega
  obtain ⟨i,j,hij⟩ : ∃ i j, C i j ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hC
    ext a b
    simpa using hh a b
  apply hDB
  ext a b
  change (D * B) a b = 0
  apply (mul_left_cancel₀ hij)
  rw [mul_zero,Matrix.mul_apply,Finset.mul_sum]
  calc
    (∑ k, C i j * (D a k * B k b)) =
        ∑ k, (D a k * C k j) * B i b := by
      apply Finset.sum_congr rfl
      intro k hk
      have hmin := minor_zero_of_rank_le_one N hn k i (Sum.inl b) (Sum.inr j)
      change B k b * C i j = C k j * B i b at hmin
      calc
        C i j * (D a k * B k b) = D a k * (B k b * C i j) := by ring
        _ = (D a k * C k j) * B i b := by rw [hmin]; ring
    _ = (D * C) a j * B i b := by rw [Matrix.mul_apply,Finset.sum_mul]
    _ = 0 := by rw [hDC]; simp

private theorem rank_one_pivot
    (A : Matrix (Fin 3) (Fin 3) ℚ) (ha : A.rank ≤ 1) (hn : A ≠ 0)
    (hs : ∀ i j, A i j = A j i) :
    ∃ p : Fin 3, A p p ≠ 0 ∧ ∀ i j, A i j = A i p * A j p / A p p := by
  obtain ⟨p,hp⟩ : ∃ p : Fin 3, A p p ≠ 0 := by
    by_contra h
    push Not at h
    apply hn
    ext i j
    change A i j = 0
    have hm := minor_zero_of_rank_le_one A ha i j i j
    rw [h i,h j,hs j i,zero_mul] at hm
    nlinarith
  refine ⟨p,hp,?_⟩
  intro i j
  have hm := minor_zero_of_rank_le_one A ha i p j p
  rw [hs p j] at hm
  exact (eq_div_iff hp).mpr hm

private theorem trace_rank_one_formula
    (A B : Matrix (Fin 3) (Fin 3) ℚ)
    (p q : Fin 3)
    (ha : A p p ≠ 0) (hb : B q q ≠ 0)
    (ha' : ∀ i j, A i j = A i p * A j p / A p p)
    (hb' : ∀ i j, B i j = B i q * B j q / B q q) :
    (A * B).trace * (A p p * B q q) =
      (∑ i, A i p * B i q)^2 := by
  simp only [Matrix.trace, Matrix.mul_apply, Matrix.diag_apply]
  conv_lhs =>
    arg 1
    arg 2
    ext i
    arg 2
    ext j
    rw [ha' i j,hb' j i]
  simp [Fin.sum_univ_three]
  field_simp

private theorem rat_sq_ne_two (q : ℚ) : q^2 ≠ 2 := by
  intro h
  have hq : (q : ℝ)^2 = 2 := by exact_mod_cast h
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have ht : (q:ℝ) = Real.sqrt 2 ∨ (q:ℝ) = -Real.sqrt 2 := by
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (hq.trans hsq.symm)
  rcases ht with h1|h1
  · exact irrational_sqrt_two.ne_rat q h1.symm
  · apply irrational_sqrt_two.ne_rat (-q)
    push_cast
    linarith

private theorem nonsquare_rectangle_forced_rank_one
    (A1 A2 B1 B2 : Matrix (Fin 3) (Fin 3) ℚ)
    (ha1 : A1.rank ≤ 1) (ha2 : A2.rank ≤ 1)
    (hb1 : B1.rank ≤ 1) (hb2 : B2.rank ≤ 1)
    (hna1 : A1 ≠ 0) (hna2 : A2 ≠ 0) (hnb1 : B1 ≠ 0) (hnb2 : B2 ≠ 0)
    (hsa1 : ∀ i j, A1 i j = A1 j i) (hsa2 : ∀ i j, A2 i j = A2 j i)
    (hsb1 : ∀ i j, B1 i j = B1 j i) (hsb2 : ∀ i j, B2 i j = B2 j i)
    (h11 : (A1 * B1).trace = 1) (h12 : (A1 * B2).trace = 1)
    (h21 : (A2 * B1).trace = 2) (h22 : (A2 * B2).trace = 1) :
    False := by
  obtain ⟨p,hp,hp'⟩ := rank_one_pivot A1 ha1 hna1 hsa1
  obtain ⟨r,hr,hr'⟩ := rank_one_pivot A2 ha2 hna2 hsa2
  obtain ⟨q,hq,hq'⟩ := rank_one_pivot B1 hb1 hnb1 hsb1
  obtain ⟨s,hs,hs'⟩ := rank_one_pivot B2 hb2 hnb2 hsb2
  let x11 := ∑ i, A1 i p * B1 i q
  let x12 := ∑ i, A1 i p * B2 i s
  let x21 := ∑ i, A2 i r * B1 i q
  let x22 := ∑ i, A2 i r * B2 i s
  have he11 : A1 p p * B1 q q = x11^2 := by
    simpa only [h11,one_mul] using trace_rank_one_formula A1 B1 p q hp hq hp' hq'
  have he12 : A1 p p * B2 s s = x12^2 := by
    simpa only [h12,one_mul] using trace_rank_one_formula A1 B2 p s hp hs hp' hs'
  have he21 : 2 * (A2 r r * B1 q q) = x21^2 := by
    simpa only [h21] using trace_rank_one_formula A2 B1 r q hr hq hr' hq'
  have he22 : A2 r r * B2 s s = x22^2 := by
    simpa only [h22,one_mul] using trace_rank_one_formula A2 B2 r s hr hs hr' hs'
  have hn11 : x11 ≠ 0 := by
    intro hx
    rw [hx,zero_pow (by decide : 2 ≠ 0)] at he11
    exact mul_ne_zero hp hq he11
  have hn22 : x22 ≠ 0 := by
    intro hx
    rw [hx,zero_pow (by decide : 2 ≠ 0)] at he22
    exact mul_ne_zero hr hs he22
  have hsq : (x21*x12)^2 = 2*(x11*x22)^2 := by
    calc
      (x21*x12)^2 = x21^2*x12^2 := by ring
      _ = (2*(A2 r r*B1 q q))*(A1 p p*B2 s s) := by rw [←he21,←he12]
      _ = 2*((A1 p p*B1 q q)*(A2 r r*B2 s s)) := by ring
      _ = 2*(x11*x22)^2 := by rw [he11,he22]; ring
  apply rat_sq_ne_two (x21*x12/(x11*x22))
  field_simp
  simpa [mul_pow,mul_comm] using hsq

noncomputable def ratRealMatrix {m n : Type*} (A : Matrix m n ℚ) : Matrix m n ℝ :=
  A.map (Rat.castHom ℝ)

private theorem ratRealMatrix_mul {m n o : Type*} [Fintype n]
    (A : Matrix m n ℚ) (B : Matrix n o ℚ) :
    ratRealMatrix (A * B) = ratRealMatrix A * ratRealMatrix B := Matrix.map_mul

private theorem ratRealMatrix_trace {n : Type*} [Fintype n] (A : Matrix n n ℚ) :
    (ratRealMatrix A).trace = ((A.trace : ℚ) : ℝ) := by
  simp [ratRealMatrix, Matrix.trace, Matrix.diag, Rat.cast_sum]

private theorem rational_psd_zero_product {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℚ) (ha : (ratRealMatrix A).PosSemidef)
    (hb : (ratRealMatrix B).PosSemidef) (h : (A * B).trace = 0) :
    A * B = 0 := by
  have hh : (ratRealMatrix A * ratRealMatrix B).trace = 0 := by
    rw [←ratRealMatrix_mul,ratRealMatrix_trace,h]; norm_num
  have hz := psd_mul_eq_zero_of_trace (ratRealMatrix A) (ratRealMatrix B) ha hb hh
  apply Matrix.map_injective (Rat.cast_injective (α:=ℝ))
  change ratRealMatrix (A * B) = ratRealMatrix 0
  rw [ratRealMatrix_mul,hz]
  ext i j
  simp [ratRealMatrix]

private theorem rational_psd_symmetric {n : Type*} (A : Matrix n n ℚ)
    (h : (ratRealMatrix A).PosSemidef) : ∀ i j, A i j = A j i := by
  intro i j
  apply Rat.cast_injective (α:=ℝ)
  have hh := congrFun (congrFun h.isHermitian.eq j) i
  simpa [ratRealMatrix] using hh

def rankThreeWitness : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1,0,0,0,1,2; 0,1,0,1,1,0; 0,0,1,1,0,1;
     1,1,0,1,0,2; 1,0,2,2,1,0; 0,1,1,0,1,1]

theorem rational_rank_three_excluded
    (A B : Fin 6 → Matrix (Fin 3) (Fin 3) ℚ)
    (ha : ∀ i, (ratRealMatrix (A i)).PosSemidef)
    (hb : ∀ i, (ratRealMatrix (B i)).PosSemidef)
    (ht : ∀ i j, (A i * B j).trace = rankThreeWitness i j) :
    False := by
  have hzero : ∀ i j, rankThreeWitness i j = 0 → A i * B j = 0 := by
    intro i j h
    apply rational_psd_zero_product (A i) (B j) (ha i) (hb j)
    rw [ht,h]
  have hzero' : ∀ i j, rankThreeWitness i j = 0 → B j * A i = 0 := by
    intro i j h
    apply rational_psd_zero_product (B j) (A i) (hb j) (ha i)
    rw [Matrix.trace_mul_comm,ht,h]
  have hnon : ∀ i j, rankThreeWitness i j ≠ 0 → A i * B j ≠ 0 := by
    intro i j h hn
    apply h
    rw [←ht,hn,Matrix.trace_zero]
  have hnon' : ∀ i j, rankThreeWitness i j ≠ 0 → B j * A i ≠ 0 := by
    intro i j h hn
    apply h
    rw [←ht,Matrix.trace_mul_comm,hn,Matrix.trace_zero]
  have haNon : ∀ i, A i ≠ 0 := by
    intro i hi
    have hh : ∃ j, rankThreeWitness i j ≠ 0 := by fin_cases i <;> decide
    obtain ⟨j,hj⟩ := hh
    exact hnon i j hj (by rw [hi,zero_mul])
  have hbNon : ∀ j, B j ≠ 0 := by
    intro j hj
    have hh : ∃ i, rankThreeWitness i j ≠ 0 := by fin_cases j <;> decide
    obtain ⟨i,hi⟩ := hh
    exact hnon i j hi (by rw [hj,mul_zero])
  have ra3 : (A 3).rank ≤ 1 := rank_le_one_of_two_kernels (A 3) (B 2) (B 4) (A 2)
    (hzero 3 2 (by decide)) (hzero 3 4 (by decide))
    (hnon 2 2 (by decide)) (hzero 2 4 (by decide)) (hbNon 4)
  have ra4 : (A 4).rank ≤ 1 := rank_le_one_of_two_kernels (A 4) (B 1) (B 5) (A 1)
    (hzero 4 1 (by decide)) (hzero 4 5 (by decide))
    (hnon 1 1 (by decide)) (hzero 1 5 (by decide)) (hbNon 5)
  have rb3 : (B 3).rank ≤ 1 := rank_le_one_of_two_kernels (B 3) (A 0) (A 5) (B 0)
    (hzero' 0 3 (by decide)) (hzero' 5 3 (by decide))
    (hnon' 0 0 (by decide)) (hzero' 5 0 (by decide)) (haNon 5)
  have rb0 : (B 0).rank ≤ 1 := rank_le_one_of_two_kernels (B 0) (A 1) (A 2) (B 1)
    (hzero' 1 0 (by decide)) (hzero' 2 0 (by decide))
    (hnon' 1 1 (by decide)) (hzero' 2 1 (by decide)) (haNon 2)
  exact nonsquare_rectangle_forced_rank_one (A 3) (A 4) (B 3) (B 0)
    ra3 ra4 rb3 rb0 (haNon 3) (haNon 4) (hbNon 3) (hbNon 0)
    (rational_psd_symmetric _ (ha 3)) (rational_psd_symmetric _ (ha 4))
    (rational_psd_symmetric _ (hb 3)) (rational_psd_symmetric _ (hb 0))
    (ht 3 3) (ht 3 0) (ht 4 3) (ht 4 0)

noncomputable def leftVectors : Fin 6 → Fin 3 → ℝ :=
  !![1,0,0;0,1,0;0,0,1;1,1,0;1,0,Real.sqrt 2;0,1,-1]

noncomputable def rightVectors : Fin 6 → Fin 3 → ℝ :=
  !![1,0,0;0,1,0;0,0,1;0,1,1;1,-1,0;Real.sqrt 2,0,-1]

private theorem real_outer_psd (v : Fin 3 → ℝ) : (Matrix.vecMulVec v v).PosSemidef := by
  let W : Matrix (Fin 1) (Fin 3) ℝ := fun _ j => v j
  have hw : Wᴴ * W = Matrix.vecMulVec v v := by
    ext i j
    change (∑ k : Fin 1, star (v i) * v j) = v i * v j
    simp
  rw [←hw]
  exact Matrix.posSemidef_conjTranspose_mul_self W

theorem real_rank_three_exists :
    ∃ A B : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧
      (∀ i j, (A i * B j).trace = (rankThreeWitness i j : ℝ)) := by
  refine ⟨fun i => Matrix.vecMulVec (leftVectors i) (leftVectors i),
    fun j => Matrix.vecMulVec (rightVectors j) (rightVectors j),
    fun i => real_outer_psd _,fun j => real_outer_psd _,?_⟩
  intro i j
  rw [Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_smul]
  rw [dotProduct_comm (leftVectors i) (rightVectors j)]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  fin_cases i <;> fin_cases j <;>
    norm_num [leftVectors,rightVectors,rankThreeWitness,dotProduct,Fin.sum_univ_three]

theorem real_rank_at_least_three {d : ℕ}
    (A B : Fin 6 → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i, (A i).PosSemidef) (hb : ∀ i, (B i).PosSemidef)
    (ht : ∀ i j, (A i * B j).trace = (rankThreeWitness i j : ℝ)) :
    3 ≤ d := by
  let f : Fin 3 → Fin 6 := fun i => ⟨i.val, by omega⟩
  have hdiag : ∀ i : Fin 3, A (f i) * B (f i) ≠ 0 := by
    intro i h
    have ht' := ht (f i) (f i)
    rw [h, Matrix.trace_zero] at ht'
    have hd : rankThreeWitness (f i) (f i) = 1 := by fin_cases i <;> decide
    rw [hd] at ht'
    norm_num at ht'
  have hoff : ∀ i j : Fin 3, i ≠ j → A (f i) * B (f j) = 0 := by
    intro i j hj
    apply psd_mul_eq_zero_of_trace _ _ (ha _) (hb _)
    rw [ht]
    have hd : rankThreeWitness (f i) (f j) = 0 := by
      fin_cases i <;> fin_cases j <;> (try decide) <;> contradiction
    rw [hd]; norm_num
  have hex : ∀ i : Fin 3, ∃ r c : Fin d, (A (f i) * B (f i)) r c ≠ 0 := by
    intro i
    by_contra h
    push Not at h
    apply hdiag i
    ext r c
    simpa using h r c
  choose r c hc using hex
  let U : Matrix (Fin 3) (Fin d) ℝ :=
    fun i k => A (f i) (r i) k / (A (f i) * B (f i)) (r i) (c i)
  let V : Matrix (Fin d) (Fin 3) ℝ := fun k j => B (f j) k (c j)
  have huv : U * V = 1 := by
    ext i j
    change (∑ k, (A (f i) (r i) k / (A (f i) * B (f i)) (r i) (c i)) *
      B (f j) k (c j)) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    calc
      _ = (A (f i) * B (f j)) (r i) (c j) /
          (A (f i) * B (f i)) (r i) (c i) := by
        simp only [Matrix.mul_apply,Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by
        by_cases h : i=j
        · subst j
          rw [div_self (hc i),Matrix.one_apply]; simp
        · simp [hoff i j h,h]
  have hr := Matrix.rank_mul_le_left U V
  rw [huv,Matrix.rank_one] at hr
  have hu := Matrix.rank_le_width U
  simp at hr
  omega

end D5.S3.QuadraticForms.RationalPsdRankThreeWitness
