/- GID: D5/S3/LinearAlgebra/RationalCPRankFour
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/RationalCPRankFour
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal 32 by 32 rank-four real completely positive matrix and arbitrary-width rational obstruction. -/
import D5.S3.LinearAlgebra.RationalCPRankFourExposure
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Order

noncomputable section
open Matrix
open scoped Matrix BigOperators
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace D5.S3.LinearAlgebra.RationalCPRankFour
open D5.S3.LinearAlgebra.RationalCPOrderSixData
open D5.S3.LinearAlgebra.RationalCPRankFourData
open D5.S3.LinearAlgebra.RationalCPRankFourCone
open D5.S3.LinearAlgebra.RationalCPRankFourExposure

def witness : Matrix (Fin 32) (Fin 32) ℚ := facetQ*gramQ*facetQᵀ
def leftQ : Matrix F4 (Fin 32) ℚ := fun i j =>
  if h : j.val<4 then leftInverseQ i ⟨j.val,h⟩ else 0
theorem left_identity : leftQ*facetQ=1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem gram_from_witness : leftQ*witness*leftQᵀ=gramQ := by
  have ht : facetQᵀ*leftQᵀ=(1 : Matrix F4 F4 ℚ) := by
    rw [← Matrix.transpose_mul,left_identity,Matrix.transpose_one]
  unfold witness
  calc
    _ = (leftQ*facetQ)*gramQ*(facetQᵀ*leftQᵀ) := by simp only [Matrix.mul_assoc]
    _ = gramQ := by rw [left_identity,ht,Matrix.one_mul,Matrix.mul_one]

theorem witness_rank : witness.rank=4 := by
  have hg : gramQ.rank=4 := by
    apply le_antisymm
    · simpa using Matrix.rank_le_card_width gramQ
    · have h := Matrix.rank_mul_le_right gramInverseQ gramQ
      rw [gram_inverse_eq,Matrix.rank_one] at h
      simpa using h
  apply le_antisymm
  · calc
      witness.rank ≤ (facetQ*gramQ).rank := Matrix.rank_mul_le_left _ _
      _ ≤ facetQ.rank := Matrix.rank_mul_le_left _ _
      _ ≤ 4 := by simpa using Matrix.rank_le_card_width facetQ
  · rw [← hg,← gram_from_witness]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

def castMat {m n : Type*} (A : Matrix m n ℚ) : Matrix m n ℝ := fun i j => A i j
theorem cast_mul {m n p : Type*} [Fintype n] (A : Matrix m n ℚ) (B : Matrix n p ℚ) :
    castMat (A*B)=castMat A*castMat B := by
  ext i j
  simp only [castMat,Matrix.mul_apply,Rat.cast_sum,Rat.cast_mul]
theorem cast_transpose {m n : Type*} (A : Matrix m n ℚ) : castMat Aᵀ=(castMat A)ᵀ := rfl

theorem atom_in_cone (j : Fin 9) : Cone (atomR j) := by
  have ha : 0≤3-2*t := by
    have he : t<3/2 := by
      apply (sq_lt_sq₀ t_pos.le (by norm_num : (0:ℝ)≤3/2)).mp
      rw [t_sq]
      norm_num
    linarith
  have hb : 0≤5*t-7 := by
    have he : 7/5<t := by
      apply (sq_lt_sq₀ (by norm_num : (0:ℝ)≤7/5) t_pos.le).mp
      rw [t_sq]
      norm_num
    linarith
  have he (i : F4) : atomR j i=(3-2*t)*rayR (j,0) i+(5*t-7)*rayR (j,1) i := by
    simp [atomR,rayR,genQ,eval,Rat.cast_add,Rat.cast_mul]
    ring
  intro f
  unfold rDot
  simp_rw [he]
  rw [show (∑ i : F4, (facetQ f i:ℝ)*((3-2*t)*rayR (j,0) i+(5*t-7)*rayR (j,1) i))=
      (3-2*t)*rDot f (rayR (j,0))+(5*t-7)*rDot f (rayR (j,1)) by
      simp only [rDot,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring]
  exact add_nonneg (mul_nonneg ha (ray_in_cone (j,0) f)) (mul_nonneg hb (ray_in_cone (j,1) f))

def smallB : Matrix F4 (Fin 9) ℝ := fun i j => Real.sqrt (eval (weightP j))*atomR j i
theorem small_gram : smallB*smallBᵀ=castMat gramQ := by
  ext i j
  change (∑ k, smallB i k*smallB j k)=(gramQ i j:ℝ)
  rw [← gram_real_eq]
  apply Finset.sum_congr rfl
  intro k _
  dsimp [smallB]
  calc
    _ = (Real.sqrt (eval (weightP k)))^2*atomR k i*atomR k j := by ring
    _ = _ := by rw [Real.sq_sqrt (weight_positiveR k).le]

def realB : Matrix (Fin 32) (Fin 9) ℝ := castMat facetQ*smallB
theorem realB_nonnegative (i : Fin 32) (j : Fin 9) : 0≤realB i j := by
  change 0≤∑ k : F4, (facetQ i k:ℝ)*(Real.sqrt (eval (weightP j))*atomR j k)
  have h : (∑ k : F4, (facetQ i k:ℝ)*(Real.sqrt (eval (weightP j))*atomR j k))=
      Real.sqrt (eval (weightP j))*rDot i (atomR j) := by
    simp only [rDot,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [h]
  exact mul_nonneg (Real.sqrt_nonneg _) (atom_in_cone j i)
theorem actual_real_factor : realB*realBᵀ=castMat witness := by
  unfold realB witness
  rw [cast_mul,cast_mul,cast_transpose,Matrix.transpose_mul]
  simp only [Matrix.mul_assoc,← small_gram]

theorem gram_zero_forces_zero {κ : Type*} [Fintype κ] {m : Type*}
    (D : Matrix m κ ℚ) (h : D*Dᵀ=0) : D=0 := by
  ext i k
  have he : (∑ j, D i j*D i j)=0 := by
    have h1 := congrFun (congrFun h i) i
    exact h1
  have hb : D i k*D i k ≤ ∑ j, D i j*D i j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ k)
  have hz : D i k*D i k=0 := le_antisymm (by simpa [he] using hb) (mul_self_nonneg _)
  change D i k=0
  exact (mul_eq_zero.mp hz).elim id id

theorem factor_range {κ : Type*} [Fintype κ] (B : Matrix (Fin 32) κ ℚ)
    (h : B*Bᵀ=witness) : B=facetQ*(leftQ*B) := by
  let P : Matrix (Fin 32) (Fin 32) ℚ := 1-facetQ*leftQ
  have hPR : P*facetQ=0 := by
    dsimp [P]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,left_identity,Matrix.mul_one,sub_self]
  have hz : (P*B)*(P*B)ᵀ=0 := by
    rw [Matrix.transpose_mul]
    calc
      _ = P*(B*Bᵀ)*Pᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by
        rw [h,witness,← Matrix.mul_assoc P (facetQ*gramQ) facetQᵀ,← Matrix.mul_assoc P facetQ gramQ,
          hPR,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]
  have hh := gram_zero_forces_zero (P*B) hz
  dsimp [P] at hh
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc] at hh
  exact sub_eq_zero.mp hh

theorem no_rational_gram {κ : Type*} [Fintype κ] (B : Matrix (Fin 32) κ ℚ)
    (hn : ∀ i k, 0≤B i k) (h : B*Bᵀ=witness) : False := by
  let C : Matrix F4 κ ℚ := leftQ*B
  have hr : B=facetQ*C := factor_range B h
  have hg : C*Cᵀ=gramQ := by
    change (leftQ*B)*(leftQ*B)ᵀ=gramQ
    rw [Matrix.transpose_mul]
    calc
      _ = leftQ*(B*Bᵀ)*leftQᵀ := by simp only [Matrix.mul_assoc]
      _ = gramQ := by rw [h,gram_from_witness]
  have hc (k : κ) : Cone (fun i => (C i k:ℝ)) := by
    intro f
    have he := congrFun (congrFun hr f) k
    change B f k=∑ i : F4, facetQ f i*C i k at he
    have hh : (B f k:ℝ)=rDot f (fun i => (C i k:ℝ)) := by
      unfold rDot
      have hh := congrArg (fun q : ℚ => (q:ℝ)) he
      push_cast at hh
      exact hh
    rw [← hh]
    exact_mod_cast hn f k
  have hq (k : κ) : 0≤qR (fun i => (C i k:ℝ)) := copositive_on_cone _ (hc k)
  have hgR (i j : F4) : (∑ k, (C i k:ℝ)*(C j k:ℝ))=(gramQ i j:ℝ) := by
    have he := congrFun (congrFun hg i) j
    change (∑ k, C i k*C j k)=gramQ i j at he
    exact_mod_cast he
  have hsum : (∑ k, qR (fun i => (C i k:ℝ)))=0 := by
    simp only [qR,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hgR]
    norm_num [gramQ]
  have hz (k : κ) : qR (fun i => (C i k:ℝ))=0 := by
    have he : qR (fun i => (C i k:ℝ)) ≤ ∑ j, qR (fun i => (C i j:ℝ)) :=
      Finset.single_le_sum (fun j _ => hq j) (Finset.mem_univ k)
    linarith [hq k]
  have hC : C=0 := by
    ext i k
    have he := rational_zero_on_cone (fun i => C i k) (hc k) (hz k)
    exact congrFun he i
  rw [hC,Matrix.transpose_zero,Matrix.zero_mul] at hg
  have hh := congrFun (congrFun hg 0) 0
  change (0:ℚ)=229176601412763096 at hh
  norm_num at hh

theorem witness_entrywise_positive (i j : Fin 32) : 0<witness i j := by
  have h : ∀ a b : Fin 32, 0 < (∑ k : F4, (∑ l : F4, facetQ a l*gramQ l k)*facetQ b k) := by
    decide +kernel
  simpa [witness,Matrix.mul_apply] using h i j

theorem cast_one {m : Type*} [DecidableEq m] : castMat (1 : Matrix m m ℚ)=(1 : Matrix m m ℝ) := by
  ext i j
  by_cases h : i=j <;> simp [castMat,Matrix.one_apply,h]

theorem witness_real_rank : (castMat witness).rank=4 := by
  have hgi : castMat gramInverseQ*castMat gramQ=(1 : Matrix F4 F4 ℝ) := by
    rw [← cast_mul,gram_inverse_eq,cast_one]
  have hg : (castMat gramQ).rank=4 := by
    apply le_antisymm
    · simpa using Matrix.rank_le_card_width (castMat gramQ)
    · have h := Matrix.rank_mul_le_right (castMat gramInverseQ) (castMat gramQ)
      rw [hgi,Matrix.rank_one] at h
      simpa using h
  have hl : castMat leftQ*castMat witness*(castMat leftQ)ᵀ=castMat gramQ := by
    rw [← cast_transpose,← cast_mul,← cast_mul,gram_from_witness]
  apply le_antisymm
  · rw [witness,cast_mul,cast_mul,cast_transpose]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
      (by simpa using Matrix.rank_le_card_width (castMat facetQ)))
  · rw [← hg,← hl]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem witness_posSemidef : (castMat witness).PosSemidef := by
  rw [← actual_real_factor]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose realB

theorem actual_real_cp : ∃ B : Matrix (Fin 32) (Fin 9) ℝ,
    (∀ i j, 0≤B i j) ∧ castMat witness=B*Bᵀ :=
  ⟨realB,realB_nonnegative,actual_real_factor.symm⟩

theorem actual_no_rational_factor : ¬ ∃ m : ℕ, ∃ B : Matrix (Fin 32) (Fin m) ℚ,
    (∀ i j, 0≤B i j) ∧ witness=B*Bᵀ := by
  rintro ⟨m,B,hn,h⟩
  exact no_rational_gram B hn h.symm

def castInt {m n : Type*} (A : Matrix m n ℤ) : Matrix m n ℚ := fun i j => A i j
def facetZ : Matrix (Fin 32) F4 ℤ := fun i j => (facetQ i j).num
def gramZ : Matrix F4 F4 ℤ := fun i j => (gramQ i j).num
def witnessZ : Matrix (Fin 32) (Fin 32) ℤ := facetZ*gramZ*facetZᵀ

theorem cast_int_mul {m n p : Type*} [Fintype n] (A : Matrix m n ℤ) (B : Matrix n p ℤ) :
    castInt (A*B)=castInt A*castInt B := by
  ext i j
  simp only [castInt,Matrix.mul_apply,Int.cast_sum,Int.cast_mul]
theorem cast_int_transpose {m n : Type*} (A : Matrix m n ℤ) : castInt Aᵀ=(castInt A)ᵀ := rfl
theorem cast_facetZ : castInt facetZ=facetQ := by
  ext i j
  change (((facetQ i j).num:ℤ):ℚ)=facetQ i j
  fin_cases i <;> fin_cases j <;> decide +kernel
theorem cast_gramZ : castInt gramZ=gramQ := by
  ext i j
  change (((gramQ i j).num:ℤ):ℚ)=gramQ i j
  fin_cases i <;> fin_cases j <;> decide +kernel
theorem integer_witness_cast : castInt witnessZ=witness := by
  rw [witnessZ,cast_int_mul,cast_int_mul,cast_int_transpose,cast_facetZ,cast_gramZ,witness]

theorem rank_four_integer_counterexample :
    ∃ A : Matrix (Fin 32) (Fin 32) ℤ,
      (∀ i j, 0<A i j) ∧ (castInt A).rank=4 ∧ (castMat (castInt A)).rank=4 ∧
      (∃ B : Matrix (Fin 32) (Fin 9) ℝ, (∀ i j, 0≤B i j) ∧ castMat (castInt A)=B*Bᵀ) ∧
      (¬ ∃ m : ℕ, ∃ B : Matrix (Fin 32) (Fin m) ℚ, (∀ i j, 0≤B i j) ∧ castInt A=B*Bᵀ) := by
  refine ⟨witnessZ,?_,?_,?_,?_,?_⟩
  · intro i j
    have he := congrFun (congrFun integer_witness_cast i) j
    change (witnessZ i j:ℚ)=witness i j at he
    have hp := witness_entrywise_positive i j
    rw [← he] at hp
    exact_mod_cast hp
  · rw [integer_witness_cast]
    exact witness_rank
  · rw [integer_witness_cast]
    exact witness_real_rank
  · rw [integer_witness_cast]
    exact actual_real_cp
  · rw [integer_witness_cast]
    exact actual_no_rational_factor

end D5.S3.LinearAlgebra.RationalCPRankFour
