/- GID: D5/S3/Quantum/FourierCircuit/ActualBornAdjugate
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/ActualBornAdjugate
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: none
   digest: Signed real Bloch minors supply the actual Born adjugate and nonzero null axis. -/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators

namespace D5.S3.Quantum.FourierCircuit.ActualBornAdjugate
abbrev Bloch := Matrix (Fin 3) (Fin 4) ℝ
noncomputable def deleteCol (X : Bloch) (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  X.submatrix id i.succAbove
noncomputable def axis (X : Bloch) (i : Fin 4) : ℝ :=
  (-1:ℝ)^(i:ℕ) * (deleteCol X i).det

private theorem gram_deleted (X : Bloch) (i j : Fin 4) :
    (X.transpose*X).submatrix j.succAbove i.succAbove =
      (deleteCol X j).transpose * deleteCol X i := by
  ext u v
  rfl

private theorem adjugateEntry (X : Bloch) (i j : Fin 4) :
    (X.transpose*X).adjugate i j = axis X i * axis X j := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,gram_deleted,Matrix.det_mul,Matrix.det_transpose]
  unfold axis
  rw [pow_add]
  ring

private theorem axisKernel (X : Bloch) : X *ᵥ axis X = 0 := by
  funext k
  let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j => X (Fin.cases k id i) j
  have hm : M.det=0 := Matrix.det_zero_of_row_eq (M:=M)
    (show (0:Fin 4)≠k.succ from Ne.symm (Fin.succ_ne_zero k)) (by funext j; rfl)
  rw [Matrix.det_succ_row_zero] at hm
  change (∑ i : Fin 4, X k i*axis X i)=0
  convert hm using 1
  apply Finset.sum_congr rfl
  intro i hi
  have hd : M.submatrix Fin.succ i.succAbove=deleteCol X i := by ext a b; rfl
  rw [hd]
  change X k i * ((-1:ℝ)^(i:ℕ)*(deleteCol X i).det) =
    (-1:ℝ)^(i:ℕ) * X k i * (deleteCol X i).det
  ring

private theorem nonzeroAxis (X : Bloch) (i : Fin 4) (h : (deleteCol X i).det≠0) :
    axis X ≠ 0 := by
  intro h0
  have hi := congrFun h0 i
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) h) hi

noncomputable def spinVector (a b : ℂ) : Fin 3 → ℝ :=
  ![2*(a*star b).re,2*(a*star b).im,Complex.normSq a-Complex.normSq b]

noncomputable def actualBloch (a b : Fin 4 → ℂ) : Bloch :=
  fun k i => spinVector (a i) (b i) k

noncomputable def bornGram (a b : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => 2*Complex.normSq (star (a i)*(a j)+star (b i)*(b j))-1

private theorem bornGramEq (a b : Fin 4 → ℂ) (h : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1) :
    bornGram a b = (actualBloch a b).transpose*actualBloch a b := by
  ext i j
  have C : (Complex.normSq (a i)+Complex.normSq (b i))*
      (Complex.normSq (a j)+Complex.normSq (b j))=1 := by rw [h i,h j,mul_one]
  simp only [bornGram,actualBloch,spinVector,Matrix.mul_apply,Matrix.transpose_apply,
    Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Complex.normSq_apply, Complex.add_re, Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im] at ⊢ C
  linear_combination C

private theorem bornAdjugateNull (a b : Fin 4 → ℂ)
    (h : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1) (i j : Fin 4) :
    (bornGram a b).adjugate i j = axis (actualBloch a b) i * axis (actualBloch a b) j := by
  rw [bornGramEq a b h,adjugateEntry]

private theorem gramKernel {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (v : n → ℝ) :
    (X.transpose * X) *ᵥ v = 0 ↔ X *ᵥ v = 0 := by
  have h := Matrix.ker_mulVecLin_transpose_mul_self X
  change v ∈ LinearMap.ker (X.transpose * X).mulVecLin ↔ v ∈ LinearMap.ker X.mulVecLin
  rw [h]

private theorem rowGramDetOfFullRows (X : Bloch) (h : Function.Injective X.transpose.mulVec) :
    (X*X.transpose).det≠0 := by
  have hi : Function.Injective (X*X.transpose).mulVec := by
    intro a b he
    have z : (X*X.transpose)*ᵥ(a-b)=0 := by
      rw [Matrix.mulVec_sub,he,sub_self]
    have g : (X.transpose.transpose*X.transpose)*ᵥ(a-b)=0 := by simpa using z
    have w := (gramKernel X.transpose (a-b)).mp g
    rw [Matrix.mulVec_sub,sub_eq_zero] at w
    exact h w
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero

private theorem axisSpansKernel (X : Bloch) (i : Fin 4) (hi : (deleteCol X i).det≠0)
    (v : Fin 4 → ℝ) (hv : X*ᵥv=0) :
    ∃ c : ℝ, v=c • axis X := by
  have ha : axis X i≠0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hi
  let c := v i / axis X i
  let w := v-c • axis X
  have hw : X*ᵥw=0 := by
    change X*ᵥ(v-c • axis X)=0
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,hv,axisKernel,smul_zero,sub_zero]
  have hwi : w i=0 := by
    change v i-(v i / axis X i)*axis X i=0
    rw [div_mul_cancel₀ _ ha,sub_self]
  let u : Fin 3 → ℝ := fun j => w (i.succAbove j)
  have hdu : deleteCol X i *ᵥu=0 := by
    funext k
    have he := congrFun hw k
    change (∑ j : Fin 4, X k j*w j)=0 at he
    rw [Fin.sum_univ_succAbove _ i,hwi,mul_zero,zero_add] at he
    exact he
  have hu : u=0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hi))) (by rw [hdu,Matrix.mulVec_zero])
  have hW : w=0 := by
    funext j
    by_cases h : j=i
    · simpa [h] using hwi
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
      exact congrFun hu k
  exact ⟨c,sub_eq_zero.mp hW⟩

theorem actualRankThreeKernelAxis (a b : Fin 4 → ℂ)
    (h : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1)
    (hFull : Function.Injective (actualBloch a b).transpose.mulVec) :
    let v := axis (actualBloch a b)
    v ≠ 0 ∧
      (∀ w, (bornGram a b)*ᵥw=0 ↔ ∃ c : ℝ, w=c • v) ∧
      (∀ i j, (bornGram a b).adjugate i j=v i*v j) := by
  let X := actualBloch a b
  have hex : ∃ i, (deleteCol X i).det ≠ 0 := by
    classical
    have hrows : LinearIndependent ℝ X.row := by
      apply LinearIndependent.of_comp X.mulVecLin
      have hcol : X.mulVecLin ∘ X.row = (X * X.transpose).col := by
        funext i j
        rfl
      rw [hcol]
      exact Matrix.linearIndependent_cols_of_det_ne_zero
        (rowGramDetOfFullRows X hFull)
    have hlt : 3 < Module.finrank ℝ (Fin 4 → ℝ) := by
      norm_num [Module.finrank_fintype_fun_eq_card]
    obtain ⟨v, hv⟩ := exists_linearIndependent_cons_of_lt_finrank hrows hlt
    let M : Matrix (Fin 4) (Fin 4) ℝ := Fin.cons v X.row
    have hM : LinearIndependent ℝ M.row := hv
    have hd : M.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.linearIndependent_row_iff_isUnit.mp hM)).ne_zero
    by_contra hzero
    have hz (i : Fin 4) : (deleteCol X i).det = 0 := by
      by_contra hi
      exact hzero ⟨i, hi⟩
    apply hd
    rw [Matrix.det_succ_row_zero]
    apply Finset.sum_eq_zero
    intro i _
    have hdel : M.submatrix Fin.succ i.succAbove = deleteCol X i := by
      ext k l
      change (Fin.cons (α := fun _ : Fin 4 => Fin 4 → ℝ) v X.row) k.succ
        (i.succAbove l) = X k (i.succAbove l)
      rw [Fin.cons_succ] <;> rfl
    rw [hdel, hz i, mul_zero]
  obtain ⟨i,hi⟩ := hex
  refine ⟨nonzeroAxis X i hi, ?_, bornAdjugateNull a b h⟩
  intro w
  rw [bornGramEq a b h,gramKernel]
  constructor
  · exact axisSpansKernel X i hi w
  · rintro ⟨c,rfl⟩
    rw [Matrix.mulVec_smul,axisKernel,smul_zero]

theorem bornGram_diagonal (a b : Fin 4 → ℂ)
    (h : ∀ i, Complex.normSq (a i) + Complex.normSq (b i) = 1) (i : Fin 4) :
    bornGram a b i i = 1 := by
  have hc : star (a i) * a i + star (b i) * b i = 1 := by
    apply Complex.ext
    · have hi := h i
      simp [Complex.mul_re, Complex.normSq_apply] at hi ⊢
      nlinarith only [hi]
    · simp [Complex.mul_im]
      ring
  unfold bornGram
  rw [hc, Complex.normSq_one]
  norm_num

theorem bornGram_symmetric (a b : Fin 4 → ℂ)
    (h : ∀ i, Complex.normSq (a i) + Complex.normSq (b i) = 1) (i j : Fin 4) :
    bornGram a b j i = bornGram a b i j := by
  have e : (bornGram a b).transpose = bornGram a b := by
    rw [bornGramEq a b h, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact congrFun (congrFun e i) j

#print axioms actualRankThreeKernelAxis

end D5.S3.Quantum.FourierCircuit.ActualBornAdjugate
