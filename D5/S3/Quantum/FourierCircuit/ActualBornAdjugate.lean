/- GID: D5/S3/Quantum/FourierCircuit/ActualBornAdjugate
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/ActualBornAdjugate
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: none
   digest: Signed real Bloch minors supply the actual Born adjugate and nonzero null axis. -/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators

namespace D5.S3.Quantum.FourierCircuit.ActualBornAdjugate
abbrev Bloch := Matrix (Fin 3) (Fin 4) ℝ
noncomputable def deleteCol (X : Bloch) (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  X.submatrix id i.succAbove
noncomputable def axis (X : Bloch) (i : Fin 4) : ℝ :=
  (-1:ℝ)^(i:ℕ) * (deleteCol X i).det

theorem gram_deleted (X : Bloch) (i j : Fin 4) :
    (X.transpose*X).submatrix j.succAbove i.succAbove =
      (deleteCol X j).transpose * deleteCol X i := by
  ext u v
  rfl

theorem adjugateEntry (X : Bloch) (i j : Fin 4) :
    (X.transpose*X).adjugate i j = axis X i * axis X j := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,gram_deleted,Matrix.det_mul,Matrix.det_transpose]
  unfold axis
  rw [pow_add]
  ring

theorem adjacentBornMagnitudes (X : Bloch) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : G=X.transpose*X) (i j : Fin 4) :
    G.adjugate i i = G.adjugate j j ↔ (axis X i)^2=(axis X j)^2 := by
  subst G
  simp only [adjugateEntry,pow_two]

theorem axisKernel (X : Bloch) : X *ᵥ axis X = 0 := by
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

theorem nonzeroAxis (X : Bloch) (i : Fin 4) (h : (deleteCol X i).det≠0) :
    axis X ≠ 0 := by
  intro h0
  have hi := congrFun h0 i
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) h) hi

theorem rowGramCauchyBinet (X : Bloch) :
    (X*X.transpose).det =
      ((deleteCol X 0).det)^2 + ((deleteCol X 1).det)^2 +
        ((deleteCol X 2).det)^2 + ((deleteCol X 3).det)^2 := by
  simp only [Matrix.det_fin_three, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, deleteCol, Matrix.submatrix_apply, id_eq]
  -- Reduce the omitted-column maps on the twelve literal index pairs.
  norm_num [Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

theorem nonzeroAxisOfRowGram (X : Bloch) (h : (X*X.transpose).det ≠ 0) :
    axis X ≠ 0 := by
  intro hz
  have k (i : Fin 4) : (deleteCol X i).det=0 := by
    have hh := congrFun hz i
    change (-1:ℝ)^(i:ℕ) * (deleteCol X i).det=0 at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (by norm_num))
  rw [rowGramCauchyBinet,k 0,k 1,k 2,k 3] at h
  exact h (by norm_num)

noncomputable def spinVector (a b : ℂ) : Fin 3 → ℝ :=
  ![2*(a*star b).re,2*(a*star b).im,Complex.normSq a-Complex.normSq b]

noncomputable def actualBloch (a b : Fin 4 → ℂ) : Bloch :=
  fun k i => spinVector (a i) (b i) k

noncomputable def bornGram (a b : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => 2*Complex.normSq (star (a i)*(a j)+star (b i)*(b j))-1

theorem bornGramEq (a b : Fin 4 → ℂ) (h : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1) :
    bornGram a b = (actualBloch a b).transpose*actualBloch a b := by
  ext i j
  have C : (Complex.normSq (a i)+Complex.normSq (b i))*
      (Complex.normSq (a j)+Complex.normSq (b j))=1 := by rw [h i,h j,mul_one]
  simp only [bornGram,actualBloch,spinVector,Matrix.mul_apply,Matrix.transpose_apply,
    Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Complex.normSq_apply, Complex.add_re, Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im] at ⊢ C
  linear_combination C

theorem bornAdjugateNull (a b : Fin 4 → ℂ)
    (h : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1) (i j : Fin 4) :
    (bornGram a b).adjugate i j = axis (actualBloch a b) i * axis (actualBloch a b) j := by
  rw [bornGramEq a b h,adjugateEntry]

theorem gramKernel {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (v : n → ℝ) :
    (X.transpose*X)*ᵥv=0 ↔ X*ᵥv=0 := by
  rw [←Matrix.mulVec_mulVec]
  constructor
  · intro h
    have e : (X*ᵥv) ⬝ᵥ (X*ᵥv) = 0 := by
      rw [←Matrix.dotProduct_transpose_mulVec X v (X*ᵥv),h,dotProduct_zero]
    funext i
    change (∑ i : m, (X*ᵥv) i * (X*ᵥv) i)=0 at e
    change (X*ᵥv) i=0
    have q := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg ((X*ᵥv) i))).mp e i (Finset.mem_univ i)
    exact (mul_eq_zero.mp q).elim id id
  · intro h
    rw [h,Matrix.mulVec_zero]

theorem rowGramDetOfFullRows (X : Bloch) (h : Function.Injective X.transpose.mulVec) :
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

theorem actualRankThreeSupplier (a b : Fin 4 → ℂ)
    (h : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1)
    (hFull : Function.Injective (actualBloch a b).transpose.mulVec) :
    ∃ v : Fin 4 → ℝ, v≠0 ∧ (bornGram a b)*ᵥv=0 ∧
      ∀ i j, (bornGram a b).adjugate i j=v i*v j := by
  refine ⟨axis (actualBloch a b),nonzeroAxisOfRowGram _ (rowGramDetOfFullRows _ hFull),?_,bornAdjugateNull a b h⟩
  rw [bornGramEq a b h]
  exact (gramKernel _ _).mpr (axisKernel _)

theorem axisSpansKernel (X : Bloch) (i : Fin 4) (hi : (deleteCol X i).det≠0)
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
    ∃ v : Fin 4 → ℝ, v≠0 ∧
      (∀ w, (bornGram a b)*ᵥw=0 ↔ ∃ c : ℝ, w=c • v) ∧
      (∀ i j, (bornGram a b).adjugate i j=v i*v j) := by
  let X := actualBloch a b
  have hd : (X*X.transpose).det≠0 := rowGramDetOfFullRows X hFull
  have hex : ∃ i, (deleteCol X i).det≠0 := by
    by_contra! hzero
    rw [rowGramCauchyBinet, hzero 0,hzero 1,hzero 2,hzero 3] at hd
    exact hd (by norm_num)
  obtain ⟨i,hi⟩ := hex
  refine ⟨axis X,nonzeroAxis X i hi,?_,bornAdjugateNull a b h⟩
  intro w
  rw [bornGramEq a b h,gramKernel]
  constructor
  · exact axisSpansKernel X i hi w
  · rintro ⟨c,rfl⟩
    rw [Matrix.mulVec_smul,axisKernel,smul_zero]

end D5.S3.Quantum.FourierCircuit.ActualBornAdjugate
#print axioms D5.S3.Quantum.FourierCircuit.ActualBornAdjugate.adjugateEntry
#print axioms D5.S3.Quantum.FourierCircuit.ActualBornAdjugate.adjacentBornMagnitudes
#print axioms D5.S3.Quantum.FourierCircuit.ActualBornAdjugate.axisKernel
#print axioms D5.S3.Quantum.FourierCircuit.ActualBornAdjugate.nonzeroAxis
#print axioms D5.S3.Quantum.FourierCircuit.ActualBornAdjugate.rowGramCauchyBinet
#print axioms D5.S3.Quantum.FourierCircuit.ActualBornAdjugate.nonzeroAxisOfRowGram
#print axioms D5.S3.Quantum.FourierCircuit.ActualBornAdjugate.bornGramEq
#print axioms D5.S3.Quantum.FourierCircuit.ActualBornAdjugate.bornAdjugateNull
#print axioms D5.S3.Quantum.FourierCircuit.ActualBornAdjugate.gramKernel
#print axioms D5.S3.Quantum.FourierCircuit.ActualBornAdjugate.rowGramDetOfFullRows
#print axioms D5.S3.Quantum.FourierCircuit.ActualBornAdjugate.actualRankThreeSupplier
#print axioms D5.S3.Quantum.FourierCircuit.ActualBornAdjugate.axisSpansKernel
#print axioms D5.S3.Quantum.FourierCircuit.ActualBornAdjugate.actualRankThreeKernelAxis
