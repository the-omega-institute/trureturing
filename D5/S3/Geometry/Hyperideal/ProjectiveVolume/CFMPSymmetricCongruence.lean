/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact ten-coordinate symmetric congruence determinant and sine-cancelled hyperideal stiffness determinant in actual Gram coordinates. -/
import D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
open Matrix
open scoped BigOperators
noncomputable section
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSymmetricCongruence

variable {K : Type*} [CommRing K]

/-- Upper triangular coordinates in lexicographic order. -/
def lo : Fin 10 → Fin 4 := ![0,0,0,0,1,1,1,2,2,3]
def hi : Fin 10 → Fin 4 := ![0,1,2,3,1,2,3,2,3,3]

/-- Matrix of the symmetric congruence S↦A S Aᵀ in ten independent entries. -/
def symCong (A : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin 10) (Fin 10) K :=
  fun i j => if lo j = hi j then A (lo i) (lo j)*A (hi i) (hi j)
    else A (lo i) (lo j)*A (hi i) (hi j)+A (lo i) (hi j)*A (hi i) (lo j)

theorem symCong_mul (A B : Matrix (Fin 4) (Fin 4) K) :
    symCong (A*B)=symCong A*symCong B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symCong,lo,hi,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem symCong_lower (A : Matrix (Fin 4) (Fin 4) K)
    (h : A.IsLowerTriangular) :
    (symCong A).IsLowerTriangular := by
  have h01 : A 0 1=0 := h (i:=0) (j:=1) (by decide)
  have h02 : A 0 2=0 := h (i:=0) (j:=2) (by decide)
  have h03 : A 0 3=0 := h (i:=0) (j:=3) (by decide)
  have h12 : A 1 2=0 := h (i:=1) (j:=2) (by decide)
  have h13 : A 1 3=0 := h (i:=1) (j:=3) (by decide)
  have h23 : A 2 3=0 := h (i:=2) (j:=3) (by decide)
  intro i j hij
  change i < j at hij
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals simp [symCong,lo,hi,h01,h02,h03,h12,h13,h23]

theorem symCong_det_lower (A : Matrix (Fin 4) (Fin 4) K)
    (h : A.IsLowerTriangular) :
    (symCong A).det=A.det^5 := by
  have h01 : A 0 1=0 := h (i:=0) (j:=1) (by decide)
  have h02 : A 0 2=0 := h (i:=0) (j:=2) (by decide)
  have h03 : A 0 3=0 := h (i:=0) (j:=3) (by decide)
  have h12 : A 1 2=0 := h (i:=1) (j:=2) (by decide)
  have h13 : A 1 3=0 := h (i:=1) (j:=3) (by decide)
  have h23 : A 2 3=0 := h (i:=2) (j:=3) (by decide)
  rw [Matrix.det_of_isLowerTriangular _ (symCong_lower A h), Matrix.det_of_isLowerTriangular _ h]
  simp [Fin.prod_univ_succ,symCong,lo,hi,h01,h02,h03,h12,h13,h23]
  ring

theorem symCong_upper (A : Matrix (Fin 4) (Fin 4) K)
    (h : A.IsUpperTriangular) :
    (symCong A).IsUpperTriangular := by
  have h10 : A 1 0=0 := h (i:=1) (j:=0) (by decide)
  have h20 : A 2 0=0 := h (i:=2) (j:=0) (by decide)
  have h30 : A 3 0=0 := h (i:=3) (j:=0) (by decide)
  have h21 : A 2 1=0 := h (i:=2) (j:=1) (by decide)
  have h31 : A 3 1=0 := h (i:=3) (j:=1) (by decide)
  have h32 : A 3 2=0 := h (i:=3) (j:=2) (by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals simp [symCong,lo,hi,h10,h20,h30,h21,h31,h32]

theorem symCong_det_upper (A : Matrix (Fin 4) (Fin 4) K)
    (h : A.IsUpperTriangular) :
    (symCong A).det=A.det^5 := by
  have h10 : A 1 0=0 := h (i:=1) (j:=0) (by decide)
  have h20 : A 2 0=0 := h (i:=2) (j:=0) (by decide)
  have h30 : A 3 0=0 := h (i:=3) (j:=0) (by decide)
  have h21 : A 2 1=0 := h (i:=2) (j:=1) (by decide)
  have h31 : A 3 1=0 := h (i:=3) (j:=1) (by decide)
  have h32 : A 3 2=0 := h (i:=3) (j:=2) (by decide)
  rw [Matrix.det_of_isUpperTriangular (symCong_upper A h), Matrix.det_of_isUpperTriangular h]
  simp [Fin.prod_univ_succ,symCong,lo,hi,h10,h20,h30,h21,h31,h32]
  ring

theorem symCong_det_LU (A L U : Matrix (Fin 4) (Fin 4) K)
    (h : A=L*U) (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) :
    (symCong A).det=A.det^5 := by
  rw [h,symCong_mul,Matrix.det_mul,Matrix.det_mul,symCong_det_lower L hL,symCong_det_upper U hU]
  ring


section Actual
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface

/-- Actual positive six-cosh Gram admits explicit triangular elimination
without pivoting. The first two nontrivial leading minors are negative. -/
theorem gram_LU (r a b o c d : ℝ) (hr : 1<r) (ha : 1<a) (hd : 1<d) :
    ∃ L U : Matrix (Fin 4) (Fin 4) ℝ,
      L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ gram r a b o c d=L*U := by
  let p := 1-r^2
  let x := -d-a*r
  let y := -c-b*r
  let l := x/p
  let m := y/p
  let q := 1-a^2-l*x
  let z := -o-a*b-l*y
  have hp : p≠0 := by dsimp [p]; nlinarith
  have hL : l*p=x := div_mul_cancel₀ _ hp
  have hM : m*p=y := div_mul_cancel₀ _ hp
  have hcross : m*x=l*y := by dsimp [m,l]; ring
  have hpq : p*q= -D1 r a d := by
    dsimp [q,l,p,x,D1]
    field_simp [show 1-r^2≠0 from hp]
    ring
  have hD : 0<D1 r a d := by
    unfold D1
    nlinarith [mul_pos (mul_pos (show 0<r by linarith) (show 0<a by linarith)) (show 0<d by linarith),
      sq_nonneg (r-1),sq_nonneg (a-1),sq_nonneg (d-1)]
  have hq : q≠0 := by intro h; rw [h,mul_zero] at hpq; linarith
  let n := z/q
  have hN : n*q=z := div_mul_cancel₀ _ hq
  let w := 1-b^2-m*y-n*z
  let L : Matrix (Fin 4) (Fin 4) ℝ := !![1,0,0,0; -r,1,0,0; -a,l,1,0; -b,m,n,1]
  let U : Matrix (Fin 4) (Fin 4) ℝ := !![1,-r,-a,-b; 0,p,x,y; 0,0,q,z; 0,0,0,w]
  refine ⟨L,U,?_,?_,?_⟩
  · intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;> norm_num at h
    all_goals rfl
  · intro i j h
    change j < i at h
    fin_cases i <;> fin_cases j <;> norm_num at h
    all_goals rfl
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gram,L,U,Matrix.mul_apply,Fin.sum_univ_succ,hL,hM,hN,hcross] <;>
      dsimp [q,z,w,x,y,p] <;> ring

/-- Exact determinant of the ten-coordinate symmetric congruence for the
actual ordinary or generalized positive length Gram (no nonsingularity
assumption needed for this polynomial identity). -/
theorem symCong_det_gram (r a b o c d : ℝ) (hr : 1<r) (ha : 1<a) (hd : 1<d) :
    (symCong (gram r a b o c d)).det=(gram r a b o c d).det^5 := by
  obtain ⟨L,U,hL,hU,h⟩ := gram_LU r a b o c d hr ha hd
  exact symCong_det_LU _ _ _ h hL hU

theorem symCong_one : symCong (1 : Matrix (Fin 4) (Fin 4) K)=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symCong,lo,hi,Matrix.one_apply]

/-- At a nonsingular actual Gram, the inverse congruence also has the
exact fifth-power determinant. -/
theorem symCong_det_inverse_gram (r a b o c d : ℝ) (hr : 1<r)
    (ha : 1<a) (hd : 1<d) (hn : (gram r a b o c d).det≠0) :
    (symCong (gram r a b o c d)⁻¹).det=(gram r a b o c d)⁻¹.det^5 := by
  let G := gram r a b o c d
  have hG : IsUnit G.det := isUnit_iff_ne_zero.mpr hn
  have hm := Matrix.nonsing_inv_mul G hG
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => (symCong M).det) hm
  rw [symCong_mul,Matrix.det_mul,symCong_one,Matrix.det_one,
    symCong_det_gram r a b o c d hr ha hd] at h
  have h' := congrArg Matrix.det hm
  rw [Matrix.det_mul,Matrix.det_one] at h'
  change (symCong G⁻¹).det=G⁻¹.det^5
  change (symCong G⁻¹).det*G.det^5=1 at h
  have ht : G⁻¹.det^5*G.det^5=1 := by rw [← mul_pow,h']; norm_num
  exact mul_right_cancel₀ (pow_ne_zero _ hn) (h.trans ht.symm)

end Actual

section Chart
abbrev Coord := Sum (Fin 4) (Fin 6)
def elo : Fin 6 → Fin 4 := ![0,0,0,2,1,1]
def ehi : Fin 6 → Fin 4 := ![1,2,3,3,3,2]
def coordEquiv : Coord ≃ Fin 10 where
  toFun := Sum.elim (![0,4,7,9]) (![1,2,3,8,6,5])
  invFun := ![Sum.inl 0,Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inl 1,
    Sum.inr 5,Sum.inr 4,Sum.inl 2,Sum.inr 3,Sum.inl 3]
  left_inv := by intro i; rcases i with i|i <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def pack (S : Matrix (Fin 4) (Fin 4) ℝ) : Coord → ℝ :=
  Sum.elim (fun i=>S i i) (fun e=>S (elo e) (ehi e))

def dCong (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix Coord Coord ℝ :=
  (symCong A).submatrix coordEquiv coordEquiv

theorem dCong_det (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (dCong A).det=(symCong A).det := by
  exact Matrix.det_submatrix_equiv_self coordEquiv (symCong A)

theorem dCong_action (A S : Matrix (Fin 4) (Fin 4) ℝ) (hs : S.IsSymm) :
    dCong A *ᵥ pack S = pack (A*S*Aᵀ) := by
  have h01 := hs.apply 0 1
  have h02 := hs.apply 0 2
  have h03 := hs.apply 0 3
  have h12 := hs.apply 1 2
  have h13 := hs.apply 1 3
  have h23 := hs.apply 2 3
  funext i
  rcases i with i|i <;> fin_cases i <;>
    simp [dCong,pack,coordEquiv,elo,ehi,symCong,lo,hi,Matrix.mulVec,dotProduct,
      Fintype.sum_sum_type,Fin.sum_univ_succ,Matrix.mul_apply,Matrix.transpose_apply,
      h01,h02,h03,h12,h13,h23] <;> ring

def scIn (G : Matrix (Fin 4) (Fin 4) ℝ) : Matrix Coord Coord ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℝ) (0 : Matrix (Fin 4) (Fin 6) ℝ)
    (Matrix.of fun e j => (if j=elo e then G (elo e) (ehi e)/2 else 0)+
      (if j=ehi e then G (elo e) (ehi e)/2 else 0)) (1 : Matrix (Fin 6) (Fin 6) ℝ)

def scOut (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix Coord Coord ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℝ) (0 : Matrix (Fin 4) (Fin 6) ℝ)
    (Matrix.of fun e j => -(if j=elo e then A (elo e) (ehi e)/(2*A j j) else 0)-
      (if j=ehi e then A (elo e) (ehi e)/(2*A j j) else 0)) (1 : Matrix (Fin 6) (Fin 6) ℝ)

def sd (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i=>if i=j then 1 else 0)

theorem scIn_det (G : Matrix (Fin 4) (Fin 4) ℝ) : (scIn G).det=1 := by
  unfold scIn
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,mul_one]

theorem scOut_det (A : Matrix (Fin 4) (Fin 4) ℝ) : (scOut A).det=1 := by
  unfold scOut
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,mul_one]

theorem scIn_scale_col (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ i, G i i=1) (j : Fin 4) :
    (scIn G) *ᵥ Pi.single (Sum.inl j : Coord) 1 =
      pack ((1/2:ℝ) • (sd j*G+G*sd j)) := by
  rw [Matrix.mulVec_single_one]
  funext i
  rcases i with i|i <;> fin_cases i <;> fin_cases j <;>
    simp [scIn,pack,sd,elo,ehi,Matrix.fromBlocks,Matrix.of_apply,Matrix.col_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Matrix.one_apply,Matrix.diagonal_apply,hG] <;> ring

theorem scaling_congruence_cancel (A G : Matrix (Fin 4) (Fin 4) ℝ)
    (ha : A.IsSymm) (hag : A*G=1) (hga : G*A=1) (j : Fin 4) :
    A * ((1/2:ℝ) • (sd j*G+G*sd j))*Aᵀ =
      (1/2:ℝ) • (A*sd j+sd j*A) := by
  rw [ha]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
  congr 1
  congr 1
  · rw [Matrix.mul_assoc,Matrix.mul_assoc,hga,Matrix.mul_one]
  · rw [← Matrix.mul_assoc A G, hag, Matrix.one_mul]

theorem scale_col_symm (G : Matrix (Fin 4) (Fin 4) ℝ) (hs : G.IsSymm) (j : Fin 4) :
    (((1/2:ℝ) • (sd j*G+G*sd j))).IsSymm := by
  unfold Matrix.IsSymm
  rw [Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_mul,
    Matrix.transpose_mul,hs,show (sd j)ᵀ=sd j from Matrix.isSymm_diagonal _]
  rw [add_comm]

theorem scOut_scale_col (A : Matrix (Fin 4) (Fin 4) ℝ)
    (ha : ∀ i, A i i≠0) (j : Fin 4) :
    scOut A *ᵥ pack ((1/2:ℝ) • (A*sd j+sd j*A)) =
      fun i => match i with
      | Sum.inl k => if k=j then A k k else 0
      | Sum.inr _ => 0 := by
  funext i
  rcases i with i|i <;> fin_cases i <;> fin_cases j <;>
    simp [scOut,pack,sd,elo,ehi,Matrix.fromBlocks,Matrix.of_apply,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
      Fin.sum_univ_succ,Matrix.mul_apply,Matrix.one_apply,Matrix.diagonal_apply] <;>
    field_simp [ha] <;> ring

/-- Exact algebraic chart differential before the row factors
sqrt(a_i a_j) are divided out. The diagonal-scale columns cancel. -/
def chartJac (A G : Matrix (Fin 4) (Fin 4) ℝ) : Matrix Coord Coord ℝ :=
  scOut A * dCong A * scIn G

theorem chartJac_scale_col (A G : Matrix (Fin 4) (Fin 4) ℝ)
    (ha : A.IsSymm) (hg : G.IsSymm) (hdiag : ∀ i, G i i=1)
    (han : ∀ i, A i i≠0) (hag : A*G=1) (hga : G*A=1) (j : Fin 4) :
    chartJac A G *ᵥ Pi.single (Sum.inl j : Coord) 1 =
      fun i => match i with
      | Sum.inl k => if k=j then A k k else 0
      | Sum.inr _ => 0 := by
  unfold chartJac
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    scIn_scale_col G hdiag, dCong_action _ _ (scale_col_symm G hg j),
    scaling_congruence_cancel A G ha hag hga,
    scOut_scale_col A han]

def normOffJac (A G : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (chartJac A G).submatrix Sum.inr Sum.inr

/-- The six-coordinate scaled normalization derivative determinant
is exactly the full congruence determinant divided by the four
inverse-Gram diagonal factors. -/
theorem normOffJac_det_identity (A G : Matrix (Fin 4) (Fin 4) ℝ)
    (ha : A.IsSymm) (hg : G.IsSymm) (hdiag : ∀ i, G i i=1)
    (han : ∀ i, A i i≠0) (hag : A*G=1) (hga : G*A=1) :
    (∏ i, A i i)*(normOffJac A G).det=(symCong A).det := by
  have hc : chartJac A G =
      Matrix.fromBlocks (Matrix.diagonal (fun i=>A i i))
        ((chartJac A G).submatrix Sum.inl Sum.inr) 0 (normOffJac A G) := by
    ext i j
    rcases j with j|j
    · have hh := chartJac_scale_col A G ha hg hdiag han hag hga j
      rw [Matrix.mulVec_single_one] at hh
      have hh' := congrFun hh i
      rcases i with i|i <;> simpa [Matrix.col_apply,Matrix.diagonal_apply] using hh'
    · rcases i with i|i <;> rfl
  have h := congrArg Matrix.det hc
  rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_diagonal] at h
  rw [← h,chartJac,Matrix.det_mul,Matrix.det_mul,scOut_det,scIn_det,dCong_det,one_mul,mul_one]

end Chart

section Attachment
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface

def faceRad (r a b o c d : ℝ) : Fin 4→ℝ :=
  ![D1 d c o,D1 a b o,D2 r b c,D1 r a d]

theorem faceRad_pos (r a b o c d : ℝ)
    (hr : 1<r) (ha : 1<a) (hb : 1<b) (ho : 1<o) (hc : 1<c) (hd : 1<d) (i : Fin 4) :
    0<faceRad r a b o c d i := by
  have f (x y z : ℝ) (hx : 1<x) (hy : 1<y) (hz : 1<z) : 0<D1 x y z := by
    unfold D1
    nlinarith [mul_pos (mul_pos (show 0<x by linarith) (show 0<y by linarith)) (show 0<z by linarith),
      sq_nonneg (x-1),sq_nonneg (y-1),sq_nonneg (z-1)]
  fin_cases i
  · exact f d c o hd hc ho
  · exact f a b o ha hb ho
  · exact f r b c hr hb hc
  · exact f r a d hr ha hd

theorem gram_adjugate_diag (r a b o c d : ℝ) (i : Fin 4) :
    (gram r a b o c d).adjugate i i= -faceRad r a b o c d i := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  fin_cases i <;>
    norm_num [gram,faceRad,D1,D2,Matrix.det_fin_three,Matrix.det_fin_two,
      Matrix.submatrix_apply,Fin.sum_univ_succ,Matrix.of_apply,Fin.succAbove] <;> ring

theorem gram_inverse_diag (r a b o c d : ℝ)
    (hn : (gram r a b o c d).det≠0) (i : Fin 4) :
    (gram r a b o c d)⁻¹ i i=faceRad r a b o c d i/(-(gram r a b o c d).det) := by
  rw [Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr hn), Matrix.smul_apply,
    Units.val_inv_eq_inv_val,IsUnit.unit_spec,gram_adjugate_diag]
  simp [div_eq_mul_inv,mul_comm]

/-- Native exact signed six-dimensional normalized differential determinant
for the actual nondegenerate original Gram. -/
theorem normOffJac_det_gram (r a b o c d : ℝ)
    (hr : 1<r) (ha : 1<a) (hb : 1<b) (ho : 1<o) (hc : 1<c) (hd : 1<d)
    (hn : (gram r a b o c d).det<0) :
    ((-(gram r a b o c d).det)*(∏ i, faceRad r a b o c d i))*
      (normOffJac (gram r a b o c d)⁻¹ (gram r a b o c d)).det= -1 := by
  let G := gram r a b o c d
  let A := G⁻¹
  have hG : G.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hgdiag (i : Fin 4) : G i i=1 := by fin_cases i <;> rfl
  have hne : G.det≠0 := hn.ne
  have hA (i : Fin 4) : A i i=faceRad r a b o c d i/(-G.det) :=
    gram_inverse_diag r a b o c d hne i
  have han (i : Fin 4) : A i i≠0 := by
    rw [hA]
    exact div_ne_zero (faceRad_pos r a b o c d hr ha hb ho hc hd i).ne' (neg_ne_zero.mpr hne)
  have hh := normOffJac_det_identity A G hG.inv hG hgdiag han
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne))
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne))
  rw [symCong_det_inverse_gram r a b o c d hr ha hd hne] at hh
  have hdA : A.det=G.det⁻¹ := by
    change G⁻¹.det=G.det⁻¹
    rw [Matrix.det_nonsing_inv]
    exact Ring.inverse_eq_inv _
  change (∏ i, A i i)*(normOffJac A G).det=A.det^5 at hh
  simp_rw [hA] at hh
  rw [Finset.prod_div_distrib, Finset.prod_const,Finset.card_univ,Fintype.card_fin,hdA] at hh
  change ((-G.det)*(∏ i,faceRad r a b o c d i))*(normOffJac A G).det= -1
  field_simp [hne] at hh
  nlinarith only [hh]

/-- Original complementary-edge permutation in the actual six-slot order. -/
def oppMat : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0,0,0,1,0,0;
    0,0,0,0,1,0;
    0,0,0,0,0,1;
    1,0,0,0,0,0;
    0,1,0,0,0,0;
    0,0,1,0,0,0]

theorem oppMat_det : oppMat.det= -1 := by
  norm_num [oppMat,Matrix.det_succ_row_zero,Matrix.det_fin_three, Matrix.det_fin_two,
    Matrix.det_fin_one,Matrix.det_fin_zero,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Matrix.of_apply,Fin.succAbove]

/-- The exact sine-normalization-cancelled stiffness matrix on strictly
positive true-length coordinates. In the geometric derivation t_i is sinh
of the corresponding length; this algebraic determinant holds for any
nonzero t, because its diagonal effect is a similarity. -/
def stiffnessMatrix (r a b o c d : ℝ) (t : Fin 6→ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Real.sqrt (-(gram r a b o c d).det) •
    (Matrix.diagonal (fun i=>(t i)⁻¹)*oppMat*
      normOffJac (gram r a b o c d)⁻¹ (gram r a b o c d)*Matrix.diagonal t)

theorem stiffnessMatrix_det (r a b o c d : ℝ)
    (hr : 1<r) (ha : 1<a) (hb : 1<b) (ho : 1<o) (hc : 1<c) (hd : 1<d)
    (hn : (gram r a b o c d).det<0) (t : Fin 6→ℝ) (ht : ∀ i,t i≠0) :
    (∏ i,faceRad r a b o c d i)*(stiffnessMatrix r a b o c d t).det =
      ((gram r a b o c d).det)^2 := by
  let G := gram r a b o c d
  let Q := normOffJac G⁻¹ G
  have hQ := normOffJac_det_gram r a b o c d hr ha hb ho hc hd hn
  change (-G.det*(∏ i,faceRad r a b o c d i))*Q.det= -1 at hQ
  have hG : 0< -G.det := by exact neg_pos.mpr hn
  have hs : (Real.sqrt (-G.det))^6=(-G.det)^3 := by
    rw [show 6=2*3 by decide, pow_mul,Real.sq_sqrt hG.le]
  have hp : (∏ i,t i)≠0 := Finset.prod_ne_zero_iff.mpr fun i _=>ht i
  unfold stiffnessMatrix
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal, oppMat_det, Fintype.card_fin]
  change (∏ i,faceRad r a b o c d i)*((Real.sqrt (-G.det))^6*
    (((∏ i,(t i)⁻¹)*(-1)*Q.det)*(∏ i,t i)))=G.det^2
  rw [hs,Finset.prod_inv_distrib]
  field_simp [hp]
  nlinarith only [congrArg (fun z:ℝ=>G.det^2*z) hQ]

#print axioms oppMat_det
#print axioms stiffnessMatrix_det

end Attachment

#print axioms normOffJac_det_identity
#print axioms normOffJac_det_gram
#print axioms symCong_mul
#print axioms symCong_det_LU
#print axioms gram_LU
#print axioms symCong_det_gram
#print axioms symCong_det_inverse_gram

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSymmetricCongruence

