/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual fourth-frame cyclic residual tangent and normalized gauge-free kernel. -/
import D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
set_option autoImplicit false
open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersExtensionCriticalJacobian
open KramersCommonPhaseAutocorrelation

/-- Literal first and second complex components of a right pure imaginary
quaternion tangent to a diagonal row. -/
def tangentFirst (a b : Fin 3 → ℂ) (t : Fin 3 → ℝ) (w : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  Complex.I * (t i : ℂ) * a i - b i * conj (w i)

def tangentSecond (a b : Fin 3 → ℂ) (t : Fin 3 → ℝ) (w : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  a i * w i - Complex.I * (t i : ℂ) * b i

def stepRow (a da : Fin 3 → ℂ) (e : ℝ) (i : Fin 3) : ℂ := a i + (e : ℂ) * da i

def crossLinear (a da : Fin 3 → ℂ) : ℂ := cross da a + cross a da

/-- Exact first-order coefficient and quadratic remainder of a literal
three-cycle complex autocorrelation along a real affine row update. -/
theorem cyclic_residual_expansion (a da : Fin 3 → ℂ) (e : ℝ) :
    cross (stepRow a da e) (stepRow a da e) =
      cross a a + (e : ℂ) * crossLinear a da + (e : ℂ)^2 * cross da da := by
  simp only [cross, crossLinear, stepRow, map_add, map_mul, Complex.conj_ofReal]
  ring

/-- The actual relative first component transports the right tangent
itself; this is the explicit quaternion component multiplication law. -/
theorem relative_first_tangent_update (a b c d : Fin 3 → ℂ) (t : Fin 3 → ℝ)
    (w : Fin 3 → ℂ) (e : ℝ) :
    firstRelative a b (stepRow c (tangentFirst c d t w) e)
      (stepRow d (tangentSecond c d t w) e) 1 1 1 1 =
      stepRow (firstRelative a b c d 1 1 1 1)
        (tangentFirst (firstRelative a b c d 1 1 1 1)
          (secondRelative a b c d 1 1 1 1) t w) e := by
  funext i
  simp only [firstRelative, secondRelative, stepRow, tangentFirst, tangentSecond, one_mul,
    map_add, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem relative_second_tangent_update (a b c d : Fin 3 → ℂ) (t : Fin 3 → ℝ)
    (w : Fin 3 → ℂ) (e : ℝ) :
    secondRelative a b (stepRow c (tangentFirst c d t w) e)
      (stepRow d (tangentSecond c d t w) e) 1 1 1 1 =
      stepRow (secondRelative a b c d 1 1 1 1)
        (tangentSecond (firstRelative a b c d 1 1 1 1)
          (secondRelative a b c d 1 1 1 1) t w) e := by
  funext i
  simp only [firstRelative, secondRelative, stepRow, tangentFirst, tangentSecond, one_mul,
    map_add, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- Four actual complex residuals of the fourth diagonal row: own flatness
and flatness of both components of the relative row to the fixed third frame. -/
def extensionResidual (a b c d : Fin 3 → ℂ) : ℂ × ℂ × ℂ × ℂ :=
  (cross c c, cross d d,
    cross (firstRelative a b c d 1 1 1 1) (firstRelative a b c d 1 1 1 1),
    cross (secondRelative a b c d 1 1 1 1) (secondRelative a b c d 1 1 1 1))

/-- The eight real coefficients (four complex) of the actual extension
residual tangent, for nine real quaternion right tangent parameters. -/
def extensionLinear (a b c d : Fin 3 → ℂ) (t : Fin 3 → ℝ) (w : Fin 3 → ℂ) :
    ℂ × ℂ × ℂ × ℂ :=
  let h := firstRelative a b c d 1 1 1 1
  let k := secondRelative a b c d 1 1 1 1
  (crossLinear c (tangentFirst c d t w), crossLinear d (tangentSecond c d t w),
    crossLinear h (tangentFirst h k t w), crossLinear k (tangentSecond h k t w))

/-- Exact actual four-residual expansion; the relative row update and the
cyclic derivative are composed, so the displayed linear map is not an
assumed formal Jacobian. -/
theorem extension_residual_expansion (a b c d : Fin 3 → ℂ) (t : Fin 3 → ℝ)
    (w : Fin 3 → ℂ) (e : ℝ) :
    let dc := tangentFirst c d t w
    let dd := tangentSecond c d t w
    let h := firstRelative a b c d 1 1 1 1
    let k := secondRelative a b c d 1 1 1 1
    let dh := tangentFirst h k t w
    let dk := tangentSecond h k t w
    extensionResidual a b (stepRow c dc e) (stepRow d dd e) =
      (cross c c + (e : ℂ) * (extensionLinear a b c d t w).1 + (e : ℂ)^2 * cross dc dc,
       cross d d + (e : ℂ) * (extensionLinear a b c d t w).2.1 + (e : ℂ)^2 * cross dd dd,
       cross h h + (e : ℂ) * (extensionLinear a b c d t w).2.2.1 + (e : ℂ)^2 * cross dh dh,
       cross k k + (e : ℂ) * (extensionLinear a b c d t w).2.2.2 + (e : ℂ)^2 * cross dk dk) := by
  dsimp [extensionResidual, extensionLinear]
  rw [relative_first_tangent_update, relative_second_tangent_update]
  repeat rw [cyclic_residual_expansion]

private theorem crossLinear_phase_shift (a da : Fin 3 → ℂ) (z : ℝ) :
    crossLinear a (fun i => da i+Complex.I * (z : ℂ) * a i) = crossLinear a da := by
  simp only [crossLinear, cross, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem tangentFirst_shift (a b : Fin 3 → ℂ) (t : Fin 3 → ℝ) (w : Fin 3 → ℂ) (z : ℝ) :
    tangentFirst a b (fun i=>t i+z) w =
      fun i => tangentFirst a b t w i+Complex.I*(z:ℂ)*a i := by
  funext i; simp [tangentFirst,Complex.ofReal_add]; ring

private theorem tangentSecond_shift (a b : Fin 3 → ℂ) (t : Fin 3 → ℝ) (w : Fin 3 → ℂ) (z : ℝ) :
    tangentSecond a b (fun i=>t i+z) w =
      fun i => tangentSecond a b t w i+Complex.I*(((-z):ℝ):ℂ)*b i := by
  funext i; simp [tangentSecond,Complex.ofReal_add]; ring

/-- Exact infinitesimal right-circle gauge invariance for the actual
extension residual. -/
theorem extensionLinear_gauge_shift (a b c d : Fin 3 → ℂ) (t : Fin 3 → ℝ)
    (w : Fin 3 → ℂ) (z : ℝ) :
    extensionLinear a b c d (fun i=>t i+z) w = extensionLinear a b c d t w := by
  simp only [extensionLinear, tangentFirst_shift, tangentSecond_shift, crossLinear_phase_shift]

/-- A non-gauge actual tangent kernel exists precisely when the normalized
slice t(0)=0 contains a nonzero kernel tangent. This is the eight-real-variable
slice used by the determinant-zero extension reduction. -/
theorem extension_nongauge_kernel_iff (a b c d : Fin 3 → ℂ) :
    (∃ (t : Fin 3 → ℝ) (w : Fin 3 → ℂ),
      extensionLinear a b c d t w=(0,0,0,0) ∧
        ∃ i, t i≠t 0 ∨ w i≠0) ↔
    (∃ (t : Fin 3 → ℝ) (w : Fin 3 → ℂ),
      t 0=0 ∧ extensionLinear a b c d t w=(0,0,0,0) ∧
        ∃ i, t i≠0 ∨ w i≠0) := by
  constructor
  · rintro ⟨t,w,ht,⟨i,hi⟩⟩
    refine ⟨fun j=>t j-t 0,w,by simp,?_,i,?_⟩
    · have he := extensionLinear_gauge_shift a b c d t w (-t 0)
      simpa [sub_eq_add_neg,ht] using he
    · rcases hi with h|h
      · left; exact sub_ne_zero.mpr h
      · right; exact h
  · rintro ⟨t,w,h0,ht,hi⟩
    exact ⟨t,w,ht,by simpa [h0] using hi⟩

#print axioms cyclic_residual_expansion
#print axioms relative_first_tangent_update
#print axioms relative_second_tangent_update
#print axioms extension_residual_expansion
#print axioms extensionLinear_gauge_shift
#print axioms extension_nongauge_kernel_iff

private def sliceT (x : Fin 8 → ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then x 0 else x 1

private def sliceW (x : Fin 8 → ℝ) (i : Fin 3) : ℂ :=
  if i = 0 then ⟨x 2, x 3⟩ else if i = 1 then ⟨x 4, x 5⟩ else ⟨x 6, x 7⟩

private def residualCoords (y : ℂ × ℂ × ℂ × ℂ) (i : Fin 8) : ℝ :=
  if i = 0 then y.1.re else if i = 1 then y.1.im else
  if i = 2 then y.2.1.re else if i = 3 then y.2.1.im else
  if i = 4 then y.2.2.1.re else if i = 5 then y.2.2.1.im else
  if i = 6 then y.2.2.2.re else y.2.2.2.im

/-- The eight explicit real tangent coordinates of the actual extension residual. -/
def extensionSliceDerivative (a b c d : Fin 3 → ℂ) (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  residualCoords (extensionLinear a b c d (sliceT x) (sliceW x))


private theorem tangentFirst_add (a b : Fin 3 → ℂ) (t t' : Fin 3 → ℝ) (w w' : Fin 3 → ℂ) :
    tangentFirst a b (t+t') (w+w')=tangentFirst a b t w+tangentFirst a b t' w' := by
  funext i
  simp only [tangentFirst,Pi.add_apply,Complex.ofReal_add,map_add]
  ring

private theorem tangentSecond_add (a b : Fin 3 → ℂ) (t t' : Fin 3 → ℝ) (w w' : Fin 3 → ℂ) :
    tangentSecond a b (t+t') (w+w')=tangentSecond a b t w+tangentSecond a b t' w' := by
  funext i
  simp only [tangentSecond,Pi.add_apply,Complex.ofReal_add]
  ring

private theorem crossLinear_add (a b c : Fin 3 → ℂ) :
    crossLinear a (b+c)=crossLinear a b+crossLinear a c := by
  simp only [crossLinear,cross,Pi.add_apply,map_add]
  ring

private theorem extensionLinear_add (a b c d : Fin 3 → ℂ) (t t' : Fin 3 → ℝ)
    (w w' : Fin 3 → ℂ) :
    extensionLinear a b c d (t+t') (w+w')=extensionLinear a b c d t w+extensionLinear a b c d t' w' := by
  simp only [extensionLinear,tangentFirst_add,tangentSecond_add,crossLinear_add,Prod.mk_add_mk]

private theorem tangentFirst_smul (a b : Fin 3 → ℂ) (r : ℝ) (t : Fin 3 → ℝ) (w : Fin 3 → ℂ) :
    tangentFirst a b (r • t) (r • w)=r • tangentFirst a b t w := by
  funext i
  simp only [tangentFirst,Pi.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  ring

private theorem tangentSecond_smul (a b : Fin 3 → ℂ) (r : ℝ) (t : Fin 3 → ℝ) (w : Fin 3 → ℂ) :
    tangentSecond a b (r • t) (r • w)=r • tangentSecond a b t w := by
  funext i
  simp only [tangentSecond,Pi.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]
  ring

private theorem crossLinear_smul (a b : Fin 3 → ℂ) (r : ℝ) :
    crossLinear a (r • b)=r • crossLinear a b := by
  simp only [crossLinear,cross,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
  ring

private theorem extensionLinear_smul (a b c d : Fin 3 → ℂ) (r : ℝ) (t : Fin 3 → ℝ)
    (w : Fin 3 → ℂ) :
    extensionLinear a b c d (r • t) (r • w)=r • extensionLinear a b c d t w := by
  simp only [extensionLinear,tangentFirst_smul,tangentSecond_smul,crossLinear_smul,Prod.smul_mk]

private theorem sliceT_add (x y : Fin 8 → ℝ) : sliceT (x+y)=sliceT x+sliceT y := by
  funext i; fin_cases i <;> simp [sliceT]

private theorem sliceW_add (x y : Fin 8 → ℝ) : sliceW (x+y)=sliceW x+sliceW y := by
  funext i; fin_cases i <;> apply Complex.ext <;> simp [sliceW]

private theorem sliceT_smul (r : ℝ) (x : Fin 8 → ℝ) : sliceT (r • x)=r • sliceT x := by
  funext i; fin_cases i <;> simp [sliceT]

private theorem sliceW_smul (r : ℝ) (x : Fin 8 → ℝ) : sliceW (r • x)=r • sliceW x := by
  funext i; fin_cases i <;> apply Complex.ext <;> simp [sliceW]

private theorem residualCoords_add (x y : ℂ × ℂ × ℂ × ℂ) :
    residualCoords (x+y)=residualCoords x+residualCoords y := by
  funext i; fin_cases i <;> simp [residualCoords]

private theorem residualCoords_smul (r : ℝ) (x : ℂ × ℂ × ℂ × ℂ) :
    residualCoords (r • x)=r • residualCoords x := by
  funext i; fin_cases i <;> simp [residualCoords]

private theorem linear_add (a b c d : Fin 3 → ℂ) (x y : Fin 8 → ℝ) :
    extensionSliceDerivative a b c d (x+y)=extensionSliceDerivative a b c d x+extensionSliceDerivative a b c d y := by
  simp only [extensionSliceDerivative,sliceT_add,sliceW_add,extensionLinear_add,residualCoords_add]

private theorem linear_smul (a b c d : Fin 3 → ℂ) (r : ℝ) (x : Fin 8 → ℝ) :
    extensionSliceDerivative a b c d (r • x)=r • extensionSliceDerivative a b c d x := by
  simp only [extensionSliceDerivative,sliceT_smul,sliceW_smul,extensionLinear_smul,residualCoords_smul]

private def sliceLinearMap (a b c d : Fin 3 → ℂ) : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun := extensionSliceDerivative a b c d
  map_add' := linear_add a b c d
  map_smul' := linear_smul a b c d

/-- Actual eight-real-variable Jacobian matrix in the slice t0=0. -/
noncomputable def extensionJacobian (a b c d : Fin 3 → ℂ) : Matrix (Fin 8) (Fin 8) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin 8)) (Pi.basisFun ℝ (Fin 8)) (sliceLinearMap a b c d)


/-- A literal Jacobian column is the corresponding unit-coordinate actual
residue tangent, making each matrix entry an explicit polynomial. -/
theorem extensionJacobian_entry (a b c d : Fin 3 → ℂ) (i j : Fin 8) :
    extensionJacobian a b c d i j=extensionSliceDerivative a b c d (Pi.single j 1) i := by
  unfold extensionJacobian
  rw [LinearMap.toMatrix_apply,Pi.basisFun_apply,Pi.basisFun_repr]
  rfl

/-- Literal matrix multiplication gives the actual normalized extension
derivative, not an independent coefficient matrix. -/
theorem extensionJacobian_mulVec (a b c d : Fin 3 → ℂ) (x : Fin 8 → ℝ) :
    (extensionJacobian a b c d).mulVec x=extensionSliceDerivative a b c d x := by
  unfold extensionJacobian
  have h := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ (Fin 8)) (Pi.basisFun ℝ (Fin 8))
    (sliceLinearMap a b c d) x
  have hx : ⇑((Pi.basisFun ℝ (Fin 8)).repr x)=x := by
    funext i; exact Pi.basisFun_repr ℝ (Fin 8) x i
  have hy : ⇑((Pi.basisFun ℝ (Fin 8)).repr ((sliceLinearMap a b c d) x))=extensionSliceDerivative a b c d x := by
    funext i; exact Pi.basisFun_repr ℝ (Fin 8) ((sliceLinearMap a b c d) x) i
  rw [hx,hy] at h
  exact h

private theorem residualCoords_eq_zero_iff (q : ℂ × ℂ × ℂ × ℂ) :
    residualCoords q=0 ↔ q=(0,0,0,0) := by
  constructor
  · intro h
    rcases q with ⟨a,b,c,d⟩
    have hv (i : Fin 8) : residualCoords (a,b,c,d) i=0 := congrFun h i
    have ha : a=0 := by
      apply Complex.ext <;> [simpa [residualCoords] using hv 0; simpa [residualCoords] using hv 1]
    have hb : b=0 := by
      apply Complex.ext <;> [simpa [residualCoords] using hv 2; simpa [residualCoords] using hv 3]
    have hc : c=0 := by
      apply Complex.ext <;> [simpa [residualCoords] using hv 4; simpa [residualCoords] using hv 5]
    have hd : d=0 := by
      apply Complex.ext <;> [simpa [residualCoords] using hv 6; simpa [residualCoords] using hv 7]
    simp [ha,hb,hc,hd]
  · intro h; rw [h]; funext i; fin_cases i <;> simp [residualCoords]

private theorem slice_zero_or_nongauge (x : Fin 8 → ℝ) :
    x≠0 ↔ ∃ i, sliceT x i≠0 ∨ sliceW x i≠0 := by
  constructor
  · intro h
    by_contra! hn
    apply h
    funext j
    have ht0 : x 0=0 := by simpa [sliceT] using (hn 1).1
    have ht1 : x 1=0 := by simpa [sliceT] using (hn 2).1
    have hw0 : x 2=0 := by simpa [sliceW] using congrArg Complex.re (hn 0).2
    have hw1 : x 3=0 := by simpa [sliceW] using congrArg Complex.im (hn 0).2
    have hw2 : x 4=0 := by simpa [sliceW] using congrArg Complex.re (hn 1).2
    have hw3 : x 5=0 := by simpa [sliceW] using congrArg Complex.im (hn 1).2
    have hw4 : x 6=0 := by simpa [sliceW] using congrArg Complex.re (hn 2).2
    have hw5 : x 7=0 := by simpa [sliceW] using congrArg Complex.im (hn 2).2
    fin_cases j <;> simp [ht0,ht1,hw0,hw1,hw2,hw3,hw4,hw5]
  · rintro ⟨i,h⟩ hx
    rw [hx] at h
    fin_cases i <;> simp [sliceT,sliceW,Complex.ext_iff] at h

private def packSlice (t : Fin 3 → ℝ) (w : Fin 3 → ℂ) (i : Fin 8) : ℝ :=
  if i=0 then t 1 else if i=1 then t 2 else
  if i=2 then (w 0).re else if i=3 then (w 0).im else
  if i=4 then (w 1).re else if i=5 then (w 1).im else
  if i=6 then (w 2).re else (w 2).im

private theorem unpackSlice (t : Fin 3 → ℝ) (w : Fin 3 → ℂ) (h : t 0=0) :
    sliceT (packSlice t w)=t ∧ sliceW (packSlice t w)=w := by
  constructor
  · funext i; fin_cases i <;> simp [sliceT,packSlice,h]
  · funext i; fin_cases i <;> apply Complex.ext <;> simp [sliceW,packSlice]

/-- The exact determinant of the actual normalized Jacobian vanishes iff
the original nine-variable residue tangent has a non-gauge kernel. -/
theorem extensionJacobian_det_zero_iff (a b c d : Fin 3 → ℂ) :
    (extensionJacobian a b c d).det=0 ↔
    ∃ (t : Fin 3 → ℝ) (w : Fin 3 → ℂ),
      extensionLinear a b c d t w=(0,0,0,0) ∧ ∃ i, t i≠t 0 ∨ w i≠0 := by
  rw [extension_nongauge_kernel_iff]
  rw [←Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨x,hx,hk⟩
    rw [extensionJacobian_mulVec] at hk
    have hz := (residualCoords_eq_zero_iff _).mp hk
    exact ⟨sliceT x,sliceW x,by simp [sliceT],hz,(slice_zero_or_nongauge x).mp hx⟩
  · rintro ⟨t,w,h0,hk,hn⟩
    obtain ⟨ht,hw⟩ := unpackSlice t w h0
    refine ⟨packSlice t w,?_,?_⟩
    · apply (slice_zero_or_nongauge _).mpr
      rwa [ht,hw]
    · rw [extensionJacobian_mulVec]
      apply (residualCoords_eq_zero_iff _).mpr
      rwa [ht,hw]

#print axioms extensionJacobian_entry
#print axioms extensionJacobian_mulVec
#print axioms extensionJacobian_det_zero_iff

end D5.S3.Quantum.FourierCircuit.Axial.KramersExtensionCriticalJacobian
