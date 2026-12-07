/- GID: D5/S3/Quantum/PureState/CubeAntipodeOptimality
   generality: I
   mirror-B: D5/B/S3/Quantum/PureState/CubeAntipodeOptimality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Optimal exact antipodal preparation on the eight cube rays with arbitrary finite CP branches and full tensor inputs. -/

import D5.S3.Quantum.PureState.CubeAntipodeInstruments
import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Sum
import Batteries.Tactic.OpenPrivate

open scoped ComplexConjugate
open Matrix

set_option autoImplicit false

namespace D5.S3.Quantum.PureState.CubeAntipodeOptimality

private def quartic (p : Fin 5 → ℂ) (z : ℂ) :=
  p 0 + p 1*z + p 2*z^2 + p 3*z^3 + p 4*z^4

private def antipodeEquation (p q : Fin 5 → ℂ) (u z : ℂ) :=
  u * quartic q z + z * quartic p z = 0

private theorem four_values (r a b c d : ℂ) (hr : r ≠ 0)
    (h₀ : a+b*r+c*r^2+d*r^3=0)
    (h₁ : a+b*(-r)+c*(-r)^2+d*(-r)^3=0)
    (h₂ : a+b*(Complex.I*r)+c*(Complex.I*r)^2+d*(Complex.I*r)^3=0)
    (h₃ : a+b*(-Complex.I*r)+c*(-Complex.I*r)^2+d*(-Complex.I*r)^3=0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have xi : Complex.I ^ 2 = -1 := Complex.I_sq
  have y₂ : a+b*Complex.I*r-c*r^2-d*Complex.I*r^3=0 := by
    linear_combination h₂ - c*r^2*xi - d*r^3*Complex.I*xi
  have y₃ : a-b*Complex.I*r-c*r^2+d*Complex.I*r^3=0 := by
    linear_combination h₃ - c*r^2*xi + d*r^3*Complex.I*xi
  have za : (4:ℂ)*a=0 := by linear_combination h₀+h₁+y₂+y₃
  have zb : (4:ℂ)*r*b=0 := by linear_combination h₀-h₁-Complex.I*y₂+Complex.I*y₃+2*b*r*xi-2*d*r^3*xi
  have zc : (4:ℂ)*r^2*c=0 := by linear_combination h₀+h₁-y₂-y₃
  have zd : (4:ℂ)*r^3*d=0 := by linear_combination h₀-h₁+Complex.I*y₂-Complex.I*y₃-2*b*r*xi+2*d*r^3*xi
  exact ⟨(mul_eq_zero.mp za).resolve_left (by norm_num),
    (mul_eq_zero.mp zb).resolve_left (mul_ne_zero (by norm_num) hr),
    (mul_eq_zero.mp zc).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr)),
    (mul_eq_zero.mp zd).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hr))⟩

private theorem reduced_equation (p q : Fin 5 → ℂ) (u z : ℂ)
    (h : antipodeEquation p q u z) (fourth : z^4 = u^2) :
    u*(q 0+u*p 3+u^2*q 4) + (u*q 1+p 0+u^2*p 4)*z +
    (u*q 2+p 1)*z^2+(u*q 3+p 2)*z^3 = 0 := by
  unfold antipodeEquation quartic at h
  linear_combination h - (u*q 4+p 3+p 4*z)*fourth

private theorem latitude_equations (p q : Fin 5 → ℂ) (u r : ℂ) (hr : r ≠ 0)
    (radius : r^2 = u) (law : ∀ z : ℂ,
      z = r ∨ z = -r ∨ z = Complex.I*r ∨ z = -Complex.I*r → antipodeEquation p q u z) :
    q 0+u*p 3+u^2*q 4 = 0 ∧ u*q 1+p 0+u^2*p 4 = 0 ∧
    u*q 2+p 1 = 0 ∧ u*q 3+p 2 = 0 := by
  have fifth : r^4 = u^2 := by rw [show r^4=(r^2)^2 by ring, radius]
  have fourth_I : Complex.I ^4 = 1 := by rw [show Complex.I^4 = (Complex.I^2)^2 by ring, Complex.I_sq]; norm_num
  have product := four_values r (u*(q 0+u*p 3+u^2*q 4)) (u*q 1+p 0+u^2*p 4)
    (u*q 2+p 1) (u*q 3+p 2) hr
    (reduced_equation p q u _ (law _ (Or.inl rfl)) fifth)
    (reduced_equation p q u _ (law _ (Or.inr (Or.inl rfl))) (by rw [show (-r)^4=r^4 by ring, fifth]))
    (reduced_equation p q u _ (law _ (Or.inr (Or.inr (Or.inl rfl)))) (by rw [mul_pow, fourth_I, one_mul, fifth]))
    (reduced_equation p q u _ (law _ (Or.inr (Or.inr (Or.inr rfl)))) (by rw [mul_pow, show (-Complex.I)^4=Complex.I^4 by ring, fourth_I, one_mul, fifth]))
  have u0 : u ≠ 0 := radius ▸ pow_ne_zero 2 hr
  exact ⟨(mul_eq_zero.mp product.1).resolve_left u0, product.2⟩

private theorem two_roots (u v a b : ℂ) (hne : u ≠ v)
    (hu : a+u*b=0) (hv : a+v*b=0) : a=0 ∧ b=0 := by
  have z : (u-v)*b=0 := by linear_combination hu-hv
  have hb : b=0 := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hne)
  simp [hb] at hu
  exact ⟨hu,hb⟩

private theorem coefficients (p q : Fin 5 → ℂ) (u v : ℂ) (different : u ≠ v)
    (hu : 1+u^2=4*u) (hv : 1+v^2=4*v)
    (U : q 0+u*p 3+u^2*q 4=0 ∧ u*q 1+p 0+u^2*p 4=0 ∧ u*q 2+p 1=0 ∧ u*q 3+p 2=0)
    (V : q 0+v*p 3+v^2*q 4=0 ∧ v*q 1+p 0+v^2*p 4=0 ∧ v*q 2+p 1=0 ∧ v*q 3+p 2=0) :
    p = ![p 4,0,0,-4*q 4,p 4] ∧ q = ![q 4,-4*p 4,0,0,q 4] := by
  have x := two_roots u v (q 0-q 4) (p 3+4*q 4) different
    (by linear_combination U.1-q 4*hu) (by linear_combination V.1-q 4*hv)
  have y := two_roots u v (p 0-p 4) (q 1+4*p 4) different
    (by linear_combination U.2.1-p 4*hu) (by linear_combination V.2.1-p 4*hv)
  have s := two_roots u v (p 1) (q 2) different
    (by simpa [add_comm] using U.2.2.1) (by simpa [add_comm] using V.2.2.1)
  have t := two_roots u v (p 2) (q 3) different
    (by simpa [add_comm] using U.2.2.2) (by simpa [add_comm] using V.2.2.2)
  constructor <;> funext i <;> fin_cases i <;> simp
  · exact sub_eq_zero.mp y.1
  · exact s.1
  · exact t.1
  · linear_combination x.2
  · exact sub_eq_zero.mp x.1
  · linear_combination y.2
  · exact s.2
  · exact t.2

/-- The promised eight Bloch spinors, encoded by their two squared radii. -/
def CubePromise (z : ℂ) (u : ℝ) : Prop :=
  0 < u ∧ conj z * z = (u:ℂ) ∧ z^4 = (u:ℂ)^2 ∧ 1+u^2=4*u

private lemma samples (u r : ℝ) (hr : 0 < r) (radius : r^2=u) (lat : 1+u^2=4*u)
    (z : ℂ) (hz : z = r ∨ z = -(r:ℂ) ∨ z = Complex.I*r ∨ z = -Complex.I*r) :
    CubePromise z u := by
  have hu : 0 < u := radius ▸ pow_pos hr 2
  have r2 : (r:ℂ)^2=(u:ℂ) := by exact_mod_cast radius
  have r4 : (r:ℂ)^4=(u:ℂ)^2 := by rw [show (r:ℂ)^4=((r:ℂ)^2)^2 by ring, r2]
  have xi : Complex.I^2 = -1 := Complex.I_sq
  have i4 : Complex.I^4 = 1 := by rw [show Complex.I^4=(Complex.I^2)^2 by ring, xi]; norm_num
  rcases hz with rfl|rfl|rfl|rfl
  · exact ⟨hu, by simpa [Complex.conj_ofReal, pow_two] using r2, r4, lat⟩
  · refine ⟨hu, ?_, ?_, lat⟩
    · simpa [map_neg, Complex.conj_ofReal, pow_two] using r2
    · rwa [show (-(r:ℂ))^4=(r:ℂ)^4 by ring]
  · refine ⟨hu, ?_, ?_, lat⟩
    · simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      linear_combination r2 - (r:ℂ)^2*xi
    · rw [mul_pow, i4, one_mul, r4]
  · refine ⟨hu, ?_, ?_, lat⟩
    · simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      linear_combination r2 - (r:ℂ)^2*xi
    · rw [mul_pow, show (-Complex.I)^4=Complex.I^4 by ring, i4, one_mul, r4]

/-- Exact antipodal output on all eight promises restricts the two polynomials
representing the Kraus operator to a two-dimensional space. -/
private theorem constrained_coefficients (p q : Fin 5 → ℂ)
    (onCube : ∀ z u, CubePromise z u → antipodeEquation p q u z) :
    p = ![p 4,0,0,-4*q 4,p 4] ∧ q = ![q 4,-4*p 4,0,0,q 4] := by
  let vMinus : ℝ := 2-Real.sqrt 3
  let vPlus : ℝ := 2+Real.sqrt 3
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have strict : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have posMinus : 0 < vMinus := by dsimp [vMinus]; nlinarith
  have posPlus : 0 < vPlus := by dsimp [vPlus]; linarith
  have distinct : (vMinus:ℂ) ≠ (vPlus:ℂ) := by
    exact_mod_cast (show vMinus ≠ vPlus by dsimp [vMinus,vPlus]; linarith)
  have lawMinus : 1 + vMinus^2 = 4*vMinus := by dsimp [vMinus]; nlinarith
  have lawPlus : 1 + vPlus^2 = 4*vPlus := by dsimp [vPlus]; nlinarith
  have get (u : ℝ) (pos : 0 < u) (lat : 1 + u^2 = 4*u) :
      q 0+(u:ℂ)*p 3+(u:ℂ)^2*q 4=0 ∧
      (u:ℂ)*q 1+p 0+(u:ℂ)^2*p 4=0 ∧ (u:ℂ)*q 2+p 1=0 ∧ (u:ℂ)*q 3+p 2=0 := by
    let r := Real.sqrt u
    have hr : 0 < r := Real.sqrt_pos.2 pos
    have rn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have eqr : r^2=u := Real.sq_sqrt pos.le
    have eqc : (r:ℂ)^2=(u:ℂ) := by exact_mod_cast eqr
    exact latitude_equations p q (u:ℂ) (r:ℂ) rn eqc
      (fun z h => onCube z u (samples u r hr eqr lat z h))
  exact coefficients p q (vMinus:ℂ) (vPlus:ℂ) distinct (by exact_mod_cast lawMinus)
    (by exact_mod_cast lawPlus) (get vMinus posMinus lawMinus) (get vPlus posPlus lawPlus)

private theorem below_four_zero (p q : Fin 5 → ℂ) (hp : p 4 = 0) (hq : q 4 = 0)
    (onCube : ∀ z u, CubePromise z u → antipodeEquation p q u z) :
    p = 0 ∧ q = 0 := by
  obtain ⟨h,k⟩ := constrained_coefficients p q onCube
  exact ⟨h.trans (by rw [hp,hq]; norm_num; ext i; fin_cases i),
    k.trans (by rw [hp,hq]; norm_num; ext i; fin_cases i)⟩

private noncomputable def weights : Fin 5 → ℂ := ![1,2,Real.sqrt 6,2,1]

private noncomputable def rowCoefficients (K : Matrix (Fin 2) (Fin 5) ℂ) (i : Fin 2) : Fin 5 → ℂ :=
  fun j => K i j * weights j

open CubeAntipodeInstruments.Four (dicke)

private theorem evaluates_row (K : Matrix (Fin 2) (Fin 5) ℂ) (i : Fin 2) (z : ℂ) :
    quartic (rowCoefficients K i) z = (K.mulVec (dicke z)) i := by
  simp [quartic, rowCoefficients, weights, dicke, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private theorem row_antipode (K : Matrix (Fin 2) (Fin 5) ℂ) (z : ℂ) (u : ℝ)
    (cube : CubePromise z u)
    (orthogonal : (K.mulVec (dicke z)) 0 + conj z*(K.mulVec (dicke z)) 1 = 0) :
    antipodeEquation (rowCoefficients K 0) (rowCoefficients K 1) u z := by
  unfold antipodeEquation
  rw [evaluates_row,evaluates_row]
  linear_combination z*orthogonal - (K.mulVec (dicke z) 1)*cube.2.1

private noncomputable def projectAddress (v : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![(v 0+v 4)/2, v 1, 0, v 3, (v 0+v 4)/2]

private theorem supported (K : Matrix (Fin 2) (Fin 5) ℂ)
    (exactOutput : ∀ z u, CubePromise z u →
      (K.mulVec (dicke z)) 0 + conj z*(K.mulVec (dicke z)) 1 = 0)
    (v : Fin 5 → ℂ) : K.mulVec (projectAddress v) = K.mulVec v := by
  have ⟨p,q⟩ := constrained_coefficients (rowCoefficients K 0) (rowCoefficients K 1)
    (fun z u h => row_antipode K z u h (exactOutput z u h))
  have row0eq : K 0 0 = K 0 4 := by
    simpa [rowCoefficients, weights] using congrFun p 0
  have row1eq : K 1 0 = K 1 4 := by
    simpa [rowCoefficients, weights] using congrFun q 0
  have wne : ((Real.sqrt 6):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  have row0zero : K 0 2 = 0 := by
    have h : K 0 2 * ((Real.sqrt 6):ℂ) = 0 := by simpa [rowCoefficients,weights] using congrFun p 2
    exact (mul_eq_zero.mp h).resolve_right wne
  have row1zero : K 1 2 = 0 := by
    have h : K 1 2 * ((Real.sqrt 6):ℂ) = 0 := by simpa [rowCoefficients,weights] using congrFun q 2
    exact (mul_eq_zero.mp h).resolve_right wne
  funext i
  fin_cases i <;> simp [projectAddress, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    row0eq,row1eq,row0zero,row1zero] <;> ring

private def energy {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i, Complex.normSq (v i)

private theorem projector_energy (z : ℂ) (u : ℝ) (h : CubePromise z u) :
    energy (projectAddress (dicke z)) = (2/3 : ℝ)*(1+u)^4 := by
  have hnorm : Complex.normSq z = u := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self, h.2.1]
  have endpts : (1+(z:ℂ)^4)/2=((1+u^2)/2 : ℝ) := by
    rw [h.2.2.1]
    push_cast
    rfl
  unfold energy
  simp only [projectAddress, dicke, Fin.sum_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.sum_univ_zero, Matrix.cons_val_one, Fin.isValue,
    Matrix.cons_val_fin_one]
  change Complex.normSq ((1+z^4)/2) +
    (Complex.normSq (2*z)+(Complex.normSq 0+
      (Complex.normSq (2*z^3)+(Complex.normSq ((1+z^4)/2)+0)))) =
    (2/3 : ℝ)*(1+u)^4
  rw [endpts]
  simp only [Complex.normSq_zero, Complex.normSq_ofReal, Complex.normSq_mul,
    map_pow, hnorm]
  norm_num [Complex.normSq_apply]
  linear_combination (-(1+u^2-4*u)/6)*h.2.2.2

/-- Any exact, trace-nonincreasing four-copy Kraus family has unnormalized
success weight at most two thirds of the input norm to the fourth power. -/
private theorem four_copy_upper {ι : Type} [Fintype ι] (K : ι → Matrix (Fin 2) (Fin 5) ℂ)
    (contractive : ∀ v, (∑ i, energy ((K i).mulVec v)) ≤ energy v)
    (exactOutput : ∀ i z u, CubePromise z u →
      ((K i).mulVec (dicke z)) 0 + conj z*((K i).mulVec (dicke z)) 1 = 0)
    (z : ℂ) (u : ℝ) (h : CubePromise z u) :
    (∑ i, energy ((K i).mulVec (dicke z))) / (1+u)^4 ≤ (2/3 : ℝ) := by
  have bound := contractive (projectAddress (dicke z))
  simp_rw [fun i => supported (K i) (exactOutput i) (dicke z)] at bound
  rw [projector_energy z u h] at bound
  apply (div_le_iff₀ (pow_pos (by linarith [h.1]) 4)).mpr
  exact bound

open D5.S3.Quantum.Foundation.FiniteKrausChannel (krausRepresentation)

/-- The rank-one matrix of a spinor in its finite computational basis. -/
def spinorProjector {ι : Type} (v : ι → ℂ) : Matrix ι ι ℂ :=
  vecMulVec v (star v)

private theorem trace_pure {ι : Type} [Fintype ι] (v : ι → ℂ) :
    (spinorProjector v).trace = (energy v : ℂ) := by
  unfold energy
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  change v j * conj (v j) = (Complex.normSq (v j) : ℂ)
  rw [Complex.normSq_eq_conj_mul_self, mul_comm]

private theorem pure_kraus {α β : Type} [Fintype α] (K : Matrix β α ℂ) (v : α → ℂ) :
    K * spinorProjector v * K.conjTranspose = spinorProjector (K.mulVec v) := by
  rw [spinorProjector, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  rfl

private def overlap (z : ℂ) (w : Fin 2 → ℂ) : ℂ := w 0 + conj z*w 1

private theorem expect_pure (z : ℂ) (w : Fin 2 → ℂ) :
    (star ![1,z]) ⬝ᵥ ((spinorProjector w).mulVec ![1,z]) = (Complex.normSq (overlap z w):ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp [spinorProjector, overlap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecMulVec_apply,
    Pi.star_apply, map_add, map_mul]
  ring

private theorem no_cancellation {ι : Type} [Fintype ι] (z : ℂ) (w : ι → Fin 2 → ℂ)
    (exactOutput : (∑ r, spinorProjector (w r)).mulVec ![1,z] = 0) :
    ∀ i, overlap z (w i) = 0 := by
  classical
  have h := congrArg (fun v : Fin 2 → ℂ => (star ![1,z]) ⬝ᵥ v) exactOutput
  have sum : (∑ r, Complex.normSq (overlap z (w r))) = 0 := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [Matrix.sum_mulVec, dotProduct_sum, dotProduct_zero, expect_pure] using h
  intro i
  have bound : Complex.normSq (overlap z (w i)) ≤ ∑ r, Complex.normSq (overlap z (w r)) :=
    Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (overlap z (w j))) (Finset.mem_univ i)
  rw [sum] at bound
  exact Complex.normSq_eq_zero.mp (le_antisymm bound (Complex.normSq_nonneg _))

open scoped CStarAlgebra ComplexOrder MatrixOrder

/-- The unnormalized symmetric tensor spinor for n identical copies. -/
private noncomputable def dickeDegree (n : Nat) (z : ℂ) (j : Fin (n+1)) : ℂ :=
  (Real.sqrt (Nat.choose n j.val) : ℂ) * z^j.val

private noncomputable def padRow {n : Nat} (K : Matrix (Fin 2) (Fin (n+1)) ℂ)
    (i : Fin 2) (j : Fin 5) : ℂ :=
  if inside : j.val < n+1 then K i ⟨j.val,inside⟩ * (Real.sqrt (Nat.choose n j.val) : ℂ)
  else 0

private theorem evaluates_padded_row (n : Nat) (hn : n ≤ 3)
    (K : Matrix (Fin 2) (Fin (n+1)) ℂ) (i : Fin 2) (z : ℂ) :
    quartic (padRow K i) z = (K.mulVec (dickeDegree n z)) i := by
  interval_cases n <;> norm_num [quartic, padRow, dickeDegree, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, pow_zero, Nat.choose] <;> ring

private theorem vanishes_before_four (n : Nat) (hn : n ≤ 3)
    (K : Matrix (Fin 2) (Fin (n+1)) ℂ)
    (law : ∀ (z : ℂ) (u : ℝ), CubePromise z u →
      overlap z (K.mulVec (dickeDegree n z)) = 0) (z : ℂ) :
    K.mulVec (dickeDegree n z) = 0 := by
  have term_top (i : Fin 2) : padRow K i 4 = 0 := by
    have outside : ¬ (4 : Fin 5).val < n + 1 := by
      change ¬ 4 < n+1
      omega
    rw [padRow, dite_eq_right outside]
  have ⟨p,q⟩ := below_four_zero (padRow K 0) (padRow K 1) (term_top 0) (term_top 1)
    (fun z u h => by
      unfold antipodeEquation
      rw [evaluates_padded_row n hn, evaluates_padded_row n hn]
      have proof := law z u h
      unfold overlap at proof
      linear_combination z*proof - (K.mulVec (dickeDegree n z) 1)*h.2.1)
  funext i
  fin_cases i
  · change (K.mulVec (dickeDegree n z)) 0 = 0
    rw [← evaluates_padded_row n hn, p]
    simp [quartic]
  · change (K.mulVec (dickeDegree n z)) 1 = 0
    rw [← evaluates_padded_row n hn, q]
    simp [quartic]

abbrev BitWords (n : Nat) := Finset (Fin n)

private noncomputable def scale (n : Nat) (j : Fin (n+1)) : ℂ :=
  Real.sqrt (Nat.choose n j.val)

private theorem scale_ne (n : Nat) (j : Fin (n+1)) : scale n j ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j.isLt))).ne'

private theorem scale_real (n : Nat) (j : Fin (n+1)) : conj (scale n j) = scale n j := by
  simp [scale]

private theorem scale_sq (n : Nat) (j : Fin (n+1)) :
    scale n j ^ 2 = (Nat.choose n j.val : ℂ) := by
  unfold scale
  exact_mod_cast Real.sq_sqrt (show 0 ≤ (Nat.choose n j.val : ℝ) by positivity)

/-- The computational basis indexes a bit string by the positions of its ones. -/
noncomputable def tensorSpinor (n : Nat) (z : ℂ) (w : BitWords n) : ℂ := z ^ w.card

/-- A column is the normalized uniform vector of bit strings of that weight. -/
private noncomputable def embedDicke (n : Nat) : Matrix (BitWords n) (Fin (n+1)) ℂ :=
  fun w j => if w.card = j.val then (scale n j)⁻¹ else 0

private theorem weight_card (n : Nat) (j : Fin (n+1)) :
    (Finset.univ.filter (fun w : BitWords n => w.card = j.val)).card = Nat.choose n j.val := by
  have c := Fintype.card_of_subtype (p := fun w : BitWords n => w.card = j.val)
    (Finset.univ.filter (fun w : BitWords n => w.card = j.val)) (fun x => by simp)
  rw [← c, Fintype.card_finset_len, Fintype.card_fin]

/-- The normalized Dicke embedding is an isometry. -/
private theorem embedDicke_isometry (n : Nat) :
    (embedDicke n).conjTranspose * embedDicke n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedDicke, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    have term (w : BitWords n) :
        star (if w.card = i.val then (scale n i)⁻¹ else 0) *
           (if w.card = i.val then (scale n i)⁻¹ else 0) =
        if w.card = i.val then (scale n i)⁻¹ * (scale n i)⁻¹ else 0 := by
      by_cases h : w.card = i.val
      · simp only [ite_eq_left h]
        change conj ((scale n i)⁻¹) * (scale n i)⁻¹ = (scale n i)⁻¹ * (scale n i)⁻¹
        rw [map_inv₀, scale_real]
      · simp [h]
    simp_rw [term]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, weight_card, ← scale_sq]
    simp only [ite_true]
    field_simp [scale_ne]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hi : w.card = i.val
    · have hj : w.card ≠ j.val := by
        intro hj
        exact h (Fin.ext (hi.symm.trans hj))
      simp only [ite_eq_left hi, ite_eq_right hj, mul_zero]
    · simp [hi]

/-- The repeated spinor lies exactly in the range of the Dicke embedding. -/
private theorem embedDicke_input (n : Nat) (z : ℂ) :
    (embedDicke n).mulVec (fun j => scale n j * z ^ j.val) = tensorSpinor n z := by
  funext w
  let index : Fin (n+1) := ⟨w.card, Nat.lt_succ_of_le (by simpa using w.card_le_univ)⟩
  change ∑ j : Fin (n+1), (if w.card=j.val then (scale n j)⁻¹ else 0) *
    (scale n j*z^j.val) = z^w.card
  rw [Finset.sum_eq_single index]
  · have equal : w.card = index.val := rfl
    rw [ite_eq_left equal]
    field_simp [scale_ne]
    rfl
  · intro j _ hne
    have different : w.card ≠ j.val := fun h => hne ((Fin.ext h).symm)
    rw [ite_eq_right different, zero_mul]
  · simp

private theorem energy_embedding (n : Nat) (v : Fin (n+1) → ℂ) :
    energy ((embedDicke n).mulVec v) = energy v := by
  apply Complex.ofReal_injective
  rw [← trace_pure, ← trace_pure, ← pure_kraus, Matrix.trace_mul_cycle,
    embedDicke_isometry, one_mul]

private theorem dicke_four (z : ℂ) : dickeDegree 4 z = dicke z := by
  funext i
  fin_cases i <;> norm_num [dickeDegree, dicke, Nat.choose, Real.sqrt_eq_iff_mul_self_eq]

private theorem embedDegree (n : Nat) (z : ℂ) :
    (embedDicke n).mulVec (dickeDegree n z) = tensorSpinor n z :=
  embedDicke_input n z

def fullAction {n : Nat}
    (Φ : CompletelyPositiveMap (CStarMatrix (BitWords n) (BitWords n) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ))
    (X : Matrix (BitWords n) (BitWords n) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix X))

private theorem compressKraus {n : Nat}
    (Φ : CompletelyPositiveMap (CStarMatrix (BitWords n) (BitWords n) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ)) :
    ∃ K : (Fin 2 × BitWords n) → Matrix (Fin 2) (Fin (n+1)) ℂ,
      ∀ v : Fin (n+1) → ℂ,
        fullAction Φ (spinorProjector ((embedDicke n).mulVec v)) = ∑ r, spinorProjector ((K r).mulVec v) := by
  obtain ⟨L,formula⟩ := krausRepresentation Φ
  refine ⟨fun r => L r * embedDicke n, fun v => ?_⟩
  rw [fullAction, formula]
  simp_rw [pure_kraus, Matrix.mulVec_mulVec]

/-- Trace-nonincreasing success on actual four-qubit tensor inputs is bounded
above by two thirds for both weights and all four azimuths. -/
theorem four_tensor_cp_upper
    (Φ : CompletelyPositiveMap (CStarMatrix (BitWords 4) (BitWords 4) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ))
    (traceNonincreasing : ∀ M : Matrix (BitWords 4) (BitWords 4) ℂ,
      M.PosSemidef → (fullAction Φ M).trace.re ≤ M.trace.re)
    (exactOutput : ∀ z u, CubePromise z u →
      (fullAction Φ (spinorProjector (tensorSpinor 4 z))).mulVec ![1,z] = 0)
    (z : ℂ) (u : ℝ) (h : CubePromise z u) :
    (fullAction Φ (spinorProjector (tensorSpinor 4 z))).trace.re / (1+u)^4 ≤ (2/3 : ℝ) := by
  obtain ⟨K, formula⟩ := compressKraus Φ
  have tr (v : Fin 5 → ℂ) :
      (fullAction Φ (spinorProjector ((embedDicke 4).mulVec v))).trace.re = ∑ r, energy ((K r).mulVec v) := by
    rw [formula, Matrix.trace_sum]
    simp only [trace_pure, Complex.re_sum, Complex.ofReal_re]
  have contractive (v : Fin 5 → ℂ) : (∑ r, energy ((K r).mulVec v)) ≤ energy v := by
    let w := (embedDicke 4).mulVec v
    have le := traceNonincreasing (spinorProjector w) (Matrix.posSemidef_vecMulVec_self_star w)
    simpa only [w, tr, trace_pure, Complex.ofReal_re, energy_embedding] using le
  have each (i) (z : ℂ) (u : ℝ) (h : CubePromise z u) :
      overlap z ((K i).mulVec (dicke z)) = 0 := by
    have eq := exactOutput z u h
    rw [← embedDegree, dicke_four, formula] at eq
    exact no_cancellation z (fun r => (K r).mulVec (dicke z)) eq i
  rw [← embedDegree, dicke_four, tr]
  exact four_copy_upper K contractive each z u h

/-- With at most three copies, every exact completely positive success branch
vanishes on all identical tensor-power inputs. -/
theorem at_most_three_tensor_zero (n : Nat) (hn : n ≤ 3)
    (Φ : CompletelyPositiveMap (CStarMatrix (BitWords n) (BitWords n) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ))
    (exactOutput : ∀ z u, CubePromise z u →
      (fullAction Φ (spinorProjector (tensorSpinor n z))).mulVec ![1,z] = 0)
    (z : ℂ) : fullAction Φ (spinorProjector (tensorSpinor n z)) = 0 := by
  obtain ⟨K, formula⟩ := compressKraus Φ
  have each (i) (z : ℂ) (u : ℝ) (h : CubePromise z u) :
      overlap z ((K i).mulVec (dickeDegree n z)) = 0 := by
    have eq := exactOutput z u h
    rw [← embedDegree, formula] at eq
    exact no_cancellation z (fun r => (K r).mulVec (dickeDegree n z)) eq i
  rw [← embedDegree, formula]
  simp_rw [fun r => vanishes_before_four n hn (K r) (each r) z]
  simp [spinorProjector]

private noncomputable def outsideDicke (n : Nat) : Matrix (BitWords n) (BitWords n) ℂ :=
  1 - embedDicke n * (embedDicke n).conjTranspose

private theorem outside_selfadj (n : Nat) : (outsideDicke n).conjTranspose = outsideDicke n := by
  simp [outsideDicke, Matrix.conjTranspose_mul]

private theorem outside_idempotent (n : Nat) : outsideDicke n * outsideDicke n = outsideDicke n := by
  let E := embedDicke n
  have e : (E * E.conjTranspose) * (E * E.conjTranspose) = E * E.conjTranspose := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc E, embedDicke_isometry, Matrix.mul_one]
  change (1-E*E.conjTranspose)*(1-E*E.conjTranspose) = 1-E*E.conjTranspose
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,e]
  abel

private theorem outside_on_input (n : Nat) (v : Fin (n+1) → ℂ) :
    (outsideDicke n).mulVec ((embedDicke n).mulVec v) = 0 := by
  rw [outsideDicke, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec v (embedDicke n * (embedDicke n).conjTranspose) (embedDicke n),
    Matrix.mul_assoc, embedDicke_isometry, Matrix.mul_one, sub_self]

private noncomputable def extendFamily {b κ : Type} (n : Nat)
    (K : κ → Matrix b (Fin (n+1)) ℂ) (r : κ) : Matrix b (BitWords n) ℂ :=
  K r * (embedDicke n).conjTranspose

private theorem extend_on_input {b κ : Type} (n : Nat) (K : κ → Matrix b (Fin (n+1)) ℂ)
    (i : κ) (v : Fin (n+1) → ℂ) :
    (extendFamily n K i).mulVec ((embedDicke n).mulVec v) = (K i).mulVec v := by
  rw [extendFamily, Matrix.mulVec_mulVec v _ (embedDicke n), Matrix.mul_assoc,
    embedDicke_isometry, Matrix.mul_one]

private theorem extend_effect {b κ : Type} [Fintype b] [Fintype κ] (n : Nat)
    (K : κ → Matrix b (Fin (n+1)) ℂ) :
    (∑ r, (extendFamily n K r).conjTranspose * extendFamily n K r) =
      embedDicke n * (∑ r, (K r).conjTranspose * K r) * (embedDicke n).conjTranspose := by
  conv_rhs => rw [Matrix.mul_assoc, Matrix.sum_mul, Matrix.mul_sum]
  simp only [extendFamily, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem trace_weight {a b κ : Type} [Fintype a] [Fintype b] [Fintype κ]
    (K : κ → Matrix b a ℂ) (M : Matrix a a ℂ) :
    Matrix.trace (∑ r, K r * M * (K r).conjTranspose) =
      Matrix.trace (M * ∑ r, (K r).conjTranspose * K r) := by
  simp only [Finset.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm ((K r).conjTranspose * K r)]

private noncomputable def outsideRows (n : Nat) (r : BitWords n) : Matrix (Fin 2) (BitWords n) ℂ :=
  fun i j => if i = 0 then outsideDicke n r j else 0

private theorem outsideRows_effect (n : Nat) :
    (∑ r, (outsideRows n r).conjTranspose * outsideRows n r) = outsideDicke n := by
  have e : (∑ r, (outsideRows n r).conjTranspose * outsideRows n r) =
        (outsideDicke n).conjTranspose * outsideDicke n := by
    ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      outsideRows]
  rw [e, outside_selfadj, outside_idempotent]

private theorem outsideRows_zero (n : Nat) (r : BitWords n) (v : Fin (n+1) → ℂ) :
    (outsideRows n r).mulVec ((embedDicke n).mulVec v) = 0 := by
  have h := congrFun (outside_on_input n v) r
  funext i
  fin_cases i
  · simpa [outsideRows, Matrix.mulVec, dotProduct] using h
  · simp [outsideRows, Matrix.mulVec, dotProduct]

open D5.S3.Quantum.Foundation.FiniteKrausChannel
open D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)

private noncomputable def extendedChannel {κ : Type} (n : Nat)
    (K : κ → Matrix (Fin 2) (Fin (n+1)) ℂ) (r : κ ⊕ BitWords n) :
    Matrix (Fin 2) (BitWords n) ℂ :=
  r.elim (extendFamily n K) (outsideRows n)

private theorem extendedChannel_effect {κ : Type} [Fintype κ] (n : Nat)
    (K : κ → Matrix (Fin 2) (Fin (n+1)) ℂ)
    (complete : (∑ r, (K r).conjTranspose * K r) = 1) :
    (∑ r, (extendedChannel n K r).conjTranspose * extendedChannel n K r) = 1 := by
  rw [Fintype.sum_sum_type]
  change (∑ r, (extendFamily n K r).conjTranspose * extendFamily n K r) +
    (∑ r, (outsideRows n r).conjTranspose * outsideRows n r) = 1
  rw [extend_effect, complete, Matrix.mul_one, outsideRows_effect, outsideDicke, add_sub_cancel]

private theorem extendedChannel_input {κ : Type} [Fintype κ] (n : Nat)
    (K : κ → Matrix (Fin 2) (Fin (n+1)) ℂ) (v : Fin (n+1) → ℂ) :
    (∑ r, (extendedChannel n K r) * spinorProjector ((embedDicke n).mulVec v) *
      (extendedChannel n K r).conjTranspose) = ∑ r, spinorProjector ((K r).mulVec v) := by
  rw [Fintype.sum_sum_type]
  simp only [extendedChannel, Sum.elim_inl, Sum.elim_inr, pure_kraus, extend_on_input,
    outsideRows_zero]
  simp [spinorProjector]

open private Five.complete from D5.S3.Quantum.PureState.CubeAntipodeInstruments

open CubeAntipodeInstruments.Five in
private theorem five_tensor_channel :
    ∃ C : QuantumChannel (BitWords 5) (Fin 2),
      ∀ z u, CubePromise z u →
        (fullAction C.toCompletelyPositiveMap (spinorProjector (tensorSpinor 5 z))).mulVec ![1,z] = 0 := by
  obtain ⟨C, standard, exact⟩ := five_copy_channel
  have complete : (∑ r, (kraus r).conjTranspose * kraus r) = 1 := by
    exact Five.complete
  obtain ⟨D, formula⟩ := finite_kraus_quantum_channel (extendedChannel 5 kraus)
    (extendedChannel_effect 5 kraus complete)
  refine ⟨D, fun z u h => ?_⟩
  have proof := exact z u h.1 h.2.1 h.2.2.1 h.2.2.2 1
  dsimp only at proof
  simp only [one_smul] at proof
  rw [standard] at proof
  rw [fullAction, formula, ← embedDegree, extendedChannel_input]
  change (∑ r, kraus r * spinorProjector (dickeDegree 5 z) * (kraus r).conjTranspose).mulVec ![1,z] = 0 at proof
  simp_rw [pure_kraus] at proof
  exact proof

open private canonicalCPOfPhyslib from D5.S3.Quantum.Foundation.FiniteKrausChannel

private theorem nonneg_kraus_trace {a b κ : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype κ] (K : κ → Matrix b a ℂ)
    (M : Matrix a a ℂ) (positive : M.PosSemidef) :
    0 ≤ (Matrix.trace (∑ r, K r * M * (K r).conjTranspose)).re := by
  rw [Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_nonneg
  intro r _
  have hk : (K r * M * (K r).conjTranspose).PosSemidef :=
    positive.mul_mul_conjTranspose_same (K r)
  exact (Complex.nonneg_iff.mp hk.trace_nonneg).1

open CubeAntipodeInstruments.Four (success failure input target four_copy_instrument)

private noncomputable def fullFourCP :
    CompletelyPositiveMap (CStarMatrix (BitWords 4) (BitWords 4) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  canonicalCPOfPhyslib (PhyslibLeaf.MatrixMap.of_kraus (extendFamily 4 success) (extendFamily 4 success))
    (PhyslibLeaf.MatrixMap.of_kraus_isCompletelyPositive (extendFamily 4 success))

private theorem fullFour_action (X : Matrix (BitWords 4) (BitWords 4) ℂ) :
    fullAction fullFourCP X = ∑ r, extendFamily 4 success r * X * (extendFamily 4 success r).conjTranspose := by
  change PhyslibLeaf.MatrixMap.of_kraus (extendFamily 4 success) (extendFamily 4 success) X = _
  simp only [PhyslibLeaf.MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk]

private theorem fullFour_nondecreasing_complement (M : Matrix (BitWords 4) (BitWords 4) ℂ)
    (positive : M.PosSemidef) : (fullAction fullFourCP M).trace.re ≤ M.trace.re := by
  let B := extendFamily 4 failure
  let C := outsideRows 4
  have all : (∑ r, (extendFamily 4 success r).conjTranspose * extendFamily 4 success r) +
      (∑ r, (B r).conjTranspose * B r) + (∑ r, (C r).conjTranspose * C r) = 1 := by
    simp only [B,C,extend_effect, outsideRows_effect]
    rw [← Matrix.add_mul, ← Matrix.mul_add, four_copy_instrument.1, Matrix.mul_one,
      outsideDicke, add_sub_cancel]
  have traces :
      (fullAction fullFourCP M).trace +
      (Matrix.trace (∑ r, B r * M * (B r).conjTranspose)) +
      (Matrix.trace (∑ r, C r * M * (C r).conjTranspose)) = M.trace := by
    rw [fullFour_action, trace_weight, trace_weight, trace_weight, ← Matrix.trace_add, ← Matrix.trace_add,
      ← mul_add, ← mul_add, all, Matrix.mul_one]
  have real := congrArg Complex.re traces
  simp only [Complex.add_re] at real
  linarith [nonneg_kraus_trace B M positive, nonneg_kraus_trace C M positive]

/-- A physical trace-nonincreasing four-copy branch attains two thirds of
the normalized antipodal state on every promised spinor. -/
theorem four_tensor_attains :
    ∃ Φ : CompletelyPositiveMap (CStarMatrix (BitWords 4) (BitWords 4) ℂ)
          (CStarMatrix (Fin 2) (Fin 2) ℂ),
      (∀ M : Matrix (BitWords 4) (BitWords 4) ℂ, M.PosSemidef →
        (fullAction Φ M).trace.re ≤ M.trace.re) ∧
      ∀ z u, CubePromise z u →
        fullAction Φ ((((1+(u:ℂ))^4)⁻¹ : ℂ) • spinorProjector (tensorSpinor 4 z)) = (2/3 : ℂ) • target z u := by
  refine ⟨fullFourCP, fullFour_nondecreasing_complement, ?_⟩
  intro z u h
  have original := four_copy_instrument.2 z u h.1 h.2.1 h.2.2.1 h.2.2.2
  rw [fullFour_action, ← embedDegree, dicke_four]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
    pure_kraus, extend_on_input]
  rw [← original]
  unfold input
  simp only [PhyslibLeaf.MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
  change (((1+(u:ℂ))^4)⁻¹ : ℂ) • (∑ r, spinorProjector ((success r).mulVec (dicke z))) =
    (((1+(u:ℂ))^4)⁻¹ : ℂ) • (∑ r, success r * spinorProjector (dicke z) * (success r).conjTranspose)
  simp_rw [pure_kraus]

private def wordSplit (k : Nat) : BitWords (5+k) ≃ BitWords 5 × BitWords k :=
  ((finSumFinEquiv : Fin 5 ⊕ Fin k ≃ Fin (5+k)).symm.finsetCongr).trans
    Finset.sumEquiv.toEquiv

private theorem word_split_card (k : Nat) (a : BitWords 5) (b : BitWords k) :
    ((wordSplit k).symm (a,b)).card = a.card+b.card := by
  change ((a.disjSum b).map (finSumFinEquiv : Fin 5 ⊕ Fin k ≃ Fin (5+k)).toEmbedding).card = _
  rw [Finset.card_map, Finset.card_disjSum]

private def discardRows (k : Nat) (r : BitWords k) : Matrix (BitWords 5) (BitWords (5+k)) ℂ :=
  fun i j => if wordSplit k j = (i,r) then 1 else 0

private theorem discardRows_effect (k : Nat) :
    (∑ r, (discardRows k r).conjTranspose * discardRows k r) = 1 := by
  ext a b
  classical
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, discardRows,
    apply_ite star, star_one, star_zero, ite_mul, zero_mul, one_mul,
    Matrix.one_apply]
  let f : BitWords 5 × BitWords k → ℂ := fun p =>
    if wordSplit k a = p then (if wordSplit k b = p then 1 else 0) else 0
  change (∑ r, ∑ i, f (i,r)) = _
  rw [Finset.sum_comm, ← Fintype.sum_prod_type f]
  simp [f, eq_comm (a := a) (b := b)]

private theorem discardRows_input (k : Nat) (r : BitWords k) (z : ℂ) :
    (discardRows k r).mulVec (tensorSpinor (5+k) z) = (z^r.card) • tensorSpinor 5 z := by
  funext i
  let picked := (wordSplit k).symm (i,r)
  have picked_eq : wordSplit k picked = (i,r) := Equiv.apply_symm_apply _ _
  change (∑ j, (if wordSplit k j = (i,r) then 1 else 0) * z^j.card) = z^r.card*z^i.card
  rw [Finset.sum_eq_single picked]
  · rw [ite_eq_left picked_eq, one_mul, word_split_card, pow_add, mul_comm]
  · intro j _ different
    rw [ite_eq_right (fun h => different ((wordSplit k).injective (h.trans picked_eq.symm))),
      zero_mul]
  · simp

private theorem pure_smul {ι : Type} (c : ℂ) (v : ι → ℂ) :
    spinorProjector (c • v) = (c * conj c) • spinorProjector v := by
  ext i j
  simp [spinorProjector, Matrix.smul_apply]
  ring

/-- Discarding any extra copies gives one trace-preserving exact antipodal channel
on the full promised tensor powers at every copy count at least five. -/
private theorem at_least_five_tensor_channel (n : Nat) (hn : 5 ≤ n) :
    ∃ C : QuantumChannel (BitWords n) (Fin 2),
      ∀ z u, CubePromise z u →
        (fullAction C.toCompletelyPositiveMap (spinorProjector (tensorSpinor n z))).mulVec ![1,z] = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨C, exact⟩ := five_tensor_channel
  obtain ⟨D, formula⟩ := finite_kraus_quantum_channel (discardRows k) (discardRows_effect k)
  refine ⟨C.comp D, fun z u h => ?_⟩
  let input := spinorProjector (tensorSpinor (5+k) z)
  let scale : ℂ := ∑ r : BitWords k, z^r.card*conj (z^r.card)
  have discard : CStarMatrix.ofMatrix.symm (D.toCompletelyPositiveMap (CStarMatrix.ofMatrix input)) =
      scale • spinorProjector (tensorSpinor 5 z) := by
    rw [formula]
    unfold input scale
    simp_rw [pure_kraus, discardRows_input, pure_smul, Finset.sum_smul]
  have raw := congrArg CStarMatrix.ofMatrix discard
  simp only [Equiv.apply_symm_apply] at raw
  change (CStarMatrix.ofMatrix.symm ((C.comp D).toCompletelyPositiveMap
    (CStarMatrix.ofMatrix input))).mulVec ![1,z] = 0
  rw [QuantumChannel.comp_apply, raw]
  change ((CStarMatrix.ofMatrixₗ (R := ℂ)).symm
    (C.toCompletelyPositiveMap (CStarMatrix.ofMatrixₗ (R := ℂ) (scale • spinorProjector (tensorSpinor 5 z))))).mulVec ![1,z] = 0
  rw [map_smul, map_smul, map_smul, Matrix.smul_mulVec]
  change scale • (fullAction C.toCompletelyPositiveMap (spinorProjector (tensorSpinor 5 z))).mulVec ![1,z] = 0
  rw [exact z u h, smul_zero]

/-- The trace of the repeated input projector is its exact norm factor. -/
theorem tensor_spinor_trace (n : Nat) (z : ℂ) (u : ℝ) (h : CubePromise z u) :
    (spinorProjector (tensorSpinor n z)).trace = (1 + (u : ℂ)) ^ n := by
  have hnorm : Complex.normSq z = u := Complex.ofReal_injective (by
    rw [Complex.normSq_eq_conj_mul_self, h.2.1])
  rw [trace_pure]
  unfold energy
  simp only [tensorSpinor, map_pow, hnorm]
  have energy_sum : (∑ w : BitWords n, u ^ w.card) = (1 + u) ^ n := by
    change (∑ w : Finset (Fin n), u ^ w.card) = _
    rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card, Finset.card_univ, Fintype.card_fin,
      add_comm (1 : ℝ), add_pow]
    simp [nsmul_eq_mul, mul_comm]
  rw [energy_sum]
  push_cast
  rfl

private theorem antipode_output (z : ℂ) (u : ℝ) (h : CubePromise z u) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hermitian : M.IsHermitian) (kernel : M.mulVec ![1, z] = 0) :
    M = ((1 + (u : ℂ))⁻¹ * M.trace) • spinorProjector ![-conj z, 1] := by
  have lower : M 1 0 = - (M 1 1 * z) := by
    have row := congrFun kernel 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, eq_neg_iff_add_eq_zero] using row
  have diagonal : conj (M 1 1) = M 1 1 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hermitian.eq 1) 1
  have upper : M 0 1 = -(M 1 1 * conj z) := by
    have symmetric : conj (M 1 0) = M 0 1 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hermitian.eq 0) 1
    rw [← symmetric, lower, map_neg, map_mul, diagonal]
  have top : M 0 0 = (u : ℂ) * M 1 1 := by
    have row := congrFun kernel 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, Pi.zero_apply] at row
    rw [upper] at row
    linear_combination row + M 1 1 * h.2.1
  have trace : M.trace = (1 + (u : ℂ)) * M 1 1 := by
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, top]
    ring
  have pos : (1 + (u : ℂ)) ≠ 0 := by
    exact_mod_cast (show (1 + u) ≠ 0 by linarith [h.1])
  rw [trace, ← mul_assoc, inv_mul_cancel₀ pos, one_mul]
  have twoIndices (i : Fin 2) : i = 0 ∨ i = 1 := by
    have hv : i.val = 0 ∨ i.val = 1 := by omega
    exact hv.imp (fun x => Fin.ext x) (fun x => Fin.ext x)
  ext i j
  rcases twoIndices i with rfl | rfl <;> rcases twoIndices j with rfl | rfl <;>
    simp only [spinorProjector, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, Complex.star_def,
      map_neg, Complex.conj_conj, map_one, mul_one, one_mul, neg_mul_neg, lower, upper, top] <;>
    try ring
  rw [mul_assoc, h.2.1, mul_comm]

/-- From five copies onwards a trace-preserving channel has the exact normalized
antipodal output on every promised input. -/
theorem at_least_five_exact (n : Nat) (hn : 5 ≤ n) :
    ∃ C : QuantumChannel (BitWords n) (Fin 2),
      ∀ z u, CubePromise z u → fullAction C.toCompletelyPositiveMap
        ((((1 + (u : ℂ)) ^ n)⁻¹ : ℂ) • spinorProjector (tensorSpinor n z)) = target z u := by
  obtain ⟨C, action⟩ := at_least_five_tensor_channel n hn
  refine ⟨C, fun z u h => ?_⟩
  let X := spinorProjector (tensorSpinor n z)
  let Φ := C.toCompletelyPositiveMap
  have hX : X.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have positive : (fullAction Φ X).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    exact map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm
      (map_nonneg Φ (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv hX.nonneg))
  have trace : (fullAction Φ X).trace = (1 + (u : ℂ)) ^ n := by
    change Matrix.trace (Φ (CStarMatrix.ofMatrix X)) = _
    rw [C.trace_preserving]
    exact tensor_spinor_trace n z u h
  have pos : (1 + (u : ℂ)) ^ n ≠ 0 := pow_ne_zero _ (by
    exact_mod_cast (show (1 + u) ≠ 0 by linarith [h.1]))
  change fullAction Φ (((1 + (u : ℂ)) ^ n)⁻¹ • X) = target z u
  unfold fullAction at *
  rw [show CStarMatrix.ofMatrix (((1 + (u : ℂ)) ^ n)⁻¹ • X) =
    ((1 + (u : ℂ)) ^ n)⁻¹ • CStarMatrix.ofMatrix X by rfl, map_smul,
    show CStarMatrix.ofMatrix.symm (((1 + (u : ℂ)) ^ n)⁻¹ • Φ (CStarMatrix.ofMatrix X)) =
    ((1 + (u : ℂ)) ^ n)⁻¹ • CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix X)) by rfl]
  rw [antipode_output z u h _ positive.isHermitian (action z u h), trace, smul_smul,
    mul_left_comm, inv_mul_cancel₀ pos, mul_one]
  rfl

end D5.S3.Quantum.PureState.CubeAntipodeOptimality
