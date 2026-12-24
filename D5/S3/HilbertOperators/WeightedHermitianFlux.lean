/- GID: D5/S3/HilbertOperators/WeightedHermitianFlux
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/WeightedHermitianFlux
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A Hermitian Schrödinger system has an exact weighted probability derivative controlled by the local weighted row sums. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.HilbertOperators.WeightedHermitianFlux

open scoped BigOperators ComplexConjugate

universe u

/-- A finite Hermitian Schrödinger problem with a real weight on each coordinate. -/
public structure Problem where
  I : Type u
  [finite : Fintype I]
  [decEq : DecidableEq I]
  A : Matrix I I ℂ
  w : I → ℝ
  state : ℝ → I → ℂ

/-- The antisymmetrized edge current at the selected time. -/
@[expose] public def readout (p : Problem.{u}) (t : ℝ) : ℝ :=
  letI := p.finite
  ∑ i, ∑ j, (p.w i - p.w j) *
    (conj (p.state t i) * p.A i j * p.state t j).im


private theorem current_swap {ι : Type*} (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (v : ι → ℂ) (i j : ι) :
    (conj (v j) * A j i * v i).im = -(conj (v i) * A i j * v j).im := by
  have h : A j i = conj (A i j) := by
    exact (hA.apply j i).symm
  rw [h]
  have he : conj (conj (v i) * A i j * v j) =
      conj (v j) * conj (A i j) * v i := by
    simp only [map_mul, starRingEnd_self_apply]
    ring
  rw [← he, Complex.conj_im]

/-- The shell-local weighted probability derivative for a Hermitian matrix.
The row envelope uses only the matrix edges across which the weights change. -/
public theorem weighted_probability_derivative :
    let observe : Problem.{u} → ℝ → ℝ := readout
    ∀ (p : Problem.{u}) (t : ℝ),
      letI := p.finite
      letI := p.decEq
      p.A.IsHermitian →
      (∀ i, HasDerivAt (fun r => p.state r i)
        (-Complex.I * ∑ j, p.A i j * p.state t j) t) →
      ∀ (s : Finset p.I) (C : ℝ),
        (∀ i, ∑ j, |p.w i - p.w j| * ‖p.A i j‖ ≤
          if i ∈ s then C else 0) →
        HasDerivAt (fun r => ∑ i, p.w i * ‖p.state r i‖ ^ 2) (observe p t) t ∧
          |observe p t| ≤ C * ∑ i ∈ s, ‖p.state t i‖ ^ 2 := by
  intro observe p t
  let _ := p.finite
  let _ := p.decEq
  intro hA hu s C hrow
  let A := p.A
  let w := p.w
  let u := p.state
  change HasDerivAt (fun r => ∑ i, w i * ‖u r i‖ ^ 2)
      (∑ i, ∑ j, (w i - w j) * (conj (u t i) * A i j * u t j).im) t ∧
    |∑ i, ∑ j, (w i - w j) * (conj (u t i) * A i j * u t j).im| ≤
      C * ∑ i ∈ s, ‖u t i‖ ^ 2
  let v := u t
  let g (i j : p.I) := (conj (v i) * A i j * v j).im
  let c (i j : p.I) := |w i - w j| * ‖A i j‖
  have hg : ∀ i j, g j i = -g i j := current_swap A hA v
  have hc : ∀ i j, c j i = c i j := by
    intro i j
    have h : A j i = conj (A i j) := (hA.apply j i).symm
    simp only [c, h, Complex.norm_conj, abs_sub_comm (w j) (w i)]
  have hsum : (∑ i, ∑ j, w j * g i j) = -(∑ i, ∑ j, w i * g i j) := by
    rw [Finset.sum_comm]
    calc
      (∑ i, ∑ j, w i * g j i) = ∑ i, ∑ j, -(w i * g i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hg i j, mul_neg]
      _ = -(∑ i, ∑ j, w i * g i j) := by
        simp_rw [Finset.sum_neg_distrib]
  have hflux : (∑ i, ∑ j, (w i - w j) * g i j) =
      2 * (∑ i, ∑ j, w i * g i j) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hsum]
    ring
  have hcoord (i : p.I) : HasDerivAt (fun r => ‖u r i‖ ^ 2)
      (2 * ∑ j, g i j) t := by
    have h := (hu i).norm_sq
    convert h using 1
    change 2 * ∑ j, g i j =
      2 * ((-Complex.I * ∑ j, A i j * u t j) * conj (u t i)).re
    have he : (-Complex.I * ∑ j, A i j * u t j) * conj (u t i) =
        -Complex.I * (∑ j, conj (u t i) * A i j * u t j) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    simp [g, v, Complex.mul_re, Complex.im_sum]
  have hderiv : HasDerivAt (fun r => ∑ i, w i * ‖u r i‖ ^ 2)
      (∑ i, w i * (2 * ∑ j, g i j)) t := by
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => HasDerivAt.const_mul (w i) (hcoord i))
  have hderiv' : HasDerivAt (fun r => ∑ i, w i * ‖u r i‖ ^ 2)
      (∑ i, ∑ j, (w i - w j) * g i j) t := by
    rw [hflux]
    convert hderiv using 1
    simp_rw [← mul_assoc, mul_comm (w _) 2, mul_assoc, ← Finset.mul_sum]
  have hc_nonneg (i j : p.I) : 0 ≤ c i j := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hterm (i j : p.I) :
      |(w i - w j) * g i j| ≤ c i j * (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2 := by
    have him : |g i j| ≤ ‖v i‖ * ‖A i j‖ * ‖v j‖ := by
      simpa only [g, Complex.norm_mul, Complex.norm_conj] using
        Complex.abs_im_le_norm (conj (v i) * A i j * v j)
    rw [abs_mul]
    calc
      |w i - w j| * |g i j| ≤
          |w i - w j| * (‖v i‖ * ‖A i j‖ * ‖v j‖) :=
        mul_le_mul_of_nonneg_left him (abs_nonneg _)
      _ = c i j * (‖v i‖ * ‖v j‖) := by unfold c; ring
      _ ≤ c i j * (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2 := by
        have hab : ‖v i‖ * ‖v j‖ ≤ (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
        have hh := mul_le_mul_of_nonneg_left hab (hc_nonneg i j)
        linarith
  have hsym : (∑ i, ∑ j, c i j * ‖v j‖ ^ 2) =
      ∑ i, ∑ j, c i j * ‖v i‖ ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hc i j]
  have hbound : |∑ i, ∑ j, (w i - w j) * g i j| ≤
      C * ∑ i ∈ s, ‖v i‖ ^ 2 := by
    calc
      |∑ i, ∑ j, (w i - w j) * g i j| ≤
          ∑ i, ∑ j, |(w i - w j) * g i j| := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        exact Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, c i j * (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
      _ = ∑ i, (∑ j, c i j) * ‖v i‖ ^ 2 := by
        simp_rw [mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div,
          hsym, ← Finset.sum_mul]
        ring
      _ ≤ ∑ i, (if i ∈ s then C else 0) * ‖v i‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _))
      _ = C * ∑ i ∈ s, ‖v i‖ ^ 2 := by
        simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
        simp [Finset.mul_sum]
  exact ⟨hderiv', hbound⟩

end D5.S3.HilbertOperators.WeightedHermitianFlux
