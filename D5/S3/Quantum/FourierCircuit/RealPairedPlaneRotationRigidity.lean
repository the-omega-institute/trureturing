/- GID: D5/S3/Quantum/FourierCircuit/RealPairedPlaneRotationRigidity
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/RealPairedPlaneRotationRigidity
   mirror-E: none(waiver:exact-mean-zero-plane-matrix-reduction)
   anchors: []
   utility: none
   digest: Flat rank-one compressions force a common oriented quarter turn across three sectors. -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section
open Matrix
open scoped Matrix BigOperators
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.FourierCircuit.RealPairedPlaneRotationRigidity

private abbrev M := Matrix (Fin 2) (Fin 2) ℝ

-- Columns (r,-r,0) and (t,t,-2t) are an orthonormal basis of
-- the actual mean-zero plane when r^2=1/2 and t^2=1/6.
private def planeFrame (r t : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![r,t;-r,t;0,-2*t]

private def compress (r t : ℝ) (d : Fin 3 → ℝ) : M :=
  (planeFrame r t)ᵀ * Matrix.diagonal d * planeFrame r t

private def energy (C : M) : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, C i j ^ 2

private def J : M := !![0,-1;1,0]

private theorem compression_formula (r t : ℝ) (d : Fin 3 → ℝ) :
    compress r t d =
      !![r^2*(d 0+d 1),r*t*(d 0-d 1);
        r*t*(d 0-d 1),t^2*(d 0+d 1+4*d 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [compress,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three] <;>
    norm_num [planeFrame,Matrix.diagonal_apply] <;> ring

private theorem compression_det (r t : ℝ) (d : Fin 3 → ℝ)
    (hr : r^2=1/2) (ht : t^2=1/6) :
    (compress r t d).det=(d 0*d 1+d 0*d 2+d 1*d 2)/3 := by
  calc
    _ = 4*(r^2*t^2)*(d 0*d 1+d 0*d 2+d 1*d 2) := by
      rw [compression_formula,Matrix.det_fin_two]
      norm_num <;> ring
    _ = _ := by rw [hr,ht]; ring

private theorem compression_energy (r t : ℝ) (d : Fin 3 → ℝ)
    (hr : r^2=1/2) (ht : t^2=1/6) :
    energy (compress r t d) =
      (∑ s : Fin 3,d s^2)/3+(∑ s : Fin 3,d s)^2/9 := by
  calc
    _ = (r^2)^2*(d 0+d 1)^2+2*(r^2*t^2)*(d 0-d 1)^2+
        (t^2)^2*(d 0+d 1+4*d 2)^2 := by
      rw [compression_formula]
      norm_num [energy,Fin.sum_univ_two] <;> ring
    _ = _ := by rw [hr,ht]; norm_num [Fin.sum_univ_three] <;> ring

-- Actual determinant and Frobenius condition, not standalone bounds:
-- rank-one compressed overlaps of squared entry sum 2/3 fix the
-- squared sum of their three diagonal transport coordinates.
private theorem compression_mass (r t : ℝ) (d : Fin 3 → ℝ)
    (hr : r^2=1/2) (ht : t^2=1/6)
    (hd : (compress r t d).det=0) (he : energy (compress r t d)=2/3) :
    (∑ s : Fin 3,d s)^2=3/2 := by
  have hp := compression_det r t d hr ht
  rw [hd] at hp
  have hs : (∑ s : Fin 3,d s)^2=∑ s : Fin 3,d s^2 := by
    norm_num [Fin.sum_univ_three]
    nlinarith [hp]
  have h := compression_energy r t d hr ht
  rw [he,← hs] at h
  linarith

private theorem orthogonal_rows (O : M) (hO : O*Oᵀ=1) :
    O 0 0 ^ 2+O 0 1 ^ 2=1 ∧
    O 0 0*O 1 0+O 0 1*O 1 1=0 := by
  have h0 := congrArg (fun A : M => A 0 0) hO
  have h1 := congrArg (fun A : M => A 0 1) hO
  simp [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,Matrix.one_apply] at h0 h1
  constructor
  · simpa [pow_two] using h0
  · exact h1

private theorem orthogonal_det_square (O : M) (hO : O*Oᵀ=1) : O.det^2=1 := by
  have h := congrArg Matrix.det hO
  simpa [Matrix.det_mul,Matrix.det_transpose,pow_two] using h

private theorem second_row (O : M) (hO : O*Oᵀ=1) :
    O 1 0= -O.det*O 0 1 ∧ O 1 1=O.det*O 0 0 := by
  obtain ⟨hn,ho⟩ := orthogonal_rows O hO
  rw [Matrix.det_fin_two]
  constructor
  · linear_combination -O 1 0*hn+O 0 0*ho
  · linear_combination -O 1 1*hn+O 0 1*ho

private theorem sign_of_square (x : ℝ) (h : x^2=1) : x=1 ∨ x= -1 := by
  have h' : (x-1)*(x+1)=0 := by nlinarith
  rcases mul_eq_zero.mp h' with h'|h'
  · left; linarith
  · right; linarith

private theorem singleton_sign (δ : Fin 3 → ℝ) (hs : ∀ i, δ i=1 ∨ δ i= -1)
    (hn : ¬∀ i j, δ i=δ j) : ∃ i, ∀ j, j≠i → δ j= -δ i := by
  have flip (i j : Fin 3) (h : δ i≠δ j) : δ i= -δ j := by
    rcases hs i with hi|hi <;> rcases hs j with hj|hj <;> simp_all
  by_cases h01 : δ 0=δ 1
  · have h02 : δ 0≠δ 2 := by
      intro h02
      apply hn
      intro i j
      fin_cases i <;> fin_cases j <;> simp [← h01,← h02]
    refine ⟨2,?_⟩
    intro j hj
    fin_cases j
    · exact flip 0 2 h02
    · exact h01.symm.trans (flip 0 2 h02)
    · exact (hj rfl).elim
  · by_cases h02 : δ 0=δ 2
    · refine ⟨1,?_⟩
      intro j hj
      fin_cases j
      · exact flip 0 1 h01
      · exact (hj rfl).elim
      · exact h02.symm.trans (flip 0 1 h01)
    · refine ⟨0,?_⟩
      intro j hj
      fin_cases j
      · exact (hj rfl).elim
      · exact flip 1 0 (Ne.symm h01)
      · exact flip 2 0 (Ne.symm h02)

private theorem singleton_vanish (a δ : Fin 3 → ℝ) (i : Fin 3)
    (hδ : ∀ j, j≠i → δ j= -δ i) (hi : δ i^2=1)
    (ha : (∑ s : Fin 3,a s)^2=3/2)
    (hb : (∑ s : Fin 3,δ s*a s)^2=3/2) (hcap : a i^2≤1) : a i=0 := by
  have hform : (∑ s : Fin 3,δ s*a s)=
      δ i*(2*a i-(∑ s : Fin 3,a s)) := by
    fin_cases i
    · have h1 : δ 1= -δ 0 := hδ 1 (by decide)
      have h2 : δ 2= -δ 0 := hδ 2 (by decide)
      norm_num [Fin.sum_univ_three,h1,h2] <;> ring
    · have h0 : δ 0= -δ 1 := hδ 0 (by decide)
      have h2 : δ 2= -δ 1 := hδ 2 (by decide)
      norm_num [Fin.sum_univ_three,h0,h2] <;> ring
    · have h0 : δ 0= -δ 2 := hδ 0 (by decide)
      have h1 : δ 1= -δ 2 := hδ 1 (by decide)
      norm_num [Fin.sum_univ_three,h0,h1] <;> ring
  rw [hform,mul_pow,hi,one_mul] at hb
  have hz : a i*(a i-(∑ s : Fin 3,a s))=0 := by nlinarith [ha,hb]
  rcases mul_eq_zero.mp hz with h|h
  · exact h
  · have heq := sub_eq_zero.mp h
    rw [heq] at hcap
    linarith

private theorem quarter_turn_formula (O : M) : O*J*Oᵀ=O.det • J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,
      Matrix.smul_apply,smul_eq_mul] <;>
    norm_num [J,Matrix.det_fin_two] <;> ring

/-- Three real two-plane orthogonal transfers, each of whose four coefficient
sequences has rank-one mean-zero-plane compression of Frobenius square 2/3,
carry a single common oriented quarter-turn. The explicit plane columns
are normalized by r²=1/2 and t²=1/6. This is the actual sector rotation
compatibility used in the all-paired plus three mixed-basis exclusion. -/
theorem common_plane_quarter_turn (O : Fin 3 → M) (r t : ℝ)
    (hr : r^2=1/2) (ht : t^2=1/6)
    (hO : ∀ s, O s*(O s)ᵀ=1)
    (hd : ∀ i j,
      let W : Matrix (Fin 3) (Fin 2) ℝ := !![r,t;-r,t;0,-2*t]
      (Wᵀ * Matrix.diagonal (fun s => O s i j) * W).det=0)
    (he : ∀ i j,
      let W : Matrix (Fin 3) (Fin 2) ℝ := !![r,t;-r,t;0,-2*t]
      let C := Wᵀ * Matrix.diagonal (fun s => O s i j) * W
      (∑ k : Fin 2, ∑ l : Fin 2, C k l ^ 2)=2/3) :
    ∃ ε : ℝ, ε^2=1 ∧ ∀ s,
      O s * (!![0,-1;1,0] : M) * (O s)ᵀ=ε • (!![0,-1;1,0] : M) := by
  change (∀ i j, (compress r t (fun s => O s i j)).det=0) at hd
  change (∀ i j, energy (compress r t (fun s => O s i j))=2/3) at he
  let a : Fin 3 → ℝ := fun s => O s 0 0
  let b : Fin 3 → ℝ := fun s => O s 0 1
  let δ : Fin 3 → ℝ := fun s => (O s).det
  have hs (s : Fin 3) : δ s^2=1 := orthogonal_det_square _ (hO s)
  have hrow (s : Fin 3) : a s^2+b s^2=1 := (orthogonal_rows _ (hO s)).1
  have hmass (i j : Fin 2) : (∑ s : Fin 3,O s i j)^2=3/2 :=
    compression_mass r t _ hr ht (hd i j) (he i j)
  have hsecond_a (s : Fin 3) : O s 1 1=δ s*a s := (second_row _ (hO s)).2
  have hsecond_b (s : Fin 3) : O s 1 0= -δ s*b s := (second_row _ (hO s)).1
  have ha : (∑ s : Fin 3,a s)^2=3/2 := hmass 0 0
  have hb : (∑ s : Fin 3,b s)^2=3/2 := hmass 0 1
  have hδa : (∑ s : Fin 3,δ s*a s)^2=3/2 := by
    have h := hmass 1 1
    simp_rw [hsecond_a] at h
    exact h
  have hδb : (∑ s : Fin 3,δ s*b s)^2=3/2 := by
    have h := hmass 1 0
    simp_rw [hsecond_b,neg_mul,Finset.sum_neg_distrib,neg_sq] at h
    exact h
  have hsign : ∀ s, δ s=1 ∨ δ s= -1 := fun s => sign_of_square _ (hs s)
  have hconst : ∀ s t, δ s=δ t := by
    by_contra hbad
    obtain ⟨i,hi⟩ := singleton_sign δ hsign hbad
    have ha0 : a i=0 := singleton_vanish a δ i hi (hs i) ha hδa
      (by nlinarith [hrow i,sq_nonneg (b i)])
    have hb0 : b i=0 := singleton_vanish b δ i hi (hs i) hb hδb
      (by nlinarith [hrow i,sq_nonneg (a i)])
    have h := hrow i
    rw [ha0,hb0] at h
    norm_num at h
  refine ⟨δ 0,hs 0,?_⟩
  intro s
  change O s*J*(O s)ᵀ=δ 0 • J
  rw [quarter_turn_formula]
  change δ s • J=δ 0 • J
  rw [hconst s 0]

#print axioms common_plane_quarter_turn
end D5.S3.Quantum.FourierCircuit.RealPairedPlaneRotationRigidity
