/- GID: D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/LiteralSectorBellCap
   mirror-E: none(waiver:literal-spinor-sector-positivity-certificate)
   anchors: []
   utility: none
   digest: Actual normalized spinor complements obey the rotation-free rank-two Pauli spectral cap. -/

import Mathlib.Analysis.Complex.Order
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


namespace MUB.LiteralBlochComplement
open scoped BigOperators

abbrev Qubit := Fin 2 → ℂ
abbrev Pair := Fin 2 × Fin 2
local notation "𝒞" => starRingEnd ℂ

def spin (u : Qubit) : Qubit := ![-𝒞 (u 1), 𝒞 (u 0)]
def outer {A : Type*} (v : A → ℂ) (i j : A) : ℂ := v i * 𝒞 (v j)
def ident {A : Type*} [DecidableEq A] (i j : A) : ℂ := if i=j then 1 else 0
def pairQ (u v : Qubit) (i : Pair) := u i.1 * v i.2

def pauli (x y z : ℝ) : Fin 2 → Fin 2 → ℂ :=
  ![![z,(x:ℂ)-(y:ℂ)*Complex.I],![(x:ℂ)+(y:ℂ)*Complex.I,-(z:ℂ)]]

def blochX (u : Qubit) := 2*(𝒞 (u 0)*u 1).re
def blochY (u : Qubit) := 2*(𝒞 (u 0)*u 1).im
def blochZ (u : Qubit) := Complex.normSq (u 0)-Complex.normSq (u 1)
def bloch (u : Qubit) := pauli (blochX u) (blochY u) (blochZ u)

theorem flip_complement (u : Qubit)
    (h : Complex.normSq (u 0)+Complex.normSq (u 1)=1) (i j : Fin 2) :
    outer (spin u) i j = ident i j - outer u i j := by
  have hn (a : ℂ) : a * 𝒞 a = (Complex.normSq a : ℂ) := by
    exact Complex.mul_conj a
  fin_cases i <;> fin_cases j <;>
    simp [outer, spin, ident, hn, mul_comm] <;>
    apply Complex.ext <;> simp [h] <;> linarith

theorem bloch_2outer (u : Qubit)
    (h : Complex.normSq (u 0)+Complex.normSq (u 1)=1) (i j : Fin 2) :
    bloch u i j = 2*outer u i j-ident i j := by
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [bloch, pauli, blochX,blochY,blochZ,outer,ident,Complex.mul_re,Complex.mul_im,
      Complex.normSq_apply] <;>
    simp [Complex.normSq_apply] at h <;>
    nlinarith only [h]

theorem pair_outer (u v : Qubit) (i j : Pair) :
    outer (pairQ u v) i j = outer u i.1 j.1 * outer v i.2 j.2 := by
  simp only [outer,pairQ,map_mul]
  ring

/-- Actual two original charge-one spinors give a Pauli tensor with its exact Born scale. -/
theorem literal_pair (u v : Qubit)
    (hu : Complex.normSq (u 0)+Complex.normSq (u 1)=1)
    (hv : Complex.normSq (v 0)+Complex.normSq (v 1)=1) (i j : Pair) :
    2*(outer (pairQ u (spin v)) i j + outer (pairQ (spin u) v) i j) =
    ident i j - bloch u i.1 j.1 * bloch v i.2 j.2 := by
  have hid : ident i j = ident i.1 j.1 * ident i.2 j.2 := by
    rcases i with ⟨a,b⟩
    rcases j with ⟨c,d⟩
    by_cases h1 : a=c <;> by_cases h2 : b=d <;>
      simp [ident, Prod.mk.injEq,h1,h2]
  simp_rw [pair_outer,flip_complement u hu,flip_complement v hv,
    bloch_2outer u hu,bloch_2outer v hv,hid]
  ring

/-- Normalized physical complement in a literal four-dimensional charge-one block. -/
theorem literal_four_chart (u v : Fin 4 → Qubit)
    (hu : ∀ k, Complex.normSq (u k 0)+Complex.normSq (u k 1)=1)
    (hv : ∀ k, Complex.normSq (v k 0)+Complex.normSq (v k 1)=1) (i j : Pair) :
    6*(ident i j - (1/3:ℂ)*(∑ k, (outer (pairQ (u k) (spin (v k))) i j+
      outer (pairQ (spin (u k)) (v k)) i j))) =
    2*ident i j + ∑ k, bloch (u k) i.1 j.1 * bloch (v k) i.2 j.2 := by
  rw [mul_sub, ←mul_assoc]
  norm_num
  rw [Finset.mul_sum]
  simp_rw [literal_pair _ _ (hu _) (hv _),Finset.sum_sub_distrib]
  simp
  ring

#print axioms literal_pair
#print axioms literal_four_chart
end MUB.LiteralBlochComplement

namespace MUB.BellFrameCap

open Matrix
open scoped Kronecker ComplexOrder BigOperators

abbrev Q := Matrix (Fin 2) (Fin 2) ℂ
abbrev T := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def pauli (x y z : ℝ) : Q :=
  !![z,(x:ℂ)-(y:ℂ)*Complex.I;(x:ℂ)+(y:ℂ)*Complex.I,-(z:ℂ)]

theorem pauli_anticomm (x y z u v w : ℝ) :
    pauli x y z * pauli u v w + pauli u v w * pauli x y z =
    ((2*(x*u+y*v+z*w):ℝ):ℂ) • (1 : Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauli, Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,
      Complex.mul_re,Complex.mul_im] <;> ring

theorem pauli_square (x y z : ℝ) (h : x*x+y*y+z*z=1) :
    pauli x y z * pauli x y z=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauli, Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,
      Complex.mul_re,Complex.mul_im] <;>
    nlinarith only [h]

theorem pauli_trace (x y z : ℝ) : (pauli x y z).trace = 0 := by
  simp [Matrix.trace,pauli,Fin.sum_univ_two]

theorem pauli_trace_pair (x y z u v w : ℝ) :
    (pauli x y z * pauli u v w).trace = ((2*(x*u+y*v+z*w):ℝ):ℂ) := by
  apply Complex.ext <;> simp [Matrix.trace,pauli,Matrix.mul_apply,Fin.sum_univ_two,
    Complex.mul_re,Complex.mul_im] <;> ring

theorem bell_quad_frame_cap (P Q : T) (a b : ℝ)
    (hPP : P*P=1) (hQQ : Q*Q=1) (hcomm : P*Q=Q*P)
    (hP : P.trace=0) (hQ : Q.trace=0) (hPQ : (P*Q).trace=0)
    (hpos : (((2:ℂ) • (1:T))+(a:ℂ) • P+(b:ℂ) • Q).PosSemidef) :
    a+b≤2 := by
  let W : T := (1-P)*(1-Q)
  have hPW : P*W = -W := by
    dsimp [W]
    rw [←mul_assoc]
    have temp : P*(1-P)= -(1-P) := by rw [mul_sub,mul_one,hPP,neg_sub]
    rw [temp,neg_mul]
  have hQW : Q*W = -W := by
    dsimp [W]
    rw [←mul_assoc]
    have temp : Q*(1-P)=(1-P)*Q := by rw [mul_sub,sub_mul,mul_one,one_mul,hcomm]
    rw [temp,mul_assoc]
    have temp' : Q*(1-Q)= -(1-Q) := by rw [mul_sub,mul_one,hQQ,neg_sub]
    rw [temp',mul_neg]
  have ht : W.trace=4 := by
    dsimp [W]
    rw [sub_mul,one_mul,mul_sub,mul_one,Matrix.trace_sub,Matrix.trace_sub,
      Matrix.trace_sub,hP,hQ,hPQ,Matrix.trace_one]
    norm_num
  have hn : W ≠ 0 := by intro h; simp [h] at ht
  have he : (((2:ℂ) • (1:T))+(a:ℂ) • P+(b:ℂ) • Q)*W =
      (((2-a-b:ℝ):ℂ)) • W := by
    rw [add_mul,add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,smul_mul_assoc,hPW,hQW]
    ext i j
    simp [Matrix.smul_apply, Complex.ofReal_sub]
    ring
  obtain ⟨j,hj⟩ : ∃ j, (fun i => W i j) ≠ 0 := by
    by_contra! hc
    apply hn
    ext i j
    exact congrFun (hc j) i
  let v : Fin 2 × Fin 2 → ℂ := fun i=>W i j
  have hv : v ≠ 0 := hj
  let H : T := ((2:ℂ) • (1:T))+(a:ℂ) • P+(b:ℂ) • Q
  have hHv : H *ᵥ v = ((2-a-b:ℝ):ℂ) • v := by
    funext i
    exact congrFun (congrFun he i) j
  have hp := hpos.dotProduct_mulVec_nonneg v
  change 0 ≤ star v ⬝ᵥ (H *ᵥ v) at hp
  rw [hHv,dotProduct_smul] at hp
  have hp' : 0 ≤ (2-a-b)*(∑ i, Complex.normSq (v i)) := by
    change _ at hp
    have hpR := (Complex.le_def.mp hp).1
    simpa [dotProduct,Complex.mul_re,Complex.mul_conj, Complex.re_sum, Complex.normSq_apply, ← Finset.mul_sum,
      mul_comm, mul_left_comm, mul_assoc] using hpR
  have hV : 0 < ∑ i, Complex.normSq (v i) := by
    obtain ⟨i,hi⟩ : ∃ i,v i≠0 := by
      by_contra! h; exact hv (funext h)
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi)
      (Finset.single_le_sum (fun k _=>Complex.normSq_nonneg (v k)) (Finset.mem_univ i))
  nlinarith [nonneg_of_mul_nonneg_left hp' hV]

def PA (u : Fin 3 → ℝ) := pauli (u 0) (u 1) (u 2)
def DOT (u v : Fin 3 → ℝ) := u 0*v 0+u 1*v 1+u 2*v 2

theorem pauli_ortho (u v : Fin 3 → ℝ) (h : DOT u v=0) :
    PA u * PA v = -(PA v * PA u) := by
  have hh := pauli_anticomm (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
  dsimp [DOT] at h
  rw [h] at hh
  simp at hh
  exact eq_neg_of_add_eq_zero_left hh

/-- Rotation-free cap for any two physical orthonormal singular directions on each side. -/
theorem literal_two_mode_cap (u v p q : Fin 3 → ℝ) (a b : ℝ)
    (hu : DOT u u=1) (hv : DOT v v=1) (hp : DOT p p=1) (hq : DOT q q=1)
    (huv : DOT u v=0) (hpq : DOT p q=0)
    (hpos : ((2:ℂ) • (1:T) + (a:ℂ) • (PA u ⊗ₖ PA p) +
      (b:ℂ) • (PA v ⊗ₖ PA q)).PosSemidef) : a+b≤2 := by
  apply bell_quad_frame_cap (PA u ⊗ₖ PA p) (PA v ⊗ₖ PA q) a b _ _ _ _ _ _ hpos
  · rw [←Matrix.mul_kronecker_mul,
       show PA u * PA u=1 from pauli_square _ _ _ hu,
       show PA p * PA p=1 from pauli_square _ _ _ hp,
       Matrix.one_kronecker_one]
  · rw [←Matrix.mul_kronecker_mul,
       show PA v * PA v=1 from pauli_square _ _ _ hv,
       show PA q * PA q=1 from pauli_square _ _ _ hq,
       Matrix.one_kronecker_one]
  · rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,pauli_ortho u v huv,
      pauli_ortho p q hpq]
    ext i j
    simp [Matrix.kronecker_apply]
  · rw [Matrix.trace_kronecker,show (PA u).trace=0 from pauli_trace _ _ _,zero_mul]
  · rw [Matrix.trace_kronecker,show (PA v).trace=0 from pauli_trace _ _ _,zero_mul]
  · rw [←Matrix.mul_kronecker_mul,Matrix.trace_kronecker,
      show (PA u * PA v).trace=((2*DOT u v:ℝ):ℂ) from pauli_trace_pair _ _ _ _ _ _,
      huv]
    simp

#print axioms literal_two_mode_cap
#print axioms pauli_anticomm
#print axioms pauli_square
#print axioms bell_quad_frame_cap
end MUB.BellFrameCap

namespace MUB.LiteralSectorBellCap
open scoped Kronecker ComplexOrder BigOperators
open Matrix
open LiteralBlochComplement (Qubit Pair ident spin outer pairQ bloch)
open BellFrameCap (T PA DOT)

/-- The normalized complement of the four original charge-one pairs. -/
noncomputable def complement (u v : Fin 4 → Qubit) : T := fun i j =>
  ident i j - (1/3:ℂ)*(∑ k, (outer (pairQ (u k) (spin (v k))) i j +
    outer (pairQ (spin (u k)) (v k)) i j))

/-- The actual Pauli tensor values, constructed from the very same spinors. -/
def tensor (u v : Fin 4 → Qubit) : T := fun i j =>
  ∑ k, bloch (u k) i.1 j.1 * bloch (v k) i.2 j.2

theorem actual_complement_as_tensor (u v : Fin 4 → Qubit)
    (hu : ∀ k, Complex.normSq (u k 0)+Complex.normSq (u k 1)=1)
    (hv : ∀ k, Complex.normSq (v k 0)+Complex.normSq (v k 1)=1) :
    (6:ℂ) • complement u v = (2:ℂ) • (1:T) + tensor u v := by
  ext i j
  simpa [complement,tensor,ident,Matrix.one_apply, Matrix.smul_apply] using
    LiteralBlochComplement.literal_four_chart u v hu hv i j

/-- No hypothetical independent cap is needed after the physical rank-two
tensor has been expressed in two orthonormal pairs of singular directions. -/
theorem actual_complement_two_mode_cap (u v : Fin 4 → Qubit)
    (hu : ∀ k, Complex.normSq (u k 0)+Complex.normSq (u k 1)=1)
    (hv : ∀ k, Complex.normSq (v k 0)+Complex.normSq (v k 1)=1)
    (r s p q : Fin 3 → ℝ) (a b : ℝ)
    (hr : DOT r r=1) (hs : DOT s s=1) (hp : DOT p p=1) (hq : DOT q q=1)
    (hrs : DOT r s=0) (hpq : DOT p q=0)
    (hmode : tensor u v = (a:ℂ) • (PA r ⊗ₖ PA p) + (b:ℂ) • (PA s ⊗ₖ PA q))
    (hpos : (complement u v).PosSemidef) : a+b≤2 := by
  letI : AddLeftMono ℂ := ⟨by
    intro z x y hxy
    rw [Complex.le_def] at hxy ⊢
    exact ⟨by simp only [Complex.add_re]; linarith [hxy.1],
      by simp only [Complex.add_im, hxy.2]⟩⟩
  let Q := complement u v
  have hscale : (6:ℂ) • Q = ((Q+Q)+(Q+Q))+(Q+Q) := by
    ext i j
    simp [Matrix.smul_apply]
    ring
  have h₂ := hpos.add hpos
  have h₆ := (h₂.add h₂).add h₂
  change (((Q+Q)+(Q+Q))+(Q+Q)).PosSemidef at h₆
  rw [← hscale] at h₆
  change ((6:ℂ) • complement u v).PosSemidef at h₆
  rw [actual_complement_as_tensor u v hu hv, hmode, ← add_assoc] at h₆
  exact BellFrameCap.literal_two_mode_cap r s p q a b hr hs hp hq hrs hpq h₆

#print axioms actual_complement_as_tensor
#print axioms actual_complement_two_mode_cap
end MUB.LiteralSectorBellCap
