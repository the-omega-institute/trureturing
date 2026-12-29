/- GID: D5/S3/Quantum/FourierCircuit/VirtualOrbitTetraBargmann
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/VirtualOrbitTetraBargmann
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Basic.Complex.Basic, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.NormNum]
   utility: none
   digest: Matched tetrahedral qubit triangles contradict three simultaneous orbit cross-phase orthogonality equations. -/
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.VirtualOrbitTetraBargmann

-- Only local notation, not another frozen physical coordinate API.
-- These expressions are definitionally the two-component qubit overlaps,
-- masses and directed cyclic product of QubitPivot.
local notation "ip₂" => (fun (a b : ℂ × ℂ) => conj (Prod.fst a) * Prod.fst b + conj (Prod.snd a) * Prod.snd b)
local notation "mass₂" => (fun (a : ℂ × ℂ) => Complex.normSq (Prod.fst a) + Complex.normSq (Prod.snd a))
local notation "cycle₂" => (fun (a b c : ℂ × ℂ) => ip₂ a b * ip₂ b c * ip₂ c a)

private theorem self_ip (a : ℂ × ℂ) :
    ip₂ a a = (mass₂ a : ℂ) := by
  change conj a.1*a.1+conj a.2*a.2 = ((Complex.normSq a.1+Complex.normSq a.2 : ℝ):ℂ)
  rw [mul_comm (conj a.1) a.1, mul_comm (conj a.2) a.2,
    Complex.mul_conj, Complex.mul_conj, Complex.ofReal_add]

-- The literal 3x3 Gram determinant vanishes for three vectors in C^2.
-- Its expansion below avoids importing any matrix/spectral infrastructure.
private theorem gram_zero (a b c : ℂ × ℂ) :
    ip₂ a a * ip₂ b b * ip₂ c c -
    ip₂ a a * (ip₂ b c * conj (ip₂ b c)) -
    ip₂ b b * (ip₂ c a * conj (ip₂ c a)) -
    ip₂ c c * (ip₂ a b * conj (ip₂ a b)) +
    cycle₂ a b c + conj (cycle₂ a b c) = 0 := by
  simp only [map_mul,map_add,Complex.conj_conj]
  ring

/-- Actual normalized qubit spinors at tetrahedral pair overlap mass
one third have a nonzero purely imaginary cyclic overlap. -/
theorem tetra_cycle_pure_imaginary (u : Fin 3 → ℂ × ℂ)
    (hu : ∀ i, mass₂ (u i)=1)
    (he : ∀ i j, i≠j → Complex.normSq (ip₂ (u i) (u j))=1/3) :
    (cycle₂ (u 0) (u 1) (u 2)).re=0 ∧ cycle₂ (u 0) (u 1) (u 2)≠0 := by
  have h01 := he 0 1 (by decide)
  have h12 := he 1 2 (by decide)
  have h20 := he 2 0 (by decide)
  have hG := gram_zero (u 0) (u 1) (u 2)
  rw [self_ip (u 0),self_ip (u 1),self_ip (u 2),
    hu 0,hu 1,hu 2,
    Complex.mul_conj,Complex.mul_conj,Complex.mul_conj,h12,h20,h01] at hG
  have hn : Complex.normSq (cycle₂ (u 0) (u 1) (u 2))=1/27 := by
    change Complex.normSq (ip₂ (u 0) (u 1)*ip₂ (u 1) (u 2)*ip₂ (u 2) (u 0))=_
    rw [Complex.normSq_mul,Complex.normSq_mul,h01,h12,h20]
    norm_num
  constructor
  · have hc : ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) -
          ((1 : ℝ) : ℂ) * (((1 : ℝ)/3 : ℝ):ℂ) -
          ((1 : ℝ) : ℂ) * (((1 : ℝ)/3 : ℝ):ℂ) -
          ((1 : ℝ) : ℂ) * (((1 : ℝ)/3 : ℝ):ℂ) = 0 := by norm_num
    rw [hc,zero_add] at hG
    have hr := congrArg Complex.re hG
    simp only [Complex.add_re,Complex.conj_re,Complex.zero_re] at hr
    linarith only [hr]
  · intro h
    rw [h,Complex.normSq_zero] at hn
    norm_num at hn

private theorem imag_triple_real_zero (x y z : ℂ)
    (hx : x.re=0) (hy : y.re=0) (hz : z.re=0) :
    (x*y*z).re=0 := by
  simp [Complex.mul_re,Complex.mul_im,hx,hy,hz]

/-- Actual normalized plus/minus qubit tetrahedral triangles cannot
have all three cyclic relative edge products purely imaginary. -/
theorem matched_tetra_triangles_impossible (u v : Fin 3 → ℂ × ℂ)
    (hu : ∀ i, mass₂ (u i)=1) (hv : ∀ i, mass₂ (v i)=1)
    (ha : ∀ i j, i≠j → Complex.normSq (ip₂ (u i) (u j))=1/3)
    (hb : ∀ i j, i≠j → Complex.normSq (ip₂ (v i) (v j))=1/3)
    (hcross : ∀ i j, i≠j →
      (ip₂ (u i) (u j)*conj (ip₂ (v i) (v j))).re=0) : False := by
  obtain ⟨hur,hun⟩ := tetra_cycle_pure_imaginary u hu ha
  obtain ⟨hvr,hvn⟩ := tetra_cycle_pure_imaginary v hv hb
  let x := ip₂ (u 0) (u 1)*conj (ip₂ (v 0) (v 1))
  let y := ip₂ (u 1) (u 2)*conj (ip₂ (v 1) (v 2))
  let z := ip₂ (u 2) (u 0)*conj (ip₂ (v 2) (v 0))
  have hx : x.re=0 := hcross 0 1 (by decide)
  have hy : y.re=0 := hcross 1 2 (by decide)
  have hz : z.re=0 := hcross 2 0 (by decide)
  have hprod : x*y*z=cycle₂ (u 0) (u 1) (u 2)*conj (cycle₂ (v 0) (v 1) (v 2)) := by
    dsimp [x,y,z]
    simp only [map_mul]
    ring
  have hr : (x*y*z).re=0 := imag_triple_real_zero x y z hx hy hz
  have hi : (x*y*z).im=0 := by
    rw [hprod]
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,hur,hvr,zero_mul,mul_zero,add_zero]
  have hzero : x*y*z=0 := by
    apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im]
    · exact hr
    · exact hi
  rw [hprod] at hzero
  rcases mul_eq_zero.mp hzero with h | h
  · exact hun h
  · apply hvn
    simpa using congrArg (fun w : ℂ => conj w) h

#print axioms tetra_cycle_pure_imaginary
#print axioms matched_tetra_triangles_impossible
end D5.S3.Quantum.FourierCircuit.VirtualOrbitTetraBargmann
