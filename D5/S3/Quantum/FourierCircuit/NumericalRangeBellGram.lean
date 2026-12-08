/- GID: D5/S3/Quantum/FourierCircuit/NumericalRangeBellGram
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/NumericalRangeBellGram
   mirror-E: none(waiver:exact-signed-planar-bell-gram)
   anchors: []
   utility: none
   digest: Literal planar signed singular axes and square-root-free paired Bell Gram cap. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation

open Complex
open scoped ComplexConjugate

namespace D5.S3.Quantum.FourierCircuit.NumericalRangeBellGram

/-- Choose a unit phase even when the amplitude is zero. -/
theorem unit_phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ z = u * (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · subst z
    refine ⟨1, ?_, ?_⟩
    · exact Complex.norm_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
    · rw [Complex.norm_map_zero']; simp
  have hn : ‖z‖ ≠ 0 := Complex.norm_eq_zero_iff.not.mpr hz
  have hc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  refine ⟨z / (‖z‖ : ℂ), ?_, (div_mul_cancel₀ z hc).symm⟩
  rw [Complex.norm_div, Complex.norm_of_nonneg (Complex.norm_nonneg _), div_self hn]

private theorem unit_mul_conj (u : ℂ) (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  norm_num

private theorem unit_square_root (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ l : ℂ, ‖l‖ = 1 ∧ l^2 = z := by
  by_cases he : z = -1
  · exact ⟨I, by simp, by rw [he, Complex.I_sq]⟩
  have hn : 1+z ≠ 0 := by intro h; apply he; linear_combination h
  obtain ⟨l, hl, hs⟩ := unit_phase (1+z)
  refine ⟨l, hl, ?_⟩
  have key : (1+z)^2 = z * (‖1+z‖ : ℂ)^2 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_add, map_one]
    linear_combination -(1+z) * unit_mul_conj z hz
  nth_rw 1 [hs] at key
  rw [mul_pow] at key
  have hh : (‖1+z‖ : ℂ)^2 ≠ 0 := by
    apply pow_ne_zero
    have hh' : ‖1+z‖ ≠ 0 := Complex.norm_eq_zero_iff.not.mpr hn
    exact_mod_cast hh'
  exact mul_right_cancel₀ hh key

/-- Any real planar linear map, expressed through its unique holomorphic and
antiholomorphic coefficients, has an orientation-preserving signed SVD. -/
theorem signed_diagonal (A B : ℂ) :
    ∃ l r : ℂ, ‖l‖ = 1 ∧ ‖r‖ = 1 ∧
      ∀ z : ℂ,
        l * (A * (r*z) + B * conj (r*z)) =
          (‖A‖ : ℂ)*z + (‖B‖ : ℂ)*conj z := by
  obtain ⟨u, hu, hA⟩ := unit_phase A
  obtain ⟨v, hv, hB⟩ := unit_phase B
  obtain ⟨l, hln, hl⟩ := unit_square_root (conj (u*v))
    (by simp [Complex.norm_conj,Complex.norm_mul,hu,hv])
  let r := conj (l*u)
  refine ⟨l, r, hln, ?_, ?_⟩
  · simp [r, Complex.norm_conj, Complex.norm_mul, hln, hu]
  have h1 : l*u*r = 1 := unit_mul_conj (l*u) (by simp [Complex.norm_mul,hln,hu])
  have h2 : l*v*conj r = 1 := by
    have hcr : conj r = l*u := by simp [r]
    rw [hcr]
    calc
      l*v*(l*u) = (u*v)*l^2 := by ring
      _ = 1 := by rw [hl]; exact unit_mul_conj (u*v) (by simp [Complex.norm_mul,hu,hv])
  intro z
  nth_rw 1 [hA]
  nth_rw 1 [hB]
  rw [map_mul]
  calc
    _ = (l*u*r)*(‖A‖ : ℂ)*z + (l*v*conj r)*(‖B‖ : ℂ)*conj z := by ring
    _ = _ := by rw [h1, h2, one_mul, one_mul]

/-- Signed singular values on the real and imaginary axes, including all
zero/rank-one/degenerate cases, with no common-frame requirement. -/
theorem signed_axes (A B : ℂ) :
    ∃ l r : ℂ, ‖l‖ = 1 ∧ ‖r‖ = 1 ∧
      ∀ x y : ℝ,
        l * (A * (r*((x : ℂ) + (y : ℂ)*I)) + B * conj (r*((x : ℂ) + (y : ℂ)*I))) =
          (((‖A‖+‖B‖)*x : ℝ) : ℂ) + (((‖A‖-‖B‖)*y : ℝ) : ℂ)*I := by
  obtain ⟨l,r,hl,hr,h⟩ := signed_diagonal A B
  refine ⟨l,r,hl,hr,fun x y => ?_⟩
  rw [h]
  push_cast
  simp
  ring


end D5.S3.Quantum.FourierCircuit.NumericalRangeBellGram

namespace D5.S3.Quantum.FourierCircuit.NumericalRangeBellGram

/-- The complex-linear and conjugate-linear coordinates of a literal real block. -/
noncomputable def conformal (a b c d : ℝ) : ℂ := ⟨(a+d)/2,(c-b)/2⟩
noncomputable def anticonformal (a b c d : ℝ) : ℂ := ⟨(a-d)/2,(c+b)/2⟩

theorem literal_block (a b c d x y : ℝ) :
    conformal a b c d * ⟨x,y⟩ + anticonformal a b c d * conj (⟨x,y⟩ : ℂ) =
      (⟨a*x+b*y,c*x+d*y⟩ : ℂ) := by
  apply Complex.ext <;>
    simp only [conformal, anticonformal, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

/-- Eliminating both SO(2) axes, the exact two-mode Bell norm cap is a pair
of quadratic inequalities in the actual real coefficients. -/
theorem bell_cap_iff_two_disks (a b c d : ℝ) :
    let u := ‖conformal a b c d‖
    let v := ‖anticonformal a b c d‖
    (u+v)+|u-v| ≤ 2 ↔
      (a+d)^2+(c-b)^2 ≤ 4 ∧ (a-d)^2+(c+b)^2 ≤ 4 := by
  dsimp
  let u := ‖conformal a b c d‖
  let v := ‖anticonformal a b c d‖
  change (u+v)+|u-v| ≤ 2 ↔ _
  have hu : 0 ≤ u := Complex.norm_nonneg _
  have hv : 0 ≤ v := Complex.norm_nonneg _
  have hu2 : 4*u^2 = (a+d)^2+(c-b)^2 := by
    dsimp [u]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [conformal]
    ring
  have hv2 : 4*v^2 = (a-d)^2+(c+b)^2 := by
    dsimp [v]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [anticonformal]
    ring
  rw [← hu2, ← hv2]
  rcases le_total u v with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor
    · intro hh
      have hv1 : v ≤ 1 := by linarith
      have hu1 := h.trans hv1
      exact ⟨by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1)], by nlinarith [mul_nonneg hv (sub_nonneg.mpr hv1)]⟩
    · rintro ⟨_, hh⟩
      have hv1 : v ≤ 1 := by nlinarith
      linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor
    · intro hh
      have hu1 : u ≤ 1 := by linarith
      have hv1 := h.trans hu1
      exact ⟨by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1)], by nlinarith [mul_nonneg hv (sub_nonneg.mpr hv1)]⟩
    · rintro ⟨hh, _⟩
      have hu1 : u ≤ 1 := by nlinarith
      linarith

theorem two_disks_iff_gram_bound (a b c d : ℝ) :
    ((a+d)^2+(c-b)^2 ≤ 4 ∧ (a-d)^2+(c+b)^2 ≤ 4) ↔
       a^2+b^2+c^2+d^2 + 2*|a*d-b*c| ≤ 4 := by
  by_cases h : 0 ≤ a*d-b*c
  · rw [abs_of_nonneg h]
    constructor
    · exact fun hh => by linarith [hh.1]
    · exact fun hh => ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos (le_of_not_ge h)]
    have h' := le_of_not_ge h
    constructor
    · exact fun hh => by linarith [hh.2]
    · exact fun hh => ⟨by linarith, by linarith⟩


end D5.S3.Quantum.FourierCircuit.NumericalRangeBellGram

namespace D5.S3.Quantum.FourierCircuit.NumericalRangeBellGram

/-- An oriented pair of real axes obtained from a complex unit. -/
theorem unit_axes_coordinates (z : ℂ) (h : ‖z‖ = 1) :
    z.re^2+z.im^2=1 ∧ (-z.im)^2+z.re^2=1 ∧
      z.re*(-z.im)+z.im*z.re=0 := by
  have hsq := Complex.sq_norm z
  rw [h, Complex.normSq_apply] at hsq
  constructor
  · nlinarith
  constructor
  · nlinarith
  · ring

/-- Matrix-coordinate extractor: each literal real planar block is the
sum of two signed outer products of genuine oriented unit axes. -/
theorem signed_outer (a b c d : ℝ) :
    let s := ‖conformal a b c d‖+‖anticonformal a b c d‖
    let t := ‖conformal a b c d‖-‖anticonformal a b c d‖
    ∃ o r : ℂ, ‖o‖=1 ∧ ‖r‖=1 ∧
      a=s*o.re*r.re+t*o.im*r.im ∧
      b=s*o.re*r.im-t*o.im*r.re ∧
      c=s*o.im*r.re-t*o.re*r.im ∧
      d=s*o.im*r.im+t*o.re*r.re := by
  let A := conformal a b c d
  let B := anticonformal a b c d
  let s := ‖A‖+‖B‖
  let t := ‖A‖-‖B‖
  change ∃ o r : ℂ, ‖o‖=1 ∧ ‖r‖=1 ∧ _
  obtain ⟨l,r,hl,hr,hdiag⟩ := signed_axes A B
  let o := conj l
  have ho : ‖o‖=1 := by simpa [o, Complex.norm_conj]
  have hroit : r*conj r=1 := unit_mul_conj r hr
  have hlout : o*l=1 := by dsimp [o]; rw [mul_comm]; exact unit_mul_conj l hl
  have transport (w : ℂ) :
      A*w+B*conj w = o*(((s*(conj r*w).re : ℝ) : ℂ)+((t*(conj r*w).im : ℝ) : ℂ)*I) := by
    let z := conj r*w
    have hz : ((z.re : ℝ) : ℂ)+((z.im : ℝ) : ℂ)*I=z := Complex.re_add_im z
    have hz' : r*z=w := by dsimp [z]; rw [← mul_assoc, hroit, one_mul]
    have h := hdiag z.re z.im
    rw [hz, hz'] at h
    rw [← h, ← mul_assoc, hlout, one_mul]
  have h0 := transport (⟨1,0⟩ : ℂ)
  have h1 := transport (⟨0,1⟩ : ℂ)
  change conformal a b c d * _ + anticonformal a b c d * _ = _ at h0 h1
  rw [literal_block] at h0 h1
  have h00 := congrArg Complex.re h0
  have h01 := congrArg Complex.im h0
  have h10 := congrArg Complex.re h1
  have h11 := congrArg Complex.im h1
  change ∃ o r : ℂ, ‖o‖=1 ∧ ‖r‖=1 ∧
    a=s*o.re*r.re+t*o.im*r.im ∧ b=s*o.re*r.im-t*o.im*r.re ∧
    c=s*o.im*r.re-t*o.re*r.im ∧ d=s*o.im*r.im+t*o.re*r.re
  refine ⟨o,r,ho,hr, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] at h00 h01 h10 h11
    linarith

end D5.S3.Quantum.FourierCircuit.NumericalRangeBellGram

namespace D5.S3.Quantum.FourierCircuit.NumericalRangeBellGram

def mix {ι : Type*} (x y : ℝ) (u v : ι → ℝ) : ι → ℝ :=
  fun i => x*u i+y*v i

def planeDot (u v : Fin 3 → ℝ) : ℝ :=
  u 0*v 0+u 1*v 1+u 2*v 2

theorem lift_rotated_axes (u v : Fin 3 → ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    (hu : planeDot u u=1) (hv : planeDot v v=1) (huv : planeDot u v=0) :
    let r := mix z.re z.im u v
    let s := mix (-z.im) z.re u v
    planeDot r r=1 ∧ planeDot s s=1 ∧ planeDot r s=0 := by
  obtain ⟨h1,h2,h3⟩ := unit_axes_coordinates z hz
  dsimp [planeDot, mix] at hu hv huv ⊢
  constructor
  · linear_combination z.re^2*hu+z.im^2*hv+2*z.re*z.im*huv+h1
  constructor
  · linear_combination z.im^2*hu+z.re^2*hv-2*z.re*z.im*huv+h2
  · linear_combination -z.re*z.im*hu+z.im*z.re*hv+(z.re^2-z.im^2)*huv

/-- Actual ambient rank-two coefficient transport: given any orthonormal
coordinate planes containing the left/right supports, the coefficients
of the same ambient tensor become two orthonormal signed rank-one modes.
No common eigenframe on either site is required. -/
theorem ambient_two_mode (a b c d : ℝ) (u v p q : Fin 3 → ℝ)
    (hu : planeDot u u=1) (hv : planeDot v v=1) (huv : planeDot u v=0)
    (hp : planeDot p p=1) (hq : planeDot q q=1) (hpq : planeDot p q=0) :
    let s := ‖conformal a b c d‖+‖anticonformal a b c d‖
    let t := ‖conformal a b c d‖-‖anticonformal a b c d‖
    ∃ X Y P Q : Fin 3 → ℝ,
      planeDot X X=1 ∧ planeDot Y Y=1 ∧ planeDot X Y=0 ∧
      planeDot P P=1 ∧ planeDot Q Q=1 ∧ planeDot P Q=0 ∧
      ∀ i j : Fin 3,
          a*u i*p j+b*u i*q j+c*v i*p j+d*v i*q j =
            s*X i*P j+t*Y i*Q j := by
  obtain ⟨o,r,ho,hr,ha,hb,hc,hd⟩ := signed_outer a b c d
  obtain ⟨hX,hY,hXY⟩ := lift_rotated_axes u v o ho hu hv huv
  obtain ⟨hP,hQ,hPQ⟩ := lift_rotated_axes p q r hr hp hq hpq
  refine ⟨mix o.re o.im u v, mix (-o.im) o.re u v,
      mix r.re r.im p q, mix (-r.im) r.re p q,
      hX,hY,hXY,hP,hQ,hPQ,fun i j => ?_⟩
  dsimp [mix] at *
  linear_combination (u i*p j)*ha+(u i*q j)*hb+(v i*p j)*hc+(v i*q j)*hd

end D5.S3.Quantum.FourierCircuit.NumericalRangeBellGram

namespace D5.S3.Quantum.FourierCircuit.NumericalRangeBellGram

/-- Square-root-free equivalent of the rank-two Bell cap, with the
necessary trace-side inequality preventing spurious squaring. -/
theorem bell_cap_iff_squared_invariants (a b c d : ℝ) :
    let u := ‖conformal a b c d‖
    let v := ‖anticonformal a b c d‖
    let t := a^2+b^2+c^2+d^2
    let q := (a*d-b*c)^2
    (u+v)+|u-v| ≤ 2 ↔ t≤4 ∧ 4*q≤(4-t)^2 := by
  have hh := bell_cap_iff_two_disks a b c d
  dsimp only at hh ⊢
  rw [hh, two_disks_iff_gram_bound]
  let t := a^2+b^2+c^2+d^2
  let d₀ := a*d-b*c
  have hq : |d₀|^2=d₀^2 := sq_abs _
  have hn : 0≤ |d₀| := abs_nonneg _
  change t+2*|d₀| ≤ 4 ↔ t≤4 ∧ 4*d₀^2≤(4-t)^2
  rw [← hq]
  constructor
  · intro h
    have h₁ : 0≤4-t := by linarith
    have h₂ : 2*|d₀|≤4-t := by linarith
    exact ⟨by linarith, by nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0≤4-t+2*|d₀| by linarith)]⟩
  · rintro ⟨h₁,h₂⟩
    nlinarith

end D5.S3.Quantum.FourierCircuit.NumericalRangeBellGram

open Matrix
namespace D5.S3.Quantum.FourierCircuit.NumericalRangeBellGram

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] {R : Type*} [CommSemiring R]

/-- The first shared Gram moment is the squared Hilbert–Schmidt norm of
the actual two-site coefficient matrix. No commutation is required. -/
theorem first_moment (U : Matrix m k R) (V : Matrix n k R) :
    trace ((U*Vᵀ)*(U*Vᵀ)ᵀ) = trace ((Uᵀ*U)*(Vᵀ*V)) := by
  let H := Vᵀ*V
  have ht : (U*Vᵀ)*(U*Vᵀ)ᵀ = (U*H)*Uᵀ := by simp [H, transpose_mul, Matrix.mul_assoc]
  rw [ht, trace_mul_comm, ← Matrix.mul_assoc]

/-- The second shared Gram moment is the fourth singular-value moment of
the very same two-site coefficient matrix. -/
theorem second_moment (U : Matrix m k R) (V : Matrix n k R) :
    let C := (U*Vᵀ)*(U*Vᵀ)ᵀ
    let S := (Uᵀ*U)*(Vᵀ*V)
    trace (C*C) = trace (S*S) := by
  let H := Vᵀ*V
  let A := U*H
  have ht : (U*Vᵀ)*(U*Vᵀ)ᵀ = A*Uᵀ := by simp [A, H, transpose_mul, Matrix.mul_assoc]
  dsimp
  rw [ht]
  calc
    trace ((A*Uᵀ)*(A*Uᵀ)) = trace (((A*Uᵀ)*A)*Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = trace (Uᵀ*(((A*Uᵀ)*A))) := trace_mul_comm _ _
    _ = trace (((Uᵀ*U)*(Vᵀ*V))*((Uᵀ*U)*(Vᵀ*V))) := by simp [A, H, Matrix.mul_assoc]

end D5.S3.Quantum.FourierCircuit.NumericalRangeBellGram

namespace D5.S3.Quantum.FourierCircuit.NumericalRangeBellGram

open Matrix

/-- The literal planar block lets us read both Bell inequalities directly
from products of the input Grams without any commuting-frame assumption. -/
theorem actual_planar_gram_cap {k : Type*} [Fintype k]
    (U V : Matrix (Fin 2) k ℝ) (a b c d : ℝ)
    (h : U*Vᵀ = !![a,b;c,d]) :
    let u := ‖conformal a b c d‖
    let v := ‖anticonformal a b c d‖
    let S := (Uᵀ*U)*(Vᵀ*V)
    let T := trace S
    let R := (T^2-trace (S*S))/2
    u+v+|u-v| ≤ 2 ↔ T ≤ 4 ∧ 4*R ≤ (4-T)^2 := by
  have hp := bell_cap_iff_squared_invariants a b c d
  dsimp only at hp ⊢
  rw [hp]
  rw [← first_moment U V, ← second_moment U V, h]
  have hT : trace (!![a,b;c,d] * (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) =
      a^2+b^2+c^2+d^2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    simp
    ring
  have hR :
      let C := !![a,b;c,d] * (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
      ((trace C)^2 - trace (C*C))/2 = (a*d-b*c)^2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    simp
    ring
  dsimp only at hR
  rw [hR, hT]

end D5.S3.Quantum.FourierCircuit.NumericalRangeBellGram
