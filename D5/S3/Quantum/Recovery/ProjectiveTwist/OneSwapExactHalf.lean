/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf
   mirror-E: none(waiver:exact-half-chart-elimination-certificate)
   anchors: []
   utility: none
   digest: A fixed-frame one-swap pivot bound and literal exact-half exclusion. -/


module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
The retained scalar certificate is due to Wenlin Zhang (AlyciaBHZ),
commit a6dedae673615f557ca1518eb49dbde297f692ef.
The crossed-overlap equations bound the two real chart coordinates.
-/

@[expose] public section

namespace RTExactHalf
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def M (s z : R) : R :=
  - 16 * s^4 * z + 8 * s^4 + 16 * s^3 * z^2 + 4 * s^3 - 32 * s^2 * z^2 + 32 * s * z^4
    - 4 * s * z^2 + 4 * s * z - s - 4 * z^3 + 2 * z^2

def C (s z : R) : R :=
  6 * s^2 * z - 3 * s^2 + 4 * s * z^2 - 6 * s * z - s + 6 * z^3 + z^2

def BM (s z : R) : R :=
  1536 * s^9 + 1024 * s^8 * z - 3328 * s^8 + 1536 * s^7 * z^2 - 512 * s^7 * z + 8032 *
    s^7 - 2304 * s^6 * z^2 + 2880 * s^6 * z - 7744 * s^6 + 5472 * s^5 * z^2 + 192 * s^5 *
    z + 7904 * s^5 - 3456 * s^4 * z^2 + 1840 * s^4 * z - 4104 * s^4 + 3552 * s^3 * z^2 +
    288 * s^3 * z + 2098 * s^3 - 1248 * s^2 * z^2 + 368 * s^2 * z - 482 * s^2 + 594 * s *
    z^2 - 12 * s * z + 46 * s - 108 * z^2 + 3

def BC (s z : R) : R :=
  4096 * s^11 - 4096 * s^10 * z - 8192 * s^10 + 14336 * s^9 * z + 19712 * s^9 - 8192 *
    s^8 * z^3 - 4096 * s^8 * z^2 - 27904 * s^8 * z - 17024 * s^8 + 12288 * s^7 * z^3 +
    3072 * s^7 * z^2 + 35840 * s^7 * z + 17536 * s^7 - 29184 * s^6 * z^3 - 9984 * s^6 * z^2
    - 26944 * s^6 * z - 8928 * s^6 + 18432 * s^5 * z^3 + 3392 * s^5 * z^2 + 17408 * s^5 * z
    + 4912 * s^5 - 18944 * s^4 * z^3 - 5120 * s^4 * z^2 - 4944 * s^4 * z - 1864 * s^4 +
    6656 * s^3 * z^3 + 1408 * s^3 * z^2 + 640 * s^3 * z + 568 * s^3 - 3168 * s^2 * z^3 -
    624 * s^2 * z^2 + 716 * s^2 * z - 302 * s^2 + 576 * s * z^3 + 300 * s * z^2 - 296 * s
    * z + 52 * s - 72 * z^2 + 48 * z - 6

def quartic (s : R) : R := 16 * s^4 - 16 * s^3 + 16 * s^2 - 8 * s + 3

-- Keep the original ordered-field telescope of the certificate.
set_option linter.unusedSectionVars false in
theorem exact_bezout (s z : R) :
    BM s z * M s z + BC s z * C s z = s * (12 * s - 1)^2 * quartic s := by
  unfold BM M BC C quartic
  ring

theorem quartic_positive (s : R) : 0 < quartic s := by
  have he : quartic s = (4 * s^2 - 2 * s)^2 + 12 * (s - 1 / 3)^2 + 5 / 3 := by unfold quartic; ring
  rw [he]
  positivity

theorem no_exact_half_common (s z : R) (hs : 1 / 4 < s)
    (hm : M s z = 0) (hc : C s z = 0) : False := by
  have h := exact_bezout s z
  rw [hm,hc,mul_zero,mul_zero,zero_add] at h
  have hpos : 0 < s * (12 * s - 1)^2 * quartic s := by
    have h1 : 0 < s := by linarith
    have h2 : 0 < 12 * s - 1 := by linarith
    exact mul_pos (mul_pos h1 (pow_pos h2 2)) (quartic_positive s)
  linarith


end RTExactHalf

namespace RTExactHalf

noncomputable section

open Complex Polynomial
open scoped ComplexConjugate

/-- The source data in the real frame are fixed as the error and signed relative scale vary. -/
structure SourceFrame where
  x : ℝ
  A : ℂ
  B : ℂ

namespace SourceFrame

def U (F : SourceFrame) : ℂ := (F.A + (F.x : ℂ) * F.B)^2
def V (F : SourceFrame) : ℂ := ((F.x : ℂ) * F.A + F.B)^2

def u (F : SourceFrame) (δ : ℝ) : ℝ := (1 - 2 * δ) / (2 * F.x^2)

def N (F : SourceFrame) (u r : ℝ) : ℝ :=
  normSq F.A + 2 * u * (F.A * conj F.B).re * r + normSq F.B * r^2

def P (F : SourceFrame) (δ r : ℝ) : ℝ :=
  let u := F.u δ
  let X := F.A * (F.U + (u : ℂ) * F.V)
  let Y := F.B * ((u : ℂ) * F.U + F.V)
  normSq (X + Y * (r : ℂ)) - (1 - δ)^2 * F.N u r

def Q (F : SourceFrame) (δ r : ℝ) : ℝ :=
  let u := F.u δ
  let Z := F.A * (F.U - (u : ℂ) * F.V)
  let W := F.B * ((u : ℂ) * F.U - F.V)
  normSq (Z + W * (r : ℂ)) - δ^2 * F.N u r

private abbrev α (F : SourceFrame) := normSq F.A
private abbrev β (F : SourceFrame) := normSq F.B
private abbrev g (F : SourceFrame) := (F.A * conj F.B).re
private abbrev p (F : SourceFrame) := normSq F.U
private abbrev q (F : SourceFrame) := normSq F.V
private abbrev s (F : SourceFrame) := F.x^2

private def w (F : SourceFrame) : ℝ := 4 * (F.U * conj F.V).re - 2 * F.s
private def j (F : SourceFrame) : ℝ := 4 * (F.U * conj F.V * (F.A * conj F.B)).re

private def L (F : SourceFrame) (v : ℝ) := 2 * (F.p + F.q) - 1 / 2 - 2 * F.s^2 * v

private def S₀ (F : SourceFrame) (u : ℝ) := F.α * (F.L (u^2) - 2 * F.q * (1 - u^2))
private def S₁ (F : SourceFrame) (u : ℝ) := 2 * u * F.g * F.L (u^2)
private def S₂ (F : SourceFrame) (u : ℝ) := F.β * (F.L (u^2) - 2 * F.p * (1 - u^2))
private def D₀ (F : SourceFrame) (u : ℝ) := F.α * F.w * u
private def D₁ (F : SourceFrame) (u : ℝ) := 2 * u^2 * F.g * F.w + (1 - u^2) * F.j
private def D₂ (F : SourceFrame) (u : ℝ) := F.β * F.w * u

private theorem sum_diff (F : SourceFrame) (δ r : ℝ) (hx : F.x ≠ 0) :
    F.P δ r + F.Q δ r = F.S₀ (F.u δ) + F.S₁ (F.u δ) * r + F.S₂ (F.u δ) * r^2 ∧
    F.P δ r - F.Q δ r = F.D₀ (F.u δ) + F.D₁ (F.u δ) * r + F.D₂ (F.u δ) * r^2 := by
  generalize hu : F.u δ = u
  have ht : 2 * F.x^2 * u = 1 - 2 * δ := by
    rw [← hu, SourceFrame.u]
    field_simp
  have hδ : δ = (1 - 2 * F.x^2 * u) / 2 := by linarith
  unfold P Q
  rw [hu]
  rw [hδ]
  constructor <;>
    simp only [S₀, S₁, S₂, D₀, D₁, D₂, L, w, j, N, normSq_apply,
      add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
      conj_re, conj_im] <;> ring

private def affine (c d : ℝ) : ℝ[X] := Polynomial.C c + Polynomial.C d * X

/-- Residual in the squared normalized error coordinate. -/
private def residual (F : SourceFrame) : ℝ[X] :=
  Polynomial.C (4 * F.α * F.β * F.w^2 * (F.p - F.q)^2) * X +
    affine (F.j * (2 * F.q - 1 / 2)) (F.j * (2 * F.p - 2 * F.s^2) - 4 * F.p * F.g * F.w) *
    affine (F.j * (2 * F.p - 1 / 2)) (F.j * (2 * F.q - 2 * F.s^2) - 4 * F.q * F.g * F.w)

private theorem determinant_factor (F : SourceFrame) (u : ℝ) :
    (F.S₂ u * F.D₀ u - F.S₀ u * F.D₂ u)^2 -
      (F.S₂ u * F.D₁ u - F.S₁ u * F.D₂ u) * (F.S₁ u * F.D₀ u - F.S₀ u * F.D₁ u) =
        F.α * F.β * (1 - u^2)^2 * F.residual.eval (u^2) := by
  simp only [residual, affine, eval_add, eval_mul, eval_C, eval_X,
    S₀, S₁, S₂, D₀, D₁, D₂, L]
  ring

private theorem residual_root (F : SourceFrame) (δ r : ℝ)
    (hx : F.x ≠ 0) (hA : F.A ≠ 0) (hB : F.B ≠ 0)
    (hu : F.u δ < 1) (hu' : 0 < F.u δ) (hP : F.P δ r = 0) (hQ : F.Q δ r = 0) :
    F.residual.IsRoot ((F.u δ)^2) := by
  obtain ⟨hS,hD⟩ := F.sum_diff δ r hx
  rw [hP, hQ, add_zero] at hS
  rw [hP, hQ, sub_zero] at hD
  set u := F.u δ
  have hd := F.determinant_factor u
  have hz :
      (F.S₂ u * F.D₀ u - F.S₀ u * F.D₂ u)^2 -
        (F.S₂ u * F.D₁ u - F.S₁ u * F.D₂ u)*
        (F.S₁ u * F.D₀ u - F.S₀ u * F.D₁ u) = 0 := by
    rw [show F.S₀ u = -(F.S₁ u * r + F.S₂ u * r^2) by linarith only [hS],
      show F.D₀ u = -(F.D₁ u * r + F.D₂ u * r^2) by linarith only [hD]]
    ring
  rw [hz] at hd
  have hv : 0 < 1 - u^2 := by nlinarith [mul_pos hu' (sub_pos.mpr hu)]
  exact (mul_eq_zero.mp hd.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (normSq_pos.mpr hA).ne' (normSq_pos.mpr hB).ne')
      (pow_ne_zero 2 hv.ne'))

private theorem residual_ne_zero (F : SourceFrame) (hA : F.A ≠ 0) (hB : F.B ≠ 0)
    (hw : F.w ≠ 0) (hj : F.j ≠ 0) (hpq : F.p ≠ F.q) : F.residual ≠ 0 := by
  let k := 4 * F.α * F.β * F.w^2 * (F.p - F.q)^2
  let a := F.j * (2 * F.q - 1 / 2)
  let b := F.j * (2 * F.p - 2 * F.s^2) - 4 * F.p * F.g * F.w
  let c := F.j * (2 * F.p - 1 / 2)
  let d := F.j * (2 * F.q - 2 * F.s^2) - 4 * F.q * F.g * F.w
  have hk : 0 < k := by
    dsimp [k]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
      (normSq_pos.mpr hA)) (normSq_pos.mpr hB)) (sq_pos_of_ne_zero hw))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hpq))
  intro hzero
  have he (v : ℝ) : k * v + (a + b * v) * (c + d * v)=0 := by
    have h := congrArg (fun f : ℝ[X] => f.eval v) hzero
    simpa only [residual, affine, eval_add, eval_mul, eval_C, eval_X, eval_zero] using h
  have h₀ := he 0
  have hplus := he 1
  have hminus := he (-1)
  have hac : a * c=0 := by simpa using h₀
  have hbd : b * d=0 := by linarith only [hplus,hminus,hac]
  have hlin : k + a * d + b * c=0 := by linarith only [hplus,hminus]
  have impossible (p q g w j s : ℝ) (hk : 0 < k) (hp : p = 1 / 4)
      (hquad : (j * (2 * p - 2 * s^2) - 4 * p * g * w) * (j * (2 * q - 2 * s^2) - 4 * q * g * w)=0)
      (hlin : k + j * (2 * q - 1 / 2) * (j * (2 * q - 2 * s^2) - 4 * q * g * w)=0) : False := by
    rcases mul_eq_zero.mp hquad with hb | hd
    · have hgw : g * w=j * (1 / 2 - 2 * s^2) := by rw [hp] at hb; linarith only [hb]
      have hd : j * (2 * q - 2 * s^2) - 4 * q * g * w=2 * s^2 * j * (4 * q - 1) := by
        rw [show 4 * q * g * w = 4 * q * (g * w) by ring, hgw]
        ring
      rw [hd] at hlin
      nlinarith only [hk, hlin, sq_nonneg (s * j * (4 * q - 1))]
    · rw [hd, mul_zero, add_zero] at hlin
      exact hk.ne' hlin
  rcases mul_eq_zero.mp hac with ha | hc
  · have hq : F.q=1 / 4 := by
      have h := (mul_eq_zero.mp ha).resolve_left hj
      linarith only [h]
    have hlin' : k + c * b = 0 := by rw [ha] at hlin; linarith only [hlin]
    exact impossible F.q F.p F.g F.w F.j F.s hk hq (by rw [mul_comm]; exact hbd) hlin'
  · have hp : F.p=1 / 4 := by
      have h := (mul_eq_zero.mp hc).resolve_left hj
      linarith only [h]
    rw [hc, mul_zero, add_zero] at hlin
    exact impossible F.p F.q F.g F.w F.j F.s hk hp hbd hlin

private theorem affine_degree_le (a b : ℝ) : (affine a b).natDegree ≤ 1 := by
  unfold affine
  have hc : (Polynomial.C a).natDegree ≤ 1 := by simp
  have hd : (Polynomial.C b * X).natDegree ≤ 1 := by
    simpa using natDegree_C_mul_le b X
  simpa using natDegree_add_le_of_le hc hd

private theorem residual_degree_le (F : SourceFrame) : F.residual.natDegree ≤ 2 := by
  unfold residual
  refine (natDegree_add_le _ _).trans ?_
  apply max_le
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact natDegree_mul_le.trans (Nat.add_le_add (affine_degree_le _ _) (affine_degree_le _ _))

private theorem quadratic_degree_le (a b c : ℝ) :
    (affine a b + Polynomial.C c * X^2).natDegree ≤ 2 := by
  refine (natDegree_add_le _ _).trans ?_
  exact max_le ((affine_degree_le _ _).trans (by decide))
    ((natDegree_C_mul_le _ _).trans (by simp))

private theorem roots_card_le_two {f : ℝ[X]} (hf : f.natDegree ≤ 2) :
    f.roots.toFinset.card ≤ 2 :=
  (Multiset.toFinset_card_le _).trans ((card_roots' f).trans hf)

private theorem u_delta (F : SourceFrame) (δ : ℝ) (hx : F.x ≠ 0) :
    (1 - 2 * F.x^2 * F.u δ) / 2 = δ := by
  unfold SourceFrame.u
  field_simp
  ring

private theorem nonzero_in_r (F : SourceFrame) (u : ℝ)
    (hA : F.A ≠ 0) (hB : F.B ≠ 0) (hu : 0 < u) (hu' : u < 1)
    (hpq : F.p ≠ F.q) :
    affine (F.S₀ u) (F.S₁ u) + Polynomial.C (F.S₂ u) * X^2 ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : ℝ[X] => f.eval 0) h
  have h1 := congrArg (fun f : ℝ[X] => f.eval 1) h
  have hm := congrArg (fun f : ℝ[X] => f.eval (-1)) h
  simp [affine] at h0 h1 hm
  have h2 : F.S₂ u = 0 := by linarith only [h0,h1,hm]
  have ha := (mul_eq_zero.mp h0).resolve_left (normSq_pos.mpr hA).ne'
  have hb := (mul_eq_zero.mp h2).resolve_left (normSq_pos.mpr hB).ne'
  have hfac : (F.p - F.q) * (1 - u^2)=0 := by linarith only [ha,hb]
  have hv : 0 < 1 - u^2 := by nlinarith [mul_pos hu (sub_pos.mpr hu')]
  exact hpq (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hv.ne'))

private theorem profile_ne_zero (F : SourceFrame) (hx : 1 / 2 < F.x) (hx' : F.x < 1)
    (hunit : F.α + F.β + 2 * F.x * F.g = 1) : F.w ≠ 0 ∨ F.j ≠ 0 := by
  by_contra! h
  obtain ⟨hw,hj⟩ := h
  let J := (F.A + (F.x : ℂ) * F.B) * conj ((F.x : ℂ) * F.A + F.B)
  let E := J.re
  let I := J.im
  let b := (F.A * conj F.B).im
  have hUV : F.U * conj F.V = J^2 := by
    unfold U V J
    rw [map_pow]
    ring
  have he0 : E = F.x * (F.α + F.β) + (1 + F.x^2) * F.g := by
    simp only [E, J, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im,
      ofReal_re, ofReal_im]
    ring
  have he : E = F.x + (1 - F.x^2) * F.g := by
    linear_combination he0 + F.x * hunit
  have hi : I = (1 - F.x^2) * b := by
    simp only [I, J, b, add_re, add_im, mul_re, mul_im, conj_re, conj_im,
      ofReal_re, ofReal_im]
    ring
  have hRe : E^2 - I^2 = F.x^2 / 2 := by
    unfold w at hw
    rw [hUV, pow_two, mul_re] at hw
    change 4 * (E * E - I * I) - 2 * F.x^2=0 at hw
    nlinarith only [hw]
  have hIm : (E^2 - I^2) * F.g - 2 * E * I * b = 0 := by
    unfold j at hj
    rw [hUV, pow_two, mul_re (J * J) _, mul_re J J, mul_im J J] at hj
    change 4 * ((E * E - I * I) * F.g - (E * I + I * E) * b)=0 at hj
    nlinarith only [hj]
  have hrel : F.x^2 / 2 * (E - F.x) - 2 * E * I^2 = 0 := by
    rw [hRe] at hIm
    linear_combination (1 - F.x^2) * hIm + (F.x^2 / 2) * he - 2 * E * I * hi
  have hfactor : (E + F.x) * (2 * E - F.x)^2 = 0 := by
    linear_combination - 2 * hrel + 4 * E * hRe
  rcases mul_eq_zero.mp hfactor with hneg | hhalf
  · have hnonneg := normSq_nonneg (F.A + F.B)
    have hab : normSq (F.A + F.B) = 1 + 2 * (1 - F.x) * F.g := by
      have hh : normSq (F.A + F.B) = F.α + F.β + 2 * F.g := by
        simp only [normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]
        ring
      linear_combination hh + hunit
    rw [hab] at hnonneg
    have hpos : 0 < 1 - F.x^2 := by nlinarith [mul_pos (sub_pos.mpr hx') (show 0 < 1 + F.x by linarith)]
    have hprod := mul_nonneg hpos.le hnonneg
    have hg : (1 - F.x^2) * F.g = -2 * F.x := by linarith only [he,hneg]
    have hrewrite : (1 - F.x^2) * (1 + 2 * (1 - F.x) * F.g) = (1 - F.x) * (1 - 3 * F.x) := by
      linear_combination 2 * (1 - F.x) * hg
    rw [hrewrite] at hprod
    exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg (sub_pos.mpr hx') (by linarith))
  · have hh : 2 * E - F.x=0 := by simpa only [pow_two, mul_self_eq_zero] using hhalf
    have hE : E=F.x / 2 := by linarith only [hh]
    rw [hE] at hRe
    nlinarith only [hRe, sq_nonneg I, sq_pos_of_pos (show 0 < F.x by linarith)]

private theorem norm_pos (F : SourceFrame) (u r : ℝ) (hu : 0 < u) (hu' : u < 1)
    (hB : F.B ≠ 0) (hr : r ≠ 0) : 0 < F.N u r := by
  have h : F.N u r = normSq (F.A + ((u * r : ℝ) : ℂ) * F.B) + (1 - u^2) * F.β * r^2 := by
    simp only [N, ofReal_mul, normSq_apply, add_re, add_im, mul_re, mul_im,
      conj_re, conj_im, ofReal_re, ofReal_im]
    ring
  rw [h]
  have hv : 0 < 1 - u^2 := by nlinarith [mul_pos hu (sub_pos.mpr hu')]
  exact add_pos_of_nonneg_of_pos (normSq_nonneg _)
    (mul_pos (mul_pos hv (normSq_pos.mpr hB)) (sq_pos_of_ne_zero hr))

/-- A fixed source with distinct crossed intensities and nonzero difference profile has
at most two errors and at most two signed scales per error in the interior chart. -/
private theorem chart_pivot_filter_profile (F : SourceFrame)
    (hx : F.x ≠ 0) (hA : F.A ≠ 0) (hB : F.B ≠ 0)
    (hpq : normSq F.U ≠ normSq F.V) (hw : F.w ≠ 0) (hj : F.j ≠ 0) :
    ∃ errors : Finset ℝ, errors.card ≤ 2 ∧
      ∀ δ : ℝ, ∃ scales : Finset ℝ, scales.card ≤ 2 ∧
        ∀ r : ℝ, 0 < F.u δ → F.u δ < 1 → F.P δ r = 0 → F.Q δ r = 0 →
          δ ∈ errors ∧ r ∈ scales := by
  classical
  let fromSquare (v : ℝ) := (1 - 2 * F.x^2 * Real.sqrt v) / 2
  refine ⟨F.residual.roots.toFinset.image fromSquare,
    Finset.card_image_le.trans (roots_card_le_two (F.residual_degree_le)), ?_⟩
  intro δ
  by_cases hu : 0 < F.u δ ∧ F.u δ < 1
  · let f := affine (F.S₀ (F.u δ)) (F.S₁ (F.u δ)) + Polynomial.C (F.S₂ (F.u δ)) * X^2
    refine ⟨f.roots.toFinset, roots_card_le_two (quadratic_degree_le _ _ _), ?_⟩
    intro r hu₀ hu₁ hP hQ
    constructor
    · apply Finset.mem_image.mpr
      refine ⟨(F.u δ)^2, Multiset.mem_toFinset.mpr
        ((mem_roots (F.residual_ne_zero hA hB hw hj hpq)).mpr
          (F.residual_root δ r hx hA hB hu₁ hu₀ hP hQ)), ?_⟩
      dsimp [fromSquare]
      rw [Real.sqrt_sq hu₀.le]
      exact F.u_delta δ hx
    · apply Multiset.mem_toFinset.mpr
      apply (mem_roots (F.nonzero_in_r (F.u δ) hA hB hu₀ hu₁ hpq)).mpr
      have h := (F.sum_diff δ r hx).1
      rw [hP,hQ,add_zero] at h
      simpa [IsRoot, f, affine, add_assoc] using h.symm
  · exact ⟨∅, by simp, fun _ h₀ h₁ => (hu ⟨h₀,h₁⟩).elim⟩

private theorem crossed_intensities_ne (F : SourceFrame) (hx : 1 / 2 < F.x) (hx' : F.x < 1)
    (hAB : normSq F.A ≠ normSq F.B) : normSq F.U ≠ normSq F.V := by
  intro hpq
  unfold U V at hpq
  simp only [pow_two, normSq_mul] at hpq
  have hSq := eq_or_eq_neg_of_sq_eq_sq
    (normSq (F.A + (F.x : ℂ) * F.B)) (normSq ((F.x : ℂ) * F.A + F.B))
  have h := hSq (by simpa only [pow_two] using hpq)
  have hnorm : normSq (F.A + (F.x : ℂ) * F.B) = normSq ((F.x : ℂ) * F.A + F.B) := by
    rcases h with h | h
    · exact h
    · linarith only [h, normSq_nonneg (F.A + (F.x : ℂ) * F.B),
        normSq_nonneg ((F.x : ℂ) * F.A + F.B)]
  have hfac : (1 - F.x^2) * (F.α - F.β)=0 := by
    calc
      (1 - F.x^2) * (F.α - F.β) =
          normSq (F.A + (F.x : ℂ) * F.B) - normSq ((F.x : ℂ) * F.A + F.B) := by
        simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
        ring
      _ = 0 := sub_eq_zero.mpr hnorm
  have hpos : 0 < 1 - F.x^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hx') (show 0 < 1 + F.x by linarith)]
  exact hAB (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpos.ne'))

/-- For a fixed normalized source frame with unequal coefficient norms, the two
real equations allow at most two errors and at most two signed pivots per error. -/
theorem chart_pivot_filter (F : SourceFrame)
    (hx : 1 / 2 < F.x) (hx' : F.x < 1) (hA : F.A ≠ 0) (hB : F.B ≠ 0)
    (hunit : normSq F.A + normSq F.B + 2 * F.x * (F.A * conj F.B).re = 1)
    (hAB : normSq F.A ≠ normSq F.B) :
    ∃ errors : Finset ℝ, errors.card ≤ 2 ∧
      ∀ δ : ℝ, ∃ scales : Finset ℝ, scales.card ≤ 2 ∧
        ∀ r : ℝ, 0 < F.u δ → F.u δ < 1 → r ≠ 0 → F.P δ r = 0 → F.Q δ r = 0 →
          δ ∈ errors ∧ r ∈ scales := by
  classical
  have hx₀ : F.x ≠ 0 := by linarith
  by_cases h : ∃ δ r : ℝ, 0 < F.u δ ∧ F.u δ < 1 ∧ r ≠ 0 ∧ F.P δ r = 0 ∧ F.Q δ r = 0
  · obtain ⟨δ,r,hu,hu',hr,hP,hQ⟩ := h
    have hd := (F.sum_diff δ r hx₀).2
    rw [hP,hQ,sub_zero] at hd
    set u := F.u δ
    have he : F.w * u * (F.N u r) + (1 - u^2) * F.j * r = 0 := by
      simp only [D₀,D₁,D₂,N] at hd ⊢
      linear_combination - hd
    have hv : 0 < 1 - u^2 := by nlinarith [mul_pos hu (sub_pos.mpr hu')]
    have hn := F.norm_pos u r hu hu' hB hr
    have hwj : F.w = 0 ↔ F.j = 0 := by
      constructor
      · intro hz
        rw [hz,zero_mul,zero_mul,zero_add] at he
        exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hr)).resolve_left hv.ne'
      · intro hz
        rw [hz,mul_zero,zero_mul,add_zero] at he
        exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn.ne')).resolve_right hu.ne'
    have hw : F.w ≠ 0 := by
      intro hw
      exact (F.profile_ne_zero hx hx' hunit).elim (fun h => h hw) (fun h => h (hwj.mp hw))
    obtain ⟨errors,hcard,hs⟩ := F.chart_pivot_filter_profile hx₀ hA hB
      (F.crossed_intensities_ne hx hx' hAB) hw (fun hj => hw (hwj.mpr hj))
    refine ⟨errors,hcard,fun δ => ?_⟩
    obtain ⟨scales,hcard,hs⟩ := hs δ
    exact ⟨scales,hcard,fun r hu hu' _ => hs r hu hu'⟩
  · exact ⟨∅,by simp,fun _ => ⟨∅,by simp,fun r h₀ h₁ hr hP hQ =>
      (h ⟨_,r,h₀,h₁,hr,hP,hQ⟩).elim⟩⟩

end SourceFrame
end
end RTExactHalf

end
