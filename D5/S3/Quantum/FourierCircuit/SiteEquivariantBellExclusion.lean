/- GID: D5/S3/Quantum/FourierCircuit/SiteEquivariantBellExclusion
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/SiteEquivariantBellExclusion
   mirror-E: none(waiver:physical-cyclic-site-row-shear-bound)
   anchors: []
   utility: none
   digest: Actual cyclic matched-site orthogonality and unit marginal diagonals bound the nonflat shear below the singular Bell gate across the full central interval. -/
import D5.S3.Quantum.FourierCircuit.OrbitFreeBellExclusion
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Quantum.FourierCircuit.SiteEquivariantBellExclusion

open OrbitFreeBellExclusion (A B L siteWeight actual_pair_gate chart_row_dot literal_diagonals)
open SiteSignParityObstruction (Gate)
noncomputable section

set_option maxHeartbeats 8000000

theorem quantitative_row (δ m z t : ℝ) (hd0 : -1/2 ≤ δ) (hd1 : δ ≤ 1/2)
    (hz : 3*m^2+z^2=1/3)
    (h : let l := 9/4+3*δ^2; l^2=9*(2*m*l+6*δ*(t*z))^2+243*(t*z)^2) :
    t^2 ≤ 25/81 := by
  let l := (9/4 : ℝ)+3*δ^2
  let w := 2*m*l+6*δ*(t*z)
  have hl : l > 0 := by dsimp [l]; nlinarith [sq_nonneg δ]
  have hl3 : l ≤ 3 := by
    have hδ : 0 ≤ (δ+1/2)*(1/2-δ) := mul_nonneg (by linarith) (by linarith)
    dsimp [l]
    nlinarith
  change l^2 = 9*w^2+243*(t*z)^2 at h
  have hx : 243*(t*z)^2 ≤ l^2 := by nlinarith [sq_nonneg w]
  have hws : 9*w^2 ≤ l^2 := by nlinarith [sq_nonneg (t*z)]
  have hδs : δ^2 ≤ 1/4 := by nlinarith [mul_nonneg (show 0 ≤ δ+1/2 by linarith) (show 0 ≤ 1/2-δ by linarith)]
  have hss : (6*δ*(t*z))^2 ≤ l^2/25 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hδs) (sq_nonneg (t*z))
    nlinarith [sq_nonneg l]
  have hc : ∀ y : ℝ, y^2 ≤ l^2 → -l ≤ y ∧ y ≤ l := by
    intro y hy
    constructor
    · by_contra! hh
      have hh' := mul_pos (show 0 < -l-y by linarith) (show 0 < l-y by linarith)
      nlinarith
    · by_contra! hh
      have hh' := mul_pos (show 0 < y-l by linarith) (show 0 < y+l by linarith)
      nlinarith
  obtain ⟨hw0,hw1⟩ := hc (3*w) (by nlinarith)
  obtain ⟨hx0,hx1⟩ := hc (5*(6*δ*(t*z))) (by nlinarith)
  have hm1 : m ≤ 4/15 := by
    by_contra! hm
    have hp := mul_pos (sub_pos.mpr hm) hl
    dsimp [w] at hw0 hw1
    linarith
  have hm0 : -4/15 ≤ m := by
    by_contra! hm
    have hp := mul_pos (show 0 < -4/15-m by linarith) hl
    dsimp [w] at hw0 hw1
    linarith
  have hzmin : 3/25 ≤ z^2 := by
    have hp := mul_nonneg (show 0 ≤ m+4/15 by linarith) (show 0 ≤ 4/15-m by linarith)
    nlinarith
  have hl9 : l^2 ≤ 9 := by nlinarith [mul_nonneg (show 0 ≤ 3-l by linarith) (show 0 ≤ 3+l by linarith)]
  have hn := mul_nonneg (sub_nonneg.mpr hzmin) (sq_nonneg t)
  nlinarith

theorem no_central_shear (a t : ℝ) (ha : 1 ≤ a) (hb : a ≤ 2)
    (ht : t^2 ≤ 25/81) :
    let p := a*(3-a)
    ¬ ((p-1)*(9-p) ≤ 4*(6-p)*t^2) := by
  dsimp
  let p := a*(3-a)
  change ¬ ((p-1)*(9-p) ≤ 4*(6-p)*t^2)
  have hp : p ≥ 2 := by
    dsimp [p]
    nlinarith [mul_nonneg (show 0 ≤ a-1 by linarith) (show 0 ≤ 2-a by linarith)]
  have hq : p ≤ 9/4 := by dsimp [p]; nlinarith [sq_nonneg (a-3/2)]
  have hlo : (p-1)*(9-p) ≥ 7 := by nlinarith [mul_nonneg (show 0 ≤ p-2 by linarith) (show 0 ≤ 8-p by linarith)]
  have hhi : 4*(6-p)*t^2 ≤ 400/81 := by
    nlinarith [mul_nonneg (show 0 ≤ p-2 by linarith) (sq_nonneg t)]
  linarith

/-- One literal cyclic orbit row of the real orthogonal kernel frame suffices.
The three sector unit diagonals constrain the shear before invoking Bell PSD. -/
theorem actual_site_row_shear (a t x y v z : ℝ)
    (ha : 1 ≤ a) (hb : a ≤ 2)
    (hn : x^2+y^2+v^2+z^2=1)
    (ho : x*y+y*v+v*x+z^2=0)
    (h0 : siteWeight a t x y v z=1)
    (h1 : siteWeight a t y v x z=1)
    (h2 : siteWeight a t v x y z=1) :
    t^2 ≤ 25/81 := by
  let δ := a-3/2
  let m := (x+y+v)/3
  let d := x-m
  let e := y-m
  let f := v-m
  have hsum : d+e+f=0 := by dsimp [d,e,f,m]; ring
  have hnorm : d^2+e^2+f^2=2/3 := by
    dsimp [d,e,f,m]
    linear_combination (2/3)*hn - (2/3)*ho
  have hz : 3*m^2+z^2=1/3 := by
    dsimp [m]
    linear_combination (1/3)*hn + (2/3)*ho
  have hmean : m^2+2/9=(x^2+y^2+v^2)/3 := by
    dsimp [m]
    linear_combination (-2/9)*hn + (2/9)*ho
  have hx : 2*m*d+d^2-2/9=x^2-(x^2+y^2+v^2)/3 := by
    dsimp [d]
    linear_combination -hmean
  have hy : 2*m*e+e^2-2/9=y^2-(x^2+y^2+v^2)/3 := by
    dsimp [e]
    linear_combination -hmean
  have hv : 2*m*f+f^2-2/9=v^2-(x^2+y^2+v^2)/3 := by
    dsimp [f]
    linear_combination -hmean
  have h0' : L δ (2*m*d+d^2-2/9) (2*m*e+e^2-2/9) (2*m*f+f^2-2/9) + 2*(t*z)*(e-f)=0 := by
    rw [hx,hy,hv]
    simp only [δ,e,f,L,siteWeight] at h0 ⊢
    linear_combination h0-hn
  have h1' : L δ (2*m*e+e^2-2/9) (2*m*f+f^2-2/9) (2*m*d+d^2-2/9) + 2*(t*z)*(f-d)=0 := by
    rw [hx,hy,hv]
    simp only [δ,f,d,L,siteWeight] at h1 ⊢
    linear_combination h1-hn
  have h2' : L δ (2*m*f+f^2-2/9) (2*m*d+d^2-2/9) (2*m*e+e^2-2/9) + 2*(t*z)*(d-e)=0 := by
    rw [hx,hy,hv]
    simp only [δ,d,e,L,siteWeight] at h2 ⊢
    linear_combination h2-hn
  have h := OrbitFreeBellExclusion.spectral_identity δ m (t*z) d e f (2/3) hsum hnorm
    (by norm_num) (by convert h0' using 1 <;> norm_num) (by convert h1' using 1 <;> norm_num)
    (by convert h2' using 1 <;> norm_num)
  apply quantitative_row δ m z t (by dsimp [δ]; linarith) (by dsimp [δ]; linarith) hz
  dsimp only at h ⊢
  nlinarith only [h]

theorem actual_site_equivariance_excludes_central_band (a t x y v z : ℝ)
    (ha : 1 ≤ a) (hb : a ≤ 2)
    (hn : x^2+y^2+v^2+z^2=1)
    (ho : x*y+y*v+v*x+z^2=0)
    (h0 : siteWeight a t x y v z=1)
    (h1 : siteWeight a t y v x z=1)
    (h2 : siteWeight a t v x y z=1) :
    let p := a*(3-a)
    ¬ ((p-1)*(9-p) ≤ 4*(6-p)*t^2) := by
  exact no_central_shear a t ha hb (actual_site_row_shear a t x y v z ha hb hn ho h0 h1 h2)

open Matrix

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

/-- An actual orthogonal site frame with a cyclic row orbit cannot give
a positive singular Bell pair anywhere in the central interval. -/
theorem cyclic_site_frame_has_no_bell_pair
    (H : M4) (i j k : Fin 4) (a t : ℝ) (ha : 1 ≤ a) (hb : a ≤ 2)
    (orth : H*Hᵀ = 1) (hij : i ≠ j)
    (hj0 : H j 0 = H i 1) (hj1 : H j 1 = H i 2)
    (hj2 : H j 2 = H i 0) (hj3 : H j 3 = H i 3)
    (hk0 : H k 0 = H i 2) (hk1 : H k 1 = H i 0)
    (hk2 : H k 2 = H i 1) (hk3 : H k 3 = H i 3)
    (hi : (H*A a t*Hᵀ) i i = 1)
    (hj : (H*A a t*Hᵀ) j j = 1)
    (hk : (H*A a t*Hᵀ) k k = 1) :
    ¬ Gate (A a t) (B a t) := by
  have hnorm : H i 0^2+H i 1^2+H i 2^2+H i 3^2=1 := by
    have hn := chart_row_dot H i i
    rw [orth, Matrix.one_apply_eq] at hn
    nlinarith only [hn]
  have hdot : H i 0*H i 1+H i 1*H i 2+H i 2*H i 0+H i 3^2=0 := by
    have ho := chart_row_dot H i j
    rw [orth, Matrix.one_apply_ne hij, hj0, hj1, hj2, hj3] at ho
    nlinarith only [ho]
  rw [(literal_diagonals H i a t).1] at hi
  rw [(literal_diagonals H j a t).1] at hj
  rw [(literal_diagonals H k a t).1] at hk
  rw [hj0,hj1,hj2,hj3] at hj
  rw [hk0,hk1,hk2,hk3] at hk
  rw [actual_pair_gate]
  exact actual_site_equivariance_excludes_central_band a t _ _ _ _ ha hb hnorm hdot hi hj hk

end
end D5.S3.Quantum.FourierCircuit.SiteEquivariantBellExclusion
