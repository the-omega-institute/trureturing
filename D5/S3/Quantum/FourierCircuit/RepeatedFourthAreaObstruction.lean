/- GID: D5/S3/Quantum/FourierCircuit/RepeatedFourthAreaObstruction
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/RepeatedFourthAreaObstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The actual real row transfer has oriented determinant two, contradicting three rotated horizontal quaternion overlap gates. -/
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.RepeatedFourthAreaObstruction

local notation "trans" => (fun (a b w : ℂ) => a*w+b*conj w)
local notation "lrow" => (fun (x a b : Fin 3 → ℝ) (j : Fin 3) (w : ℂ) =>
  x j*(a j*Complex.re w-b j*Complex.im w))
local notation "rrow" => (fun (a b : Fin 3 → ℝ) (j : Fin 3) (w : ℂ) =>
  ((a j)^2-(b j)^2)/2*Complex.re w+a j*b j*Complex.im w)

/-- The actual two selected rows of the real L,R transfer force its
oriented determinant to be two. The hypotheses are the literal real
orthonormal-frame off-diagonal relation, nonzero oriented area, and
the exact physical row transfer equation at every complex input. -/
theorem actual_transfer_det_two (x a b : Fin 3 → ℝ) (alpha beta : ℂ)
    (hx0 : 0<x 0) (hx1 : 0<x 1)
    (hoff : a 0*a 1+b 0*b 1= -(x 0*x 1))
    (hminor : a 0*b 1-a 1*b 0≠0)
    (htransfer : ∀ j w, lrow x a b j w = rrow a b j (trans alpha beta w)) :
    Complex.normSq alpha-Complex.normSq beta=2 := by
  let t00 := (trans alpha beta 1).re
  let t10 := (trans alpha beta 1).im
  let t01 := (trans alpha beta Complex.I).re
  let t11 := (trans alpha beta Complex.I).im
  let r00 := ((a 0)^2-(b 0)^2)/2
  let r10 := ((a 1)^2-(b 1)^2)/2
  let r01 := a 0*b 0
  let r11 := a 1*b 1
  let l00 := x 0*a 0
  let l10 := x 1*a 1
  let l01 := -(x 0*b 0)
  let l11 := -(x 1*b 1)
  have h00 : l00=r00*t00+r01*t10 := by
    simpa [l00,r00,r01,t00,t10] using htransfer 0 1
  have h10 : l10=r10*t00+r11*t10 := by
    simpa [l10,r10,r11,t00,t10] using htransfer 1 1
  have h01 : l01=r00*t01+r01*t11 := by
    simpa [l01,r00,r01,t01,t11,mul_neg] using htransfer 0 Complex.I
  have h11 : l11=r10*t01+r11*t11 := by
    simpa [l11,r10,r11,t01,t11,mul_neg] using htransfer 1 Complex.I
  have hR : r00*r11-r01*r10=
      ((a 0*a 1+b 0*b 1)*(a 0*b 1-a 1*b 0))/2 := by
    dsimp [r00,r11,r01,r10]
    ring
  rw [hoff] at hR
  have hRne : r00*r11-r01*r10≠0 := by
    rw [hR]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (ne_of_gt hx0) (ne_of_gt hx1))) hminor)
      (by norm_num)
  have hL : l00*l11-l01*l10=2*(r00*r11-r01*r10) := by
    rw [hR]
    dsimp [l00,l11,l01,l10]
    ring
  have hdet : l00*l11-l01*l10=
      (r00*r11-r01*r10)*(t00*t11-t01*t10) := by
    rw [h00,h10,h01,h11]
    ring
  have hEq : (r00*r11-r01*r10)*(t00*t11-t01*t10)=
      (r00*r11-r01*r10)*2 := by
    rw [← hdet,hL]
    ring
  have hT : t00*t11-t01*t10=2 := mul_left_cancel₀ hRne hEq
  have hT' : t00*t11-t01*t10=Complex.normSq alpha-Complex.normSq beta := by
    simp [t00,t10,t01,t11,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  linarith only [hT,hT']

private theorem trans_area (alpha beta u v : ℂ) :
    (trans alpha beta u * conj (trans alpha beta v)).im =
      (Complex.normSq alpha-Complex.normSq beta)*(u*conj v).im := by
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring

private theorem rotated_real_zero (alpha beta w z u v : ℂ)
    (hdet : Complex.normSq alpha-Complex.normSq beta=2)
    (hw : Complex.normSq w=1) (hz : Complex.normSq z=1)
    (hRe : (conj w*z).re= -(1:ℝ)/2)
    (horiz : (u*conj v+trans alpha beta (conj w*u)*
      conj (trans alpha beta (conj z*v))).im=0) :
    (u*conj v).re=0 := by
  have hrot : (conj w*u)*conj (conj z*v)=(conj w*z)*(u*conj v) := by
    simp only [map_mul,Complex.conj_conj]
    ring
  rw [Complex.add_im,trans_area,hdet,hrot] at horiz
  have hMul : ((conj w*z)*(u*conj v)).im =
      -(1:ℝ)/2*(u*conj v).im+(conj w*z).im*(u*conj v).re := by
    rw [Complex.mul_im,hRe]
  rw [hMul] at horiz
  have hi : (conj w*z).im≠0 := by
    intro hi
    have hn : Complex.normSq (conj w*z)=1 := by
      rw [Complex.normSq_mul,Complex.normSq_conj,hw,hz,mul_one]
    rw [Complex.normSq_apply,hRe,hi] at hn
    norm_num at hn
  have he : (conj w*z).im*(u*conj v).re=0 := by nlinarith only [horiz]
  exact (mul_eq_zero.mp he).resolve_left hi

private theorem three_real_orthogonal_impossible (u : Fin 3 → ℂ)
    (hne : ∀ i, u i≠0)
    (h01 : (u 0*conj (u 1)).re=0)
    (h12 : (u 1*conj (u 2)).re=0)
    (h20 : (u 2*conj (u 0)).re=0) : False := by
  let x := u 0*conj (u 1)
  let y := u 1*conj (u 2)
  let z := u 2*conj (u 0)
  have hx : x.re=0 := h01
  have hy : y.re=0 := h12
  have hz : z.re=0 := h20
  have hr : (x*y*z).re=0 := by simp [Complex.mul_re,Complex.mul_im,hx,hy,hz]
  have hprod : x*y*z=(u 0*conj (u 0))*(u 1*conj (u 1))*(u 2*conj (u 2)) := by
    dsimp [x,y,z]
    ring
  have hi : (x*y*z).im=0 := by
    rw [hprod]
    simp [Complex.mul_conj,Complex.mul_im]
  have hz' : x*y*z=0 := by
    apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im]
    · exact hr
    · exact hi
  have hnonzero (i j : Fin 3) : u i*conj (u j)≠0 := by
    apply mul_ne_zero (hne i)
    intro h
    apply hne j
    simpa using congrArg (fun z : ℂ => conj z) h
  exact (mul_ne_zero (mul_ne_zero (hnonzero 0 1) (hnonzero 1 2)) (hnonzero 2 0)) hz'

/-- Three actual rotated component pairs with horizontal relative
quaternion products cannot have the determinant-two real transfer.
The w are the cube-root rotation phases; only their exact pair real
overlap −1/2 and unit masses are needed. -/
theorem rotated_horizontal_transfer_impossible (alpha beta : ℂ) (w u : Fin 3 → ℂ)
    (hdet : Complex.normSq alpha-Complex.normSq beta=2)
    (hw : ∀ i, Complex.normSq (w i)=1)
    (hRe : ∀ i j, i≠j → (conj (w i)*w j).re= -(1:ℝ)/2)
    (hne : ∀ i, u i≠0)
    (horiz : ∀ i j, i≠j →
      (u i*conj (u j)+trans alpha beta (conj (w i)*u i)*
        conj (trans alpha beta (conj (w j)*u j))).im=0) : False := by
  have hp (i j : Fin 3) (hij : i≠j) : (u i*conj (u j)).re=0 :=
    rotated_real_zero alpha beta (w i) (w j) (u i) (u j) hdet
      (hw i) (hw j) (hRe i j hij) (horiz i j hij)
  exact three_real_orthogonal_impossible u hne (hp 0 1 (by decide))
    (hp 1 2 (by decide)) (hp 2 0 (by decide))

/-- Composed finite physical chart gate. The actual real row transfer
and the horizontal relative quaternion products are incompatible.
The quaternion fourth-frame row reduction supplying these exact
hypotheses remains separate written geometry. -/
theorem repeated_full_fourth_area_impossible (x a b : Fin 3 → ℝ)
    (alpha beta : ℂ) (w u : Fin 3 → ℂ)
    (hx0 : 0<x 0) (hx1 : 0<x 1)
    (hoff : a 0*a 1+b 0*b 1= -(x 0*x 1))
    (hminor : a 0*b 1-a 1*b 0≠0)
    (htransfer : ∀ j z, lrow x a b j z = rrow a b j (trans alpha beta z))
    (hw : ∀ i, Complex.normSq (w i)=1)
    (hRe : ∀ i j, i≠j → (conj (w i)*w j).re= -(1:ℝ)/2)
    (hne : ∀ i, u i≠0)
    (horiz : ∀ i j, i≠j →
      (u i*conj (u j)+trans alpha beta (conj (w i)*u i)*
        conj (trans alpha beta (conj (w j)*u j))).im=0) : False :=
  rotated_horizontal_transfer_impossible alpha beta w u
    (actual_transfer_det_two x a b alpha beta hx0 hx1 hoff hminor htransfer)
    hw hRe hne horiz

#print axioms actual_transfer_det_two
#print axioms rotated_horizontal_transfer_impossible
#print axioms repeated_full_fourth_area_impossible
end D5.S3.Quantum.FourierCircuit.RepeatedFourthAreaObstruction
