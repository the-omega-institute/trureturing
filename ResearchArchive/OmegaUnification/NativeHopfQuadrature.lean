import NativeHopfBias
namespace NativeHopfQuadrature
open NativeHopfCyclePrime NativeHopfBias Quaternion Real
local notation "Q" => Quaternion ℝ
noncomputable section

def sample (g : Fin 64) (p : Q) (x : ℝ) : ℝ × ℝ :=
  (1-energy3 g p x/4,energy3 g p (x+64)/4-1)

theorem coordinates (g : Fin 64) (p : Q) (hp : normSq p = 1) (x : ℝ) :
    sample g p x = (cos (π*x/128),sin (π*x/128)) := by
  rw [sample,bias _ _ hp,invariant _ _ hp]
  congr 1
  have e := cos_two_mul' (π*x/256)
  rw [show 2*(π*x/256) = π*x/128 by ring] at e
  linarith [sin_sq_add_cos_sq (π*x/256)]

def read (u : ℝ × ℝ) := 128*(if u.2 < 0 then -arccos u.1 else arccos u.1)/π

theorem angle (a : ℝ) (lo : -π < a) (hi : a < π) :
    (if sin a < 0 then -arccos (cos a) else arccos (cos a)) = a := by
  rcases lt_or_ge a 0 with h|h
  · have e := sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (show -a < π by linarith)
    rw [Real.sin_neg] at e
    rw [ite_eq_left (by linarith : sin a < 0),← Real.cos_neg a,
      arccos_cos (by linarith) (by linarith),neg_neg]
  · rw [ite_eq_right (not_lt.mpr (sin_nonneg_of_nonneg_of_le_pi h hi.le)),arccos_cos h hi.le]

theorem exactPair (g : Fin 64) (p : Q) (hp : normSq p = 1) (x : ℝ) (k : ℤ)
    (hx : |x| < 128) : read (sample g p (x+256*k)) = x := by
  have a := mul_lt_mul_of_pos_left (abs_lt.mp hx).1 pi_pos
  have b := mul_lt_mul_of_pos_left (abs_lt.mp hx).2 pi_pos
  rw [coordinates _ _ hp,show π*(x+256*k)/128 = π*x/128 + k*(2*π) by ring,
    cos_add_int_mul_two_pi,sin_add_int_mul_two_pi,read]
  dsimp only
  rw [angle _ (by linarith) (by linarith)]
  field_simp

def distSq (u v : ℝ × ℝ) := (u.1-v.1)^2+(u.2-v.2)^2

theorem chord (g h : Fin 64) (p q : Q) (hp : normSq p = 1) (hq : normSq q = 1)
    (x y : ℝ) : distSq (sample g p x) (sample h q y) = 4*sin (π*(x-y)/256)^2 := by
  rw [coordinates _ _ hp,coordinates _ _ hq,distSq]
  dsimp only
  have e := cos_two_mul' (π*(x-y)/256)
  rw [show 2*(π*(x-y)/256) = π*x/128-π*y/128 by ring,cos_sub] at e
  linarith [sin_sq_add_cos_sq (π*x/128),sin_sq_add_cos_sq (π*y/128),
    sin_sq_add_cos_sq (π*(x-y)/256)]

theorem period (g : Fin 64) (p : Q) (hp : normSq p = 1) (x : ℝ) (k : ℤ)
    (lo : -128 < x) (hi : x ≤ 128) : read (sample g p (x+256*k)) = x := by
  rcases hi.eq_or_lt with h|h
  · subst x
    rw [coordinates _ _ hp,show π*(128+256*k)/128 = π + k*(2*π) by ring,
      cos_add_int_mul_two_pi,sin_add_int_mul_two_pi,cos_pi,sin_pi,read]
    simp [Real.arccos_neg_one]
  · exact exactPair g p hp x k (abs_lt.mpr ⟨lo,h⟩)

theorem collision (g : Fin 64) (p : Q) (hp : normSq p = 1) :
    sample g p (-128) = sample g p 128 := by
  rw [coordinates _ _ hp,coordinates _ _ hp,show π*(-128)/128 = -π by ring,
    show π*128/128 = π by ring,Real.cos_neg,Real.sin_neg,sin_pi,neg_zero]

#print axioms period
#print axioms collision
#print axioms chord
#print axioms exactPair
end
end NativeHopfQuadrature
