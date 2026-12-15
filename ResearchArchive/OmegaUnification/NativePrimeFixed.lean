import NativePrimeReach
namespace NativePrimeFixed
open NativePrimeReach NativePrimeAxis NativeGateInterval NativeGateClasses NativeGateWord NativeWords
open NativeHopfStability (drift)
open Quaternion Real Filter
local notation "Q" => Quaternion ℝ
noncomputable section

def obs (u : Axis) (p : Q) (w : Word) (j : ℕ) (k : ℤ) :=
  readout w p (p * turn u (squareError j + 256*(k:ℝ)))

def vec (u : Axis) : Q := ⟨0,u.a,u.b,u.c⟩

theorem factor (u : Axis) (p : Q) (hp : normSq p = 1) (w : Word) (j : ℕ) (k : ℤ) :
    obs u p w j k = 4*(1-coord (idx w) (vec u))*D j := by
  let t := squareError j + 256*(k:ℝ)
  have hn : normSq (p*turn u t) = 1 := by rw [map_mul,hp,unitTurn,mul_one]
  have c : coord (idx w) (turn u t) = coord (idx w) (vec u)*D j := by
    rw [← winding j k]
    simp only [coord,turn,vec,t,mul_pow]
    split_ifs <;> rfl
  have d : 1-(turn u t).re^2 = D j := by
    rw [← winding j k]
    change 1-cos (π*t/256)^2 = sin (π*t/256)^2
    linarith [sin_sq_add_cos_sq (π*t/256)]
  unfold idx at *
  rw [obs,formula _ _ _ hp hn,drift,← mul_assoc,star_mul_self,hp,coe_one,one_mul,c,d]
  ring

theorem fixed (u : Axis) (p q : Q) (hp : normSq p = 1) (hq : normSq q = 1)
    (v w : Word) (a : idx v ≠ idx w) (i j : ℕ) (k l : ℤ) :
    (obs u p v i k = obs u q v j l ∧ obs u p w i k = obs u q w j l) ↔ D i = D j := by
  rw [factor _ _ hp,factor _ _ hq,factor _ _ hp,factor _ _ hq]
  constructor
  · rintro ⟨b,c⟩
    have h := NativeGateBounds.sumBound (vec u) (idx v) (idx w)
      (by unfold idx; omega) (by unfold idx; omega) a
    change coord _ _ + coord _ _ ≤ u.a^2 + u.b^2 + u.c^2 at h
    rw [u.unit] at h
    by_cases z : 4*(1-coord (idx v) (vec u)) = 0
    · exact mul_left_cancel₀ (by linarith : 4*(1-coord (idx w) (vec u)) ≠ 0) c
    · exact mul_left_cancel₀ z b
  · intro h; rw [h]; exact ⟨rfl,rfl⟩

theorem diff (x y : ℝ) : sin x ^ 2 = sin y ^ 2 ↔ sin (x-y) = 0 ∨ sin (x+y) = 0 := by
  rw [← mul_eq_zero,← sub_eq_zero,sin_sub,sin_add]
  have h : sin x ^ 2 - sin y ^ 2 =
      (sin x*cos y-cos x*sin y)*(sin x*cos y+cos x*sin y) := by
    linear_combination sin y ^ 2 * sin_sq_add_cos_sq x - sin x ^ 2 * sin_sq_add_cos_sq y
  rw [h]

theorem period (x : ℝ) : sin (π*x/256) = 0 ↔ ∃ n : ℤ, x = 256*(n:ℝ) := by
  rw [sin_eq_zero_iff]
  apply exists_congr
  intro n
  constructor
  · intro e
    apply mul_left_cancel₀ pi_ne_zero
    linarith
  · intro e; rw [e]; ring

theorem globalEq (i j : ℕ) : D i = D j ↔
    (∃ n : ℤ, squareError i - squareError j = 256*(n:ℝ)) ∨
    (∃ n : ℤ, squareError i + squareError j = 256*(n:ℝ)) := by
  unfold D
  rw [diff,← sub_div,← add_div,← mul_sub,← mul_add,period,period]

theorem small (x : ℝ) (a : -256 < x) (b : x < 256) :
    (∃ n : ℤ, x = 256*(n:ℝ)) ↔ x = 0 := by
  constructor
  · rintro ⟨n,rfl⟩
    have l : (-1:ℝ) < n := by linarith
    have r : (n:ℝ) < 1 := by linarith
    have ll : (-1:ℤ) < n := by exact_mod_cast l
    have rr : n < 1 := by exact_mod_cast r
    simp [show n = 0 by omega]
  · rintro rfl; exact ⟨0,by simp⟩

theorem tailEq : ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
    (D i = D j ↔ |squareError i| = |squareError j|) := by
  have s : ∀ᶠ j in atTop, |squareError j| < 128 := by
    filter_upwards [(square_converges ∅).abs.eventually
      (gt_mem_nhds (by norm_num : |(0:ℝ)| < 128))] with j h
    rw [square_identity ∅ j (by simp),sub_neg_eq_add] at h
    exact h
  obtain ⟨N,t⟩ := eventually_atTop.mp s
  refine ⟨N,fun i j hi hj => ?_⟩
  obtain ⟨a,b⟩ := abs_lt.mp (t i hi)
  obtain ⟨c,d⟩ := abs_lt.mp (t j hj)
  rw [globalEq,small (_ - _) (by linarith) (by linarith),
    small (_ + _) (by linarith) (by linarith),abs_eq_abs,sub_eq_zero,eq_neg_iff_add_eq_zero]

#print axioms globalEq
#print axioms tailEq
#print axioms fixed
#print axioms diff
end
end NativePrimeFixed
