import NativeGateInterval
import NativePrimeAxis
namespace NativePrimeReach
open NativePrimeAxis NativeGateInterval NativeGateClasses NativeGateWord NativeWords
open NativeHopfStability (drift)
open Quaternion Real
local notation "Q" => Quaternion ℝ
noncomputable section

def D (j : ℕ) := sin (π*squareError j/256)^2

theorem winding (j : ℕ) (k : ℤ) :
    sin (π*(squareError j + 256*(k:ℝ))/256)^2 = D j := by
  unfold D
  rw [← sq_abs, show π*(squareError j + 256*(k:ℝ))/256 =
    π*squareError j/256 + (k:ℝ)*π by ring, sin_add_int_mul_pi,
    abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul,sq_abs]

theorem liftAxis (q : Q) (hq : normSq q = 1) (t : ℝ)
    (h : drift 1 q = sin (π*t/256)^2) :
    ∃ u : Axis, ∀ m, coord m (turn u t) = coord m q := by
  simp only [drift,star_one,one_mul] at h
  rw [normSq_def'] at hq
  let s := sin (π*t/256)
  have he : q.imI^2 + q.imJ^2 + q.imK^2 = s^2 := by unfold s; linarith
  by_cases z : s = 0
  · rw [z] at he
    have a := sq_nonneg q.imI
    have b := sq_nonneg q.imJ
    have c := sq_nonneg q.imK
    refine ⟨⟨1,0,0,by norm_num⟩,fun m => ?_⟩
    unfold s at z
    simp only [coord,turn,z,mul_zero]
    split_ifs <;> linarith
  · have hn : (q.imI/s)^2 + (q.imJ/s)^2 + (q.imK/s)^2 = 1 := by
      rw [div_pow,div_pow,div_pow,← add_div,← add_div,he,div_self (pow_ne_zero 2 z)]
    refine ⟨⟨q.imI/s,q.imJ/s,q.imK/s,hn⟩,fun m => ?_⟩
    unfold s at *
    simp only [coord,turn,div_mul_cancel₀ _ z]

def reaches (v w : Word) (p : Q) (j : ℕ) (k : ℤ) (x y : ℝ) :=
  ∃ u : Axis, let q := p * turn u (squareError j + 256*(k:ℝ))
              readout v p q = x ∧ readout w p q = y

theorem triangle (v w : Word) (a : idx v ≠ idx w) (p : Q) (hp : normSq p = 1)
    (j : ℕ) (k : ℤ) (x y : ℝ) :
    reaches v w p j k x y ↔ max x y ≤ 4*D j ∧ 4*D j ≤ x+y := by
  let t := squareError j + 256*(k:ℝ)
  have hd (u : Axis) : drift p (p*turn u t) = D j := by
    rw [drift,← mul_assoc,star_mul_self,hp,coe_one,one_mul,← winding j k]
    simp only [turn,t]
    linarith [sin_sq_add_cos_sq (π*(squareError j + 256*(k:ℝ))/256)]
  have hn (u : Axis) : normSq (p*turn u t) = 1 := by rw [map_mul,hp,unitTurn,mul_one]
  constructor
  · rintro ⟨u,b,c⟩
    obtain ⟨l,r⟩ := (interval v w a x y (D j)).mp ⟨p,_,hp,hn u,b,c,hd u⟩
    constructor <;> linarith [(le_min_iff.mp r).2]
  · rintro ⟨l,r⟩
    have d : D j ≤ 1 := by unfold D; nlinarith [sin_sq_add_cos_sq (π*squareError j/256)]
    obtain ⟨q,hq,e,b,c⟩ := realize _ _ (by unfold idx; omega) (by unfold idx; omega)
      a x y (D j) (by linarith) (le_min d (by linarith))
    obtain ⟨u,f⟩ := liftAxis q hq t (e.trans (winding j k).symm)
    refine ⟨u,?_,?_⟩
    all_goals rw [formula _ _ _ hp (hn u),hd u,← mul_assoc,star_mul_self,hp,coe_one,one_mul,f]
    · unfold idx at b; linarith
    · unfold idx at c; linarith

theorem overlap (v w : Word) (a : idx v ≠ idx w) (p : Q) (hp : normSq p = 1)
    (i j : ℕ) (k l : ℤ) :
    (∃ x y, reaches v w p i k x y ∧ reaches v w p j l x y) ↔
      D i ≤ 2*D j ∧ D j ≤ 2*D i := by
  simp only [triangle v w a p hp,max_le_iff]
  constructor
  · rintro ⟨x,y,⟨⟨b,c⟩,d⟩,⟨⟨e,f⟩,g⟩⟩
    constructor <;> linarith
  · rintro ⟨b,c⟩
    refine ⟨4*min (D i) (D j),4*min (D i) (D j),?_⟩
    have hi : 0 ≤ D i := sq_nonneg _
    have hj : 0 ≤ D j := sq_nonneg _
    rcases le_total (D i) (D j) with h|h
    · rw [min_eq_left h]
      exact ⟨⟨⟨le_rfl,le_rfl⟩,by linarith⟩,⟨⟨by linarith,by linarith⟩,by linarith⟩⟩
    · rw [min_eq_right h]
      exact ⟨⟨⟨by linarith,by linarith⟩,by linarith⟩,⟨⟨le_rfl,le_rfl⟩,by linarith⟩⟩

#print axioms overlap
#print axioms triangle
end
end NativePrimeReach
