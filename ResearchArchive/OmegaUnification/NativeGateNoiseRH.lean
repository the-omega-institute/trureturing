import NativeMixedNoise
import NativePrimeAxis
namespace NativeGateNoiseRH
open NativePrimeAxis NativeWords NativeGateWord NativeGateClasses NativePrimeArcEnergy
open NativeGainRH Quaternion Real Filter
local notation "Q" => Quaternion ℝ
noncomputable section

theorem maxError (a b x y d δ e : ℝ) (hd : 0 ≤ δ)
    (hx : |x-d-a| ≤ δ*a+e) (hy : |y-d-b| ≤ δ*b+e) :
    |max x y-d-max a b| ≤ δ*max a b+e := by
  have l := hx.trans (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left a b) hd) e)
  have r := hy.trans (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_right a b) hd) e)
  rw [abs_le] at l r ⊢
  constructor
  · rcases le_total a b with h|h
    · rw [max_eq_right h] at r ⊢
      linarith [le_max_right x y]
    · rw [max_eq_left h] at l ⊢
      linarith [le_max_left x y]
  · rcases le_total x y with h|h
    · rw [max_eq_right h]; linarith [le_max_right a b]
    · rw [max_eq_left h]; linarith [le_max_left a b]

structure Sample where
  w : Word
  g : Fin 64
  u : Axis
  p : Q
  hp : normSq p = 1
  k : ℤ

def target (s : Sample) (i : ℕ) :=
  s.p * turn s.u (squareError i + 256*(s.k:ℝ))
def before (s : Sample) (i : ℕ) := readout s.w s.p (target s i)
def afterGate (s : Sample) (i : ℕ) := readout (s.w ++ [s.g]) s.p (target s i)
def signal (s : Sample) (i : ℕ) := max (before s i) (afterGate s i)

theorem envelope (s : ℕ → Sample) :
    ∀ᶠ i in atTop, (1/8192)*squareError i^2 ≤ signal (s i) i ∧
      signal (s i) i ≤ (4*(π/256)^2)*squareError i^2 := by
  filter_upwards [localArc] with i h
  have a := pointwise (s i).w (s i).g (s i).p (s i).hp (s i).u
    (squareError i + 256*((s i).k:ℝ))
  rw [circular_shift,circular_small _ h,sq_abs] at a
  change squareError i^2 ≤ 8192*signal (s i) i ∧
    signal (s i) i ≤ (4*(π/256)^2)*squareError i^2 at a
  exact ⟨by linarith [a.1],a.2⟩

theorem criterion (s : ℕ → Sample) (x y : ℕ → ℝ) (B d δ : ℝ)
    (hB : 0 ≤ B) (hd : 0 ≤ δ) (hu : δ < 1)
    (hx : ∀ᶠ i in atTop, |x i-d-before (s i) i| ≤ δ*before (s i) i+B*windowRate i^2)
    (hy : ∀ᶠ i in atTop, |y i-d-afterGate (s i) i| ≤ δ*afterGate (s i) i+B*windowRate i^2) :
    test (fun i => max (x i) (y i)) ↔ RiemannHypothesis := by
  apply NativeMixedNoise.mixed (fun i => signal (s i) i) _ _ _ B d δ
    (by norm_num : (0:ℝ) < 1/8192) (by positivity : 0 < 4*(π/256)^2) hB hd hu (envelope s)
  filter_upwards [hx,hy] with i a b
  exact maxError _ _ _ _ _ _ _ hd a b

#print axioms maxError
#print axioms envelope
#print axioms criterion
end
end NativeGateNoiseRH
