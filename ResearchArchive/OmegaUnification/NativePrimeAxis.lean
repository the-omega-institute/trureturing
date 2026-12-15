import NativeGateBounds
import NativePrimeArcEnergy
import NativeHopfRaw
namespace NativePrimeAxis
open NativePrimeArcEnergy NativePrimeMoment NativePrimeCover NativeWords NativeGateWord
open NativeGateBounds Real Quaternion Filter
open NativeHopfStability (drift)
local notation "Q" => Quaternion ℝ
noncomputable section

structure Axis where
  a : ℝ
  b : ℝ
  c : ℝ
  unit : a^2 + b^2 + c^2 = 1

def turn (u : Axis) (x : ℝ) : Q :=
  ⟨cos (π*x/256),u.a*sin (π*x/256),u.b*sin (π*x/256),u.c*sin (π*x/256)⟩

theorem unitTurn (u : Axis) (x : ℝ) : normSq (turn u x) = 1 := by
  simp only [normSq_def',turn]
  linear_combination sin (π*x/256)^2 * u.unit + sin_sq_add_cos_sq (π*x/256)

theorem pointwise (w : Word) (g : Fin 64) (p : Q) (hp : normSq p = 1)
    (u : Axis) (x : ℝ) :
    circular x ^ 2 ≤ 8192 * peak w g p (p*turn u x) ∧
    peak w g p (p*turn u x) ≤ (4*(π/256)^2) * circular x ^ 2 := by
  have hq : normSq (p*turn u x) = 1 := by rw [map_mul,hp,unitTurn,mul_one]
  obtain ⟨lo,hi⟩ := bounds w g p _ hp hq
  have d : drift p (p*turn u x) = sin (π*x/256)^2 := by
    rw [drift,← mul_assoc,star_mul_self,hp,coe_one,one_mul]
    simp only [turn]
    linarith [sin_sq_add_cos_sq (π*x/256)]
  rw [d] at lo hi
  obtain ⟨l,r⟩ := NativeHopfRaw.bounds x
  have t : 0 ≤ circular x := by
    by_contra! h
    have k := mul_neg_of_pos_of_neg (by positivity : 0 < π/256) h
    exact k.not_ge ((abs_nonneg _).trans r)
  have a := pow_le_pow_left₀ (by positivity) l 2
  have b := pow_le_pow_left₀ (abs_nonneg _) r 2
  rw [sq_abs] at a b
  constructor <;> linarith

def total (A : Kernel) (w : ℕ → Word) (g : ℕ → Fin 64) (u : ℕ → Axis) (p : ℕ → Quaternion ℝ) (k : ℕ → ℤ) :=
  avg A (fun j => peak (w j) (g j) (p j) (p j * turn (u j) (squareError j + 256*(k j:ℝ))))

theorem sandwich (A : Kernel) (w : ℕ → Word) (g : ℕ → Fin 64) (u : ℕ → Axis) (p : ℕ → Quaternion ℝ)
    (hp : ∀ j ∈ A.support, normSq (p j) = 1) (k : ℕ → ℤ) :
    energy A k ≤ 8192 * total A w g u p k ∧
    total A w g u p k ≤ (4*(π/256)^2) * energy A k := by
  have mul (a : ℝ) (f : ℕ → ℝ) : a * avg A f = avg A (fun j => a*f j) := by
    simpa only [zero_add] using (affine A 0 a f).symm
  unfold energy total
  rw [mul,mul]
  constructor
  · exact compare A _ _ fun j h => (pointwise _ _ _ (hp j h) _ _).1
  · exact compare A _ _ fun j h => (pointwise _ _ _ (hp j h) _ _).2

theorem axisRH (P : ℕ → Prop) (A : ℕ → Kernel) (G K : ℝ) (hg : 0 ≤ G)
    (hk : 0 ≤ K) (h : cover P G)
    (s : ∀ᶠ n in atTop, P n → ∀ j ∈ (A n).support, |(j:ℝ)-n| ≤ K*log n^2)
    (w : ℕ → ℕ → Word) (g : ℕ → ℕ → Fin 64) (u : ℕ → ℕ → Axis) (p : ℕ → ℕ → Quaternion ℝ)
    (hp : ∀ n, ∀ j ∈ (A n).support, normSq (p n j) = 1) (k : ℕ → ℕ → ℤ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n →
      total (A n) (w n) (g n) (u n) (p n) (k n) ≤ (C*windowRate n)^2) ↔ RiemannHypothesis := by
  rw [← arcRH P A G K hg hk h s k]
  constructor
  · rintro ⟨C,hC,c⟩
    refine ⟨√8192*C,by positivity,?_⟩
    filter_upwards [c] with n u
    intro t
    rw [mul_assoc,mul_pow (√8192),sq_sqrt (by norm_num : (0:ℝ) ≤ 8192)]
    exact (sandwich _ _ _ _ _ (hp n) _).1.trans (mul_le_mul_of_nonneg_left (u t) (by norm_num))
  · rintro ⟨C,hC,c⟩
    refine ⟨√(4*(π/256)^2)*C,by positivity,?_⟩
    filter_upwards [c] with n u
    intro t
    rw [mul_assoc,mul_pow (√(4*(π/256)^2)),sq_sqrt (by positivity : 0 ≤ 4*(π/256)^2)]
    exact (sandwich _ _ _ _ _ (hp n) _).2.trans (mul_le_mul_of_nonneg_left (u t) (by positivity))

#print axioms unitTurn
#print axioms pointwise
#print axioms axisRH
#print axioms sandwich
end
end NativePrimeAxis
