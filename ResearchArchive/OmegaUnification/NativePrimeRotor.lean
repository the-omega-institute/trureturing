import NativePrimeArcEnergy
import NativeHopfCyclePrime
namespace NativePrimeRotor
open NativePrimeArcEnergy NativePrimeMoment NativePrimeCover NativeWords
open NativeHopfCyclePrime NativeHopfRaw Real Quaternion Filter
noncomputable section

theorem pointwise (g : Fin 64) (p : Quaternion ℝ) (hp : normSq p = 1) (x : ℝ) :
    circular x ^ 2 ≤ 2048 * energy3 g p x ∧
    energy3 g p x ≤ (8*(π/256)^2) * circular x ^ 2 := by
  obtain ⟨l,r⟩ := bounds x
  have t : 0 ≤ circular x := by
    by_contra! h
    have k := mul_neg_of_pos_of_neg (by positivity : 0 < π/256) h
    exact k.not_ge ((abs_nonneg _).trans r)
  have a := pow_le_pow_left₀ (by positivity) l 2
  have b := pow_le_pow_left₀ (abs_nonneg _) r 2
  rw [sq_abs] at a b
  rw [invariant _ _ hp]
  constructor <;> linarith

def total (A : Kernel) (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ) (k : ℕ → ℤ) :=
  avg A (fun j => energy3 (g j) (p j) (squareError j + 256*(k j:ℝ)))

theorem sandwich (A : Kernel) (g : ℕ → Fin 64) (p : ℕ → Quaternion ℝ)
    (hp : ∀ j ∈ A.support, normSq (p j) = 1) (k : ℕ → ℤ) :
    energy A k ≤ 2048 * total A g p k ∧
    total A g p k ≤ (8*(π/256)^2) * energy A k := by
  have mul (a : ℝ) (f : ℕ → ℝ) : a * avg A f = avg A (fun j => a*f j) := by
    simpa only [zero_add] using (affine A 0 a f).symm
  unfold energy total
  rw [mul,mul]
  constructor
  · exact compare A _ _ fun j h => (pointwise _ _ (hp j h) _).1
  · exact compare A _ _ fun j h => (pointwise _ _ (hp j h) _).2

theorem rotorRH (P : ℕ → Prop) (A : ℕ → Kernel) (G K : ℝ) (hg : 0 ≤ G)
    (hk : 0 ≤ K) (h : cover P G)
    (s : ∀ᶠ n in atTop, P n → ∀ j ∈ (A n).support, |(j:ℝ)-n| ≤ K*log n^2)
    (g : ℕ → ℕ → Fin 64) (p : ℕ → ℕ → Quaternion ℝ)
    (hp : ∀ n, ∀ j ∈ (A n).support, normSq (p n j) = 1) (k : ℕ → ℕ → ℤ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n →
      total (A n) (g n) (p n) (k n) ≤ (C*windowRate n)^2) ↔ RiemannHypothesis := by
  rw [← arcRH P A G K hg hk h s k]
  constructor
  · rintro ⟨C,hC,c⟩
    refine ⟨√2048*C,by positivity,?_⟩
    filter_upwards [c] with n u
    intro t
    rw [mul_assoc,mul_pow (√2048),sq_sqrt (by norm_num : (0:ℝ) ≤ 2048)]
    exact (sandwich _ _ _ (hp n) _).1.trans (mul_le_mul_of_nonneg_left (u t) (by norm_num))
  · rintro ⟨C,hC,c⟩
    refine ⟨√(8*(π/256)^2)*C,by positivity,?_⟩
    filter_upwards [c] with n u
    intro t
    rw [mul_assoc,mul_pow (√(8*(π/256)^2)),sq_sqrt (by positivity : 0 ≤ 8*(π/256)^2)]
    exact (sandwich _ _ _ (hp n) _).2.trans (mul_le_mul_of_nonneg_left (u t) (by positivity))

#print axioms rotorRH
#print axioms sandwich
end
end NativePrimeRotor
