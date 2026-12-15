import NativeHopfCycle
import NativeHopfRaw
namespace NativeHopfCyclePrime
open NativeWords NativeHopfStability NativeHopfCycle NativeHopfRaw Quaternion Real Filter
local notation "Q" => Quaternion ℝ
noncomputable section

def energy3 (g : Fin 64) (p : Q) (x : ℝ) :=
  let q := p * rot x
  loss p q first + loss (step g p) (step g q) first +
    loss (step g (step g p)) (step g (step g q)) first

theorem invariant (g : Fin 64) (p : Q) (hp : normSq p = 1) (x : ℝ) :
    energy3 g p x = 8*sin (π*x/256)^2 := by
  have hq : normSq (p * rot x) = 1 := by rw [map_mul,hp,normalized,mul_one]
  have e : star p * p = 1 := by rw [star_mul_self,hp,coe_one]
  unfold energy3
  rw [total g _ _ hp hq,drift,← mul_assoc,e,one_mul]
  simp only [rot]
  linarith [sin_sq_add_cos_sq (π*x/256)]

theorem criterion (S : Finset ℕ) (k : ℕ → ℤ) (g : ℕ → Fin 64)
    (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      √(energy3 (g n) (p n) (signal S k n) / 2) ≤ C*windowRate n) ↔ RiemannHypothesis := by
  have e (n : ℕ) : energy3 (g n) (p n) (signal S k n) / 2 =
      second (g n) (signal S k n) := by
    rw [invariant _ _ (hp n),exact_loss]
    ring
  simp only [e]
  exact raw_iff_rh S k g

theorem evenEnergy (g : Fin 64) (p : Q) (hp : normSq p = 1) (x : ℝ) :
    energy3 g p (-x) = energy3 g p x := by
  rw [invariant _ _ hp,invariant _ _ hp,mul_neg,neg_div,Real.sin_neg,neg_sq]

theorem noSigned (g : Fin 64) (p : Q) (hp : normSq p = 1) (r : ℝ) (hr : 0 < r) :
    ¬ ∃ D : ℝ → ℝ, ∀ x : ℝ, |x| ≤ r → D (energy3 g p x) = x := by
  rintro ⟨D,h⟩
  have a := h r (abs_of_pos hr).le
  have b := h (-r) (by rw [abs_neg,abs_of_pos hr])
  rw [evenEnergy _ _ hp] at b
  linarith

#print axioms noSigned
#print axioms invariant
#print axioms criterion
end
end NativeHopfCyclePrime
