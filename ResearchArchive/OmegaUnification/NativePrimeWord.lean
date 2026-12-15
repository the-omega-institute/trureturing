import NativePrimeStages
import NativeGateWord
namespace NativePrimeWord
open NativeGateWord NativeGateSwitch NativeHopfCycle NativeHopfStability NativeHopfRaw
open NativePrimeStages NativePrimeMoment NativePrimeCover NativeWords Real Quaternion Filter
local notation "Q" => Quaternion ℝ
noncomputable section

def readout (w : Word) (p q : Q) := loss (run w p) (run w q) first
def peak (w : Word) (g : Fin 64) (p q : Q) :=
  max (readout w p q) (readout (w ++ [g]) p q)

theorem pairMax (w : Word) (g : Fin 64) (p : Q) (hp : normSq p = 1) (x : ℝ) :
    peak w g p (p*rot x) = stage false g p x := by
  have u : normSq (p*rot x) = 1 := by rw [map_mul,hp,normalized,mul_one]
  have t : star p * (p*rot x) = rot x := by
    rw [← mul_assoc,star_mul_self,hp,coe_one,one_mul]
  have f (v : Word) : readout v p (p*rot x) =
      if count v % 3 = 0 then 0 else 4*sin (π*x/256)^2 := by
    rw [readout,law v _ _ hp u (by rw [t]; rfl) (by rw [t]; rfl),drift,t]
    have a : (rot x).re = cos (π*x/256) := rfl
    rw [a,show 1-cos (π*x/256)^2 = sin (π*x/256)^2 by linarith [sin_sq_add_cos_sq (π*x/256)]]
  have c : count (w ++ [g]) = count w + (if sense g = 1 then 1 else 2) := by
    simp [count]
  rw [peak,f,f,c,(splitLoss g p hp x).2.1]
  have b : 0 ≤ 4*sin (π*x/256)^2 := by positivity
  split_ifs <;> first | omega | exact max_eq_left b | exact max_eq_right b | exact max_self _

def window (A : Kernel) (w : ℕ → Word) (g : ℕ → Fin 64)
    (p : ℕ → Q) (k : ℕ → ℤ) :=
  avg A (fun j => peak (w j) (g j) (p j)
    (p j * rot (squareError j + 256*(k j:ℝ))))

theorem windowEq (A : Kernel) (w : ℕ → Word) (g : ℕ → Fin 64)
    (p : ℕ → Q) (hp : ∀ j ∈ A.support, normSq (p j) = 1) (k : ℕ → ℤ) :
    window A w g p k = picked A (fun _ => false) g p k := by
  unfold window picked avg
  apply Finset.sum_congr rfl
  intro j h
  dsimp only
  rw [pairMax _ _ _ (hp j h)]

theorem wordRH (P : ℕ → Prop) (A : ℕ → Kernel) (G K : ℝ) (hg : 0 ≤ G)
    (hk : 0 ≤ K) (h : cover P G)
    (s : ∀ᶠ n in atTop, P n → ∀ j ∈ (A n).support, |(j:ℝ)-n| ≤ K*log n^2)
    (w : ℕ → ℕ → Word) (g : ℕ → ℕ → Fin 64) (p : ℕ → ℕ → Q)
    (hp : ∀ n, ∀ j ∈ (A n).support, normSq (p n j) = 1) (k : ℕ → ℕ → ℤ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n →
      window (A n) (w n) (g n) (p n) (k n) ≤ (C*windowRate n)^2) ↔ RiemannHypothesis := by
  have eq (n : ℕ) := windowEq (A n) (w n) (g n) (p n) (hp n) (k n)
  simp only [eq]
  exact pickedRH P A G K hg hk h s (fun _ _ => false) g p hp k

#print axioms wordRH
#print axioms pairMax
end
end NativePrimeWord
