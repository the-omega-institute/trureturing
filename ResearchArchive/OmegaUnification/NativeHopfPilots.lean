import NativeHopfCrossGate
namespace NativeHopfPilots
open NativeWords NativeHopfOriented NativeHopfChord NativeHopfFullArc
open NativeHopfRectangleRH Filter Real Quaternion
noncomputable section
local notation "Q" => Quaternion ℝ

def sample (u v : Q) := 1 - normSq (u-v)/2

theorem projection (g : Fin 64) (x y : ℝ) :
    sample (output g x) (output g y) = cos (π*(x-y)/128) := by
  rw [sample,squared,show π*(x-y)/128 = 2*(π*(x-y)/256) by ring,cos_two_mul']
  linarith [sin_sq_add_cos_sq (π*(x-y)/256)]

theorem zero (g : Fin 64) (x : ℝ) :
    sample (output g x) (output g 0) = NativeHopfFullArc.inner g (output g x) := by
  rw [projection,sub_zero,cosine]

theorem quarter (g : Fin 64) (x : ℝ) :
    sample (output g x) (output g 64) = area g (output g x) := by
  rw [projection,oriented,show π*(x-64)/128 = π*x/128 - π/2 by ring,cos_sub,
    cos_pi_div_two,sin_pi_div_two]
  ring

def compareSignals (u p q v r s : Q) :=
  √((sample u q - sample v s)^2 + (sample u p - sample v r)^2)

theorem calibrated (g h : Fin 64) (x y : ℝ) :
    compareSignals (output g x) (output g 0) (output g 64)
      (output h y) (output h 0) (output h 64) =
      NativeHopfCrossGate.distance g h (output g x) (output h y) := by
  rw [compareSignals,quarter,quarter,zero,zero,NativeHopfCrossGate.distance]

theorem criterion (S : Finset ℕ) (a b : ℕ → ℕ) (hb : ∀ᶠ n in atTop, 0 < b n)
    (g h : ℕ → Fin 64) (k l : ℕ → ℤ) :
    RiemannHypothesis ↔ controlled (fun n => compareSignals
      (output (g n) (obs S n (a n+1) (b n)+256*k n)) (output (g n) 0) (output (g n) 64)
      (output (h n) (obs S (2*n) (a n) (b n)+256*l n)) (output (h n) 0) (output (h n) 64)) := by
  simp only [calibrated]
  exact NativeHopfCrossGate.criterion S a b hb g h k l

theorem ambiguity (g : Fin 64) :
    sample (output g 64) (output g 0) = sample (output g (-64)) (output g 0) ∧
    sample (output g 64) (output g 64) ≠ sample (output g (-64)) (output g 64) := by
  simp only [projection,sub_zero,sub_self,mul_zero,zero_div,cos_zero]
  constructor
  · rw [mul_neg,neg_div,cos_neg]
  · rw [show π*(-64-64)/128 = -π by ring,cos_neg,cos_pi]
    norm_num

#print axioms ambiguity
#print axioms calibrated
#print axioms criterion
end
end NativeHopfPilots
