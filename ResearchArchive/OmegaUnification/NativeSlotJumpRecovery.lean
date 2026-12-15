import NativeSlotRotorJump
import NativeSlotFiveSharp
namespace NativeSlotJumpRecovery
open NativeSlotFrame NativeSlotLocalGap NativeSlotHeightLaw NativeSlotProjectedCorner
open NativeSlotDirectional NativeSlotIsolatedHit NativeSlotRotorJump
noncomputable section

theorem five (x : H) (y h a b ε : ℝ) (i : Fin 8) (s : Finset (Fin 8))
    (n : 5 ≤ s.card) (obs : ∀ j ∈ s,
      |read x (signal y h) i j - read x ⟨a,b,0,0⟩ i j| ≤ ε) :
    4 * dot x x * ((projected y h-a)^2+(scan y h 0-b)^2) ≤ 3*ε^2 := by
  simpa [signal] using NativeSlotFiveSharp.distance x (signal y h) ⟨a,b,0,0⟩ i s n ε obs

def probe : H := ⟨1/2,-1/2,-1/2,-1/2⟩
def channel (y h : ℝ) (j : Fin 8) := read probe (signal y h) 0 j

theorem pair (y h : ℝ) :
    dot probe probe = 1 ∧ channel y h 0 = 2*(projected y h - scan y h 0) ∧
    channel y h 1 = 2*(projected y h + scan y h 0) := by
  norm_num [channel,NativeSlotFrame.read,action,signal,probe,rot,sg,dot,mul,conjH]
  constructor <;> ring

theorem recover (rh : RiemannHypothesis) (y h : ℝ) (p : 0 < y) (q : 0 < h) :
    Jump (fun t => full t h) y ((channel y h 0 + channel y h 1)/4) ∧
    Jump (fun t => full y (h+t)) 0 ((channel y h 1 - channel y h 0)/4) := by
  obtain ⟨_,a,b⟩ := pair y h
  rw [a,b,show (2*(projected y h-scan y h 0)+2*(projected y h+scan y h 0))/4 =
    projected y h by ring, show (2*(projected y h+scan y h 0)-2*(projected y h-scan y h 0))/4 =
    scan y h 0 by ring]
  exact ⟨spectral rh y h p q.le,by simpa using measure rh y h 0 p q⟩

theorem detect (rh : RiemannHypothesis) (y h : ℝ) (p : 0 < y) (q : 0 < h) :
    channel y h 0 = 0 ∧ channel y h 1 = 0 ↔ ∀ k, ¬ Hit y h k := by
  obtain ⟨u,a,b⟩ := pair y h
  rw [← singleRow rh y h p q probe (by rw [u]; norm_num) 0,a,b]
  simp only [sq,row,u]
  simp only [signal,dot,mul_zero,add_zero]
  constructor
  · rintro ⟨r,t⟩
    rw [show projected y h = 0 by linarith, show scan y h 0 = 0 by linarith]
    norm_num
  intro r
  have z : projected y h = 0 := by nlinarith [sq_nonneg (scan y h 0)]
  rw [z] at r ⊢
  have w : scan y h 0 = 0 := by nlinarith
  rw [w]
  norm_num

theorem noise (y h u v ε : ℝ) (r : |channel y h 0-u| ≤ ε) (t : |channel y h 1-v| ≤ ε) :
    4*((projected y h-(u+v)/4)^2+(scan y h 0-(v-u)/4)^2) ≤ ε^2 := by
  have g (w : ℝ) (hw : |w| ≤ ε) : w^2 ≤ ε^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hw 2
  obtain ⟨_,a,b⟩ := pair y h
  rw [a] at r
  rw [b] at t
  linarith [g _ r,g _ t]

#print axioms five
#print axioms recover
#print axioms detect
#print axioms noise
end
end NativeSlotJumpRecovery
