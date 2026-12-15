import NativeHopfGapFusion
namespace NativeHopfGapNoise
open NativeHopfOrbit NativeHopfConsecutive NativeHopfLocalGap NativeHopfGapFusion
noncomputable section

def noisy (m j : ℕ) (x e u v : ℝ) :=
  (point (x+m*e+u),point (x+(m+j:ℝ)*e+v))

def err (m j : ℕ) (u v : ℝ) := (m+j:ℝ)*u - m*v

theorem pair (m j : ℕ) (x e u v : ℝ) :
    strip m j (noisy m j x e u v) = point (j*x+err m j u v) := by
  simp only [strip,noisy,neg,add,subTimes,err]
  congr 1
  ring

theorem residual (m l j k : ℕ) (x e r u v s t : ℝ) :
    fuse m l j k (noisy m j x e u v) (noisy l (j+k) x r s t) =
      point (k*x+(err l (j+k) s t - err m j u v)) := by
  rw [fuse,pair,pair,neg,add,Nat.cast_add]
  congr 1
  ring

def gain (m l j k : ℕ) : ℝ := 2*m+2*l+2*j+k

theorem bound (m j : ℕ) (u v ε : ℝ) (hu : |u| ≤ ε) (hv : |v| ≤ ε) :
    |err m j u v| ≤ (2*m+j:ℝ)*ε := by
  unfold err
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m+j:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (m:ℝ))]
  linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (m+j:ℝ)),
    mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (m:ℝ))]

theorem sharp (m l j k : ℕ) (ε : ℝ) (he : 0 ≤ ε) :
    IsGreatest {z : ℝ | ∃ u v s t : ℝ, |u| ≤ ε ∧ |v| ≤ ε ∧ |s| ≤ ε ∧ |t| ≤ ε ∧
      z = |err l (j+k) s t - err m j u v|} (gain m l j k*ε) := by
  constructor
  · refine ⟨-ε,ε,ε,-ε,?_,?_,?_,?_,?_⟩
    all_goals try simp [abs_of_nonneg he]
    have eq : err l (j+k) ε (-ε) - err m j (-ε) ε = gain m l j k*ε := by
      unfold err gain
      rw [Nat.cast_add]
      ring
    rw [eq,abs_of_nonneg (by unfold gain; positivity)]
  · rintro z ⟨u,v,s,t,hu,hv,hs,ht,rfl⟩
    apply (abs_sub _ _).trans
    have b := bound l (j+k) s t ε hs ht
    rw [Nat.cast_add] at b
    unfold gain
    linarith [bound m j u v ε hu hv]

#print axioms residual
#print axioms sharp
end
end NativeHopfGapNoise
