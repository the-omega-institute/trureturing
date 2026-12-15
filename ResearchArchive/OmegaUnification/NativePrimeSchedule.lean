import NativePrimeSparse
namespace NativePrimeSchedule
open NativePrimeSparse NativeWords Real Filter
noncomputable section

def hit (σ : ℕ → Equiv.Perm (Fin 64)) (g : Fin 64) (k : ℕ) :=
  64*k + ((σ k).symm g).val

def selected (σ : ℕ → Equiv.Perm (Fin 64)) (g : Fin 64) (n : ℕ) :=
  ∃ k, n = hit σ g k

theorem gap (σ : ℕ → Equiv.Perm (Fin 64)) (g : Fin 64) (k : ℕ) :
    hit σ g k < hit σ g (k+1) ∧ hit σ g (k+1) ≤ hit σ g k + 127 := by
  unfold hit
  omega

theorem bracket (σ : ℕ → Equiv.Perm (Fin 64)) (g : Fin 64) (n : ℕ) (hn : 64 ≤ n) :
    ∃ k, hit σ g k ≤ n ∧ n ≤ hit σ g (k+1) := by
  by_cases h : hit σ g (n/64) ≤ n
  · refine ⟨n/64,h,?_⟩
    unfold hit
    omega
  · refine ⟨n/64-1,?_,?_⟩
    · unfold hit
      omega
    · rw [show n/64-1+1 = n/64 by omega]
      exact (not_le.mp h).le

theorem grid (σ : ℕ → Equiv.Perm (Fin 64)) (g : Fin 64) :
    mesh (selected σ g) 127 := by
  filter_upwards [eventually_ge_atTop 254,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1:ℝ))] with n hn l
  change 1 ≤ log n at l
  obtain ⟨k,a,b⟩ := bracket σ g n (by omega)
  have e := (gap σ g k).2
  refine ⟨_,_,⟨k,rfl⟩,⟨k+1,rfl⟩,by omega,a,b,by omega,?_⟩
  have u : (hit σ g (k+1):ℝ) ≤ hit σ g k + 127 := by exact_mod_cast e
  nlinarith

theorem scheduleRH (σ : ℕ → Equiv.Perm (Fin 64)) (g : Fin 64) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, selected σ g n →
      |squareError n| ≤ C*windowRate n) ↔ RiemannHypothesis :=
  sparse _ 127 (by norm_num) (grid σ g)

#print axioms gap
#print axioms grid
#print axioms scheduleRH
end
end NativePrimeSchedule
