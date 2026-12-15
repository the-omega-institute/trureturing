import NativeHopfRadius
import NativePrimeSchedule
namespace NativeHopfSchedule
open NativeHopfTrigram NativeHopfGlobal NativeHopfSign NativeHopfRadius
open NativePrimeSchedule NativeWords Filter
noncomputable section

abbrev Gates := Tri × Tri
def actual (σ : ℕ → (Fin 64 ≃ Gates)) (n : ℕ) :=
  σ (n/64) ⟨n%64,Nat.mod_lt _ (by decide)⟩

def observed (d : Data × Data) := (read (clean d.1),read (clean d.2))

theorem visits (σ : ℕ → (Fin 64 ≃ Gates)) (pick : ℕ → Gates) (n : ℕ) :
    actual σ n = pick (n/64) ↔
      selected (fun k => Equiv.swap ((σ k).symm (pick k)) 0) 0 n := by
  unfold actual selected hit
  rw [← Equiv.eq_symm_apply,Fin.ext_iff]
  simp only [Equiv.symm_swap,Equiv.swap_apply_right]
  constructor
  · intro e
    exact ⟨n/64,by omega⟩
  · rintro ⟨k,e⟩
    rw [show n/64 = k by omega]
    omega

theorem noisyRH (σ : ℕ → (Fin 64 ≃ Gates)) (pick : ℕ → Gates)
    (d : ℕ → Data × Data) (ε : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, ε n < 1/2 ∧
      near (ε n) (d n).1 (five (u (actual σ n).1)) ∧
      near (ε n) (d n).2 (five (u (actual σ n).2))) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, observed (d n) = pick (n/64) →
      |squareError n| ≤ C*windowRate n) ↔ RiemannHypothesis := by
  have a : ∀ᶠ n in atTop, observed (d n) = actual σ n := by
    filter_upwards [h] with n e
    exact Prod.ext (restore _ e.1 _ _ e.2.1) (restore _ e.1 _ _ e.2.2)
  rw [← scheduleRH (fun k => Equiv.swap ((σ k).symm (pick k)) 0) 0]
  constructor <;> rintro ⟨C,hC,t⟩ <;> refine ⟨C,hC,?_⟩ <;>
    filter_upwards [a,t] with n e b
  · rwa [e,visits σ pick n] at b
  · rwa [e,visits σ pick n]

#print axioms noisyRH
end
end NativeHopfSchedule
