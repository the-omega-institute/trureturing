import NativeGrayFixed
import NativePrimeMeshRH
namespace NativeGrayMesh
open NativeGrayFixed NativePrimeGray NativePrimeSchedule NativePrimeMeshRH
open NativePrimeInvariant NativePrimeFactor NativePrimeSamplingFactor NativePrimeObservableRH
open NativePrimeSigned NativePrimeSignedOrder NativePrimeOrderNoise NativeWords NativeGainRH
open Omega.Fractran Quaternion Filter
noncomputable section

def integerStep (n : ℕ) : List Rule → Option ℕ
  | [] => none
  | r :: rs => if n*r.numerator % r.denominator = 0 then
      some (n*r.numerator / r.denominator) else integerStep n rs

theorem divergence : integerStep 1 table = some 3 ∧ run machine 1 1 = 2 := by
  rw [trajectory]
  decide

#print axioms divergence

def readAt (pick : ℕ → Fin 64) (n : ℕ) :=
  run machine n 1 = code (pick (n/64))

theorem adaptiveGrid (pick : ℕ → Fin 64) : NativePrimeSparse.mesh (readAt pick) 127 := by
  classical
  let σ := fun k => cycle.trans (Equiv.swap (pick k) 0)
  have e : readAt pick = selected σ 0 := by
    funext n
    apply propext
    unfold readAt selected hit
    rw [trajectory,state,uniqueCode.eq_iff,← Equiv.eq_symm_apply,Fin.ext_iff]
    have inv (k : ℕ) : (σ k).symm 0 = cycle.symm (pick k) := by
      change cycle.symm (Equiv.swap (pick k) 0 0) = _
      rw [Equiv.swap_apply_right]
    simp only [inv]
    change n%64 = (cycle.symm (pick (n/64))).val ↔
      ∃ k, n = 64*k + (cycle.symm (pick k)).val
    constructor
    · intro h
      exact ⟨n/64,by omega⟩
    · rintro ⟨k,h⟩
      rw [show n/64 = k by omega]
      omega
  rw [e]
  exact grid σ 0

theorem adaptiveRH (F : (Fin 5 → ℝ) → ℝ) (hf : AnalyticOnNhd ℝ F Set.univ)
    (hs : ∀ N : ℕ, ∃ i ≥ N, ∃ j ≥ N, constantAt F i j)
    (hn : ∃ q : Quaternion ℝ, normSq q = 1 ∧ F (obs q) ≠ F (line 0)) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℕ → Quaternion ℝ, optimal p →
      ∀ pick : ℕ → Fin 64,
      (sampledRate (readAt pick) (fun n => F (obs (p n))-F (line 0)) d ↔
        RiemannHypothesis) := by
  obtain ⟨d,hd,h⟩ := NativePrimeMeshRH.observableRH F hf hs hn
  exact ⟨d,hd,fun p hp pick => h _ 127 (by norm_num) (adaptiveGrid pick) p hp⟩

#print axioms adaptiveGrid
#print axioms adaptiveRH
end
end NativeGrayMesh
