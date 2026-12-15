import NativePrimeSamplingFactor
import NativePrimePowerRate
namespace NativePrimeObservableRH
open NativePrimeInvariant NativePrimeSignedOrder NativePrimeOrderNoise NativePrimeFactor
open NativePrimeSamplingFactor NativePrimePowerRate NativeWords Quaternion Filter Topology
local notation "Q" => Quaternion ℝ
noncomputable section

theorem tailRate {f g : ℕ → ℝ} (d : ℕ) (e : f =ᶠ[atTop] g) :
    rate f d ↔ rate g d := by
  constructor <;> rintro ⟨C,hC,h⟩ <;> refine ⟨C,hC,?_⟩
  · filter_upwards [h,e] with n a b
    rwa [← b]
  · filter_upwards [h,e] with n a b
    rwa [b]

theorem axisAnalytic (F : (Fin 5 → ℝ) → ℝ) (hf : AnalyticOnNhd ℝ F Set.univ) :
    AnalyticOnNhd ℝ (fun t => F (line t)) Set.univ := by
  intro t _
  have l : AnalyticAt ℝ line t := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i <;> simp [line] <;> fun_prop
  exact (hf _ (Set.mem_univ _)).comp l

def optimal (p : ℕ → Q) := ∀ᶠ n in atTop, fits (squareError n) (squareError n)
  |mid (squareError n) (squareError n)| (p n)

theorem observableRH (F : (Fin 5 → ℝ) → ℝ) (hf : AnalyticOnNhd ℝ F Set.univ)
    (hs : ∀ N : ℕ, ∃ i ≥ N, ∃ j ≥ N, constantAt F i j)
    (hn : ∃ q : Q, normSq q = 1 ∧ F (obs q) ≠ F (line 0)) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℕ → Q, optimal p →
      (rate (fun n => F (obs (p n))-F (line 0)) d ↔ RiemannHypothesis) := by
  have f := (sparse F hf).mp hs
  have a := axisAnalytic F hf
  have ne : ¬ ∀ᶠ t in 𝓝 (0:ℝ), F (line t) = F (line 0) := by
    intro h
    obtain ⟨q,u,v⟩ := hn
    apply v
    rw [f q u]
    have e : (fun t => F (line t)) =ᶠ[𝓝 (0:ℝ)] (fun _ => F (line 0)) := h
    exact congrFun (a.eq_of_eventuallyEq analyticOnNhd_const e) (tag q)
  obtain ⟨d,hd,b⟩ := analyticRate _ (a 0 (Set.mem_univ _)) ne
  refine ⟨d,hd,fun p hp => ?_⟩
  refine Iff.trans (tailRate d ?_) (b p hp)
  filter_upwards [hp] with n h
  rw [f _ h.1]

theorem constantRate (F : (Fin 5 → ℝ) → ℝ)
    (h : ∀ q : Q, normSq q = 1 → F (obs q) = F (line 0))
    (p : ℕ → Q) (hp : optimal p) (d : ℕ) :
    rate (fun n => F (obs (p n))-F (line 0)) d := by
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [hp] with n a
  rw [h _ a.1,sub_self,abs_zero]
  positivity

#print axioms constantRate
#print axioms observableRH
end
end NativePrimeObservableRH
