import NativeHopfArcMetric
namespace NativeHopfRelative
open NativeWords NativeHopfQuadrature NativeHopfArcMetric NativeHopfCanonical Quaternion Filter
open scoped Topology
local notation "Q" => Quaternion ℝ
noncomputable section

def trace (f : ℕ → ℝ) (a : ℝ) (k : ℕ → ℤ) (g : ℕ → Fin 64) (p : ℕ → Q) (n : ℕ) :=
  sample (g n) (p n) (f n + a + 256*k n)

theorem relative (f : ℕ → ℝ) (a : ℝ) (k : ℕ → ℤ) (g : ℕ → Fin 64)
    (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) (n m : ℕ) :
    arc (trace f a k g p n) (trace f a k g p m) = circular (f n-f m) := by
  rw [trace,trace,shortest _ _ _ _ (hp n) (hp m)]
  rw [← circular_shift (f n-f m) (k n-k m)]
  push_cast
  congr 1
  ring

theorem rate (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) (a : ℝ) (k : ℕ → ℤ)
    (g : ℕ → Fin 64) (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) :
    controlled (fun n => arc (trace f a k g p n) (trace f a k g p (2*n))) ↔ controlled f := by
  have e : ∀ᶠ n in atTop, arc (trace f a k g p n) (trace f a k g p (2*n)) =
      |delta2 f n| := by
    filter_upwards [(delta_zero f hf).abs.eventually
      (gt_mem_nhds (show |(0:ℝ)| < 128 by norm_num))] with n h
    rw [relative _ _ _ _ _ hp]
    exact circular_small _ h.le
  constructor
  · rintro ⟨C,hC,h⟩
    apply recover f hf
    refine ⟨C,hC,?_⟩
    filter_upwards [h,e] with n hn en
    rwa [en,abs_abs] at hn
  · intro h
    obtain ⟨C,hC,t⟩ := forward f h
    refine ⟨C,hC,?_⟩
    filter_upwards [t,e] with n hn en
    rwa [en,abs_abs]

theorem prime (S : Finset ℕ) (a : ℝ) (k : ℕ → ℤ) (g : ℕ → Fin 64)
    (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) :
    let y := trace (threeScale (observed S blockBase)) a k g p
    controlled (fun n => arc (y n) (y (2*n))) ↔ RiemannHypothesis := by
  obtain ⟨ht,hr⟩ := raw_rate (observed S blockBase) (primeCenter S) (limit S)
  exact (rate _ ht a k g p hp).trans (hr.trans (speed S))

#print axioms relative
#print axioms prime
end
end NativeHopfRelative
