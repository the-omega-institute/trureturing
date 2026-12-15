import NativeHopfNoiseRH
namespace NativeHopfProductRH
open NativeWords NativeHopfCanonical NativeHopfBridge NativeHopfFinitePhase
open NativeHopfNoiseRH NativeHopfQuadrature Real Filter Quaternion
open scoped Topology
noncomputable section

def product (x y : ℕ → ℝ × ℝ) (n : ℕ) :=
  ((x n).1*(y n).1 - (x n).2*(y n).2,
   (x n).2*(y n).1 + (x n).1*(y n).2)

theorem combine (f e r b c : ℕ → ℝ) (g h : ℕ → Fin 64)
    (p q : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1)
    (hq : ∀ n, normSq (q n) = 1) :
    product (view (f+e) b g p) (view (f-e+r) c h q) =
      view (f+f+r) (b+c) g p := by
  funext n
  simp only [product,view,coordinates _ _ (hp _),coordinates _ _ (hq _),
    ← cos_add,← sin_add,Pi.add_apply,Pi.sub_apply]
  congr 2 <;> ring

theorem productRH (S : Finset ℕ) (d : ℕ) (a : ℕ → ℕ)
    (ha : ∀ᶠ n in atTop, 0 < a n) (e r b c : ℕ → ℝ)
    (hr : controlled r) (hb : matched d a (b+c))
    (g h : ℕ → Fin 64) (p q : ℕ → Quaternion ℝ)
    (hp : ∀ n, normSq (p n) = 1) (hq : ∀ n, normSq (q n) = 1) :
    controlled (bridge d a (product (view (source S+e) b g p)
      (view (source S-e+r) c h q))) ↔ RiemannHypothesis := by
  obtain ⟨hf,rate⟩ := raw_rate (observed S blockBase) (primeCenter S) (limit S)
  have t : Tendsto (source S + source S + r) atTop (𝓝 0) := by
    have u := (hf.add hf).add (NativeHopfUnique.vanishes _ hr)
    rw [add_zero,add_zero] at u
    exact u
  have v : controlled (source S) ↔ RiemannHypothesis := rate.trans (speed S)
  rw [combine _ _ _ _ _ _ _ _ _ hp hq,transfer d a ha _ _ t hb g p hp,← v]
  constructor
  · intro s
    apply halfRate
    simpa using addRate _ _ s (negRate _ hr)
  · intro s
    exact addRate _ _ (addRate _ _ s s) hr

#print axioms combine
#print axioms productRH
end
end NativeHopfProductRH
