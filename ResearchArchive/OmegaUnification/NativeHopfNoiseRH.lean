import NativeHopfBridge
namespace NativeHopfNoiseRH
open NativeWords NativeHopfCanonical NativeHopfBridge NativeHopfFinitePhase
open Filter Quaternion
open scoped Topology
noncomputable section

theorem addRate (f g : ℕ → ℝ) (hf : controlled f) (hg : controlled g) :
    controlled (f+g) := by
  obtain ⟨A,hA,u⟩ := hf
  obtain ⟨B,hB,v⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [u,v] with n a b
  rw [Pi.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add a b)

theorem negRate (f : ℕ → ℝ) (h : controlled f) : controlled (-f) := by
  simpa only [controlled,Pi.neg_apply,abs_neg] using h

theorem halfRate (f : ℕ → ℝ) (h : controlled (f+f)) : controlled f := by
  obtain ⟨A,hA,u⟩ := h
  refine ⟨A/2,by positivity,?_⟩
  filter_upwards [u] with n t
  rw [Pi.add_apply,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at t
  linarith

theorem splitRate (f e : ℕ → ℝ) :
    controlled (f+e) ∧ controlled (f-e) ↔ controlled f ∧ controlled e := by
  constructor
  · rintro ⟨p,q⟩
    have x := addRate _ _ p q
    have y := addRate _ _ p (negRate _ q)
    rw [show f+e+(f-e) = f+f by abel] at x
    rw [show f+e+ -(f-e) = e+e by abel] at y
    exact ⟨halfRate _ x,halfRate _ y⟩
  · rintro ⟨p,q⟩
    rw [sub_eq_add_neg]
    exact ⟨addRate _ _ p q,addRate _ _ p (negRate _ q)⟩

def source (S : Finset ℕ) := threeScale (observed S blockBase)

theorem paired (S : Finset ℕ) (d : ℕ) (a : ℕ → ℕ) (ha : ∀ᶠ n in atTop, 0 < a n)
    (b : ℕ → ℝ) (hb : matched d a b) (g : ℕ → Fin 64)
    (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    controlled (bridge d a (view (source S+e) b g p)) ∧
    controlled (bridge d a (view (source S-e) b g p)) ↔
    RiemannHypothesis ∧ controlled e := by
  obtain ⟨hf,rate⟩ := raw_rate (observed S blockBase) (primeCenter S) (limit S)
  have u : Tendsto (source S+e) atTop (𝓝 0) := by
    have t := hf.add he
    rw [add_zero] at t
    exact t
  have v : Tendsto (source S-e) atTop (𝓝 0) := by
    have t := hf.sub he
    rw [sub_zero] at t
    exact t
  have r : controlled (source S) ↔ RiemannHypothesis := rate.trans (speed S)
  rw [transfer d a ha _ b u hb g p hp,transfer d a ha _ b v hb g p hp,splitRate,r]

theorem robust (S : Finset ℕ) (d : ℕ) (a : ℕ → ℕ) (ha : ∀ᶠ n in atTop, 0 < a n)
    (b : ℕ → ℝ) (hb : matched d a b) (g : ℕ → Fin 64)
    (p : ℕ → Quaternion ℝ) (hp : ∀ n, normSq (p n) = 1)
    (e : ℕ → ℝ) (he : controlled e) :
    controlled (bridge d a (view (source S+e) b g p)) ↔ RiemannHypothesis := by
  obtain ⟨hf,rate⟩ := raw_rate (observed S blockBase) (primeCenter S) (limit S)
  have u : Tendsto (source S+e) atTop (𝓝 0) := by
    have t := hf.add (NativeHopfUnique.vanishes e he)
    rw [add_zero] at t
    exact t
  have r : controlled (source S) ↔ RiemannHypothesis := rate.trans (speed S)
  rw [transfer d a ha _ b u hb g p hp,← r]
  refine ⟨fun h => ?_,fun h => addRate _ _ h he⟩
  simpa using addRate _ _ h (negRate _ he)

#print axioms robust
#print axioms paired
end
end NativeHopfNoiseRH
