import NativeHopfFinitePhase
namespace NativeHopfUnknownOrder
open NativeWords NativeHopfQuadrature NativeHopfArcMetric NativeHopfCanonical
open NativeHopfFinitePhase NativeHopfLogPhase Quaternion Filter
open scoped Topology
local notation "Q" => Quaternion ℝ
noncomputable section

def test (d : ℕ) (y : ℕ → ℝ × ℝ) :=
  controlled (fun n => arc ((turn^[d]) y n) (1,0))

theorem fixed (d : ℕ) (f b : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) (hb : phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) :
    test d (view f b g p) ↔ controlled f := by
  induction d generalizing f b with
  | zero =>
    have e : ∀ᶠ n in atTop, arc (view f b g p n) (1,0) = |f n| := by
      unfold phase at hb
      filter_upwards [hb,hf.abs.eventually (gt_mem_nhds
        (show |(0:ℝ)| < 128 by norm_num))] with n h t
      obtain ⟨k,hk⟩ := h
      change b n = 256*k at hk
      have origin : sample 0 1 0 = (1,0) := by simp [coordinates _ _ (map_one _)]
      rw [view,← origin,shortest _ _ _ _ (hp n) (map_one _),sub_zero,hk,
        circular_shift,circular_small _ t.le]
    simp only [test,Function.iterate_zero_apply]
    constructor
    · rintro ⟨C,hC,h⟩
      refine ⟨C,hC,?_⟩
      filter_upwards [h,e] with n i j
      rwa [j,abs_abs] at i
    · rintro ⟨C,hC,h⟩
      refine ⟨C,hC,?_⟩
      filter_upwards [h,e] with n i j
      rwa [j,abs_abs]
  | succ d ih =>
    have t := ih (delta2 f) (delta2 b) (delta_zero f hf)
      (by simpa only [phase,Function.iterate_succ_apply] using hb)
    unfold test at *
    simp only [Function.iterate_succ_apply,step _ _ _ _ hp]
    exact t.trans ⟨recover f hf,forward f⟩

theorem higher (b : ℕ → ℝ) (d : ℕ) (hb : phase d b) (m : ℕ) (hm : d ≤ m) :
    phase m b := by
  induction m, hm using Nat.le_induction with
  | base => exact hb
  | succ m _ ih =>
    unfold phase at *
    filter_upwards [ih,twice_top.eventually ih] with n i j
    obtain ⟨u,hu⟩ := i
    obtain ⟨v,hv⟩ := j
    refine ⟨u-v,?_⟩
    rw [Function.iterate_succ_apply',delta2,hu,hv]
    push_cast
    ring

theorem unknown (S : Finset ℕ) (b : ℕ → ℝ) (hb : ∃ d, phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) :
    (∀ᶠ m in atTop, test m (view (threeScale (observed S blockBase)) b g p)) ↔
      RiemannHypothesis := by
  obtain ⟨d,hd⟩ := hb
  obtain ⟨ht,hc⟩ := raw_rate (observed S blockBase) (primeCenter S) (limit S)
  have e (m : ℕ) (hm : d ≤ m) :=
    (fixed m _ b ht (higher b d hd m hm) g p hp).trans (hc.trans (speed S))
  constructor
  · intro h
    obtain ⟨m,t,u⟩ := (h.and (eventually_ge_atTop d)).exists
    exact (e m u).mp t
  · intro rh
    exact eventually_atTop.2 ⟨d,fun m hm => (e m hm).mpr rh⟩

#print axioms unknown
#print axioms fixed
end
end NativeHopfUnknownOrder
