import NativeHopfSingleOrder
namespace NativeHopfOrderWitness
open NativeWords NativeHopfQuadrature NativeHopfArcMetric NativeHopfCanonical NativeHopfNormal
open NativeHopfFinitePhase NativeHopfLogPhase NativeHopfUnknownOrder NativeHopfUnique Quaternion Filter
open scoped Topology
local notation "Q" => Quaternion ℝ
noncomputable section

theorem rigid (d : ℕ) (u b : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0))
    (hb : phase d b) (e : ∀ n, ∃ k : ℤ, u n = b n + 256*k) :
    ∀ᶠ n in atTop, u n = 0 := by
  induction d generalizing u b with
  | zero =>
    unfold phase at hb
    filter_upwards [hb,hu.abs.eventually (gt_mem_nhds
      (show |(0:ℝ)| < 128 by norm_num))] with n h t
    obtain ⟨k,hk⟩ := h
    change b n = 256*k at hk
    obtain ⟨j,hj⟩ := e n
    have a : u n = 0 + 256*((k+j:ℤ):ℝ) := by push_cast; linarith
    have z := circular_shift 0 (k+j)
    rw [← a,circular_small _ t.le,circular_small _ (by norm_num),abs_zero] at z
    exact abs_eq_zero.mp z
  | succ d ih =>
    apply flat u hu
    apply ih (delta2 u) (delta2 b) (delta_zero u hu)
    · simpa only [phase,Function.iterate_succ_apply] using hb
    intro n
    obtain ⟨j,hj⟩ := e n
    obtain ⟨k,hk⟩ := e (2*n)
    refine ⟨j-k,?_⟩
    unfold delta2
    push_cast
    linarith

theorem witness (m : ℕ) (f b : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0))
    (hb : ∃ d, phase d b) (g : ℕ → Fin 64) (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1)
    (h : test m (view f b g p)) : phase m b := by
  induction m generalizing f b with
  | zero =>
    obtain ⟨d,hd⟩ := hb
    have origin : sample 0 1 0 = (1,0) := by simp [coordinates _ _ (map_one _)]
    simp only [test,Function.iterate_zero_apply,view,← origin,
      shortest _ _ _ _ (hp _) (map_one _),sub_zero,nearest,controlled,abs_abs] at h
    let u := fun n => reduceArc (f n+b n) - f n
    have t := vanishes (fun n => reduceArc (f n+b n)) h
    have z : Tendsto u atTop (𝓝 0) := by simpa [u] using t.sub hf
    have e (n : ℕ) : ∃ k : ℤ, u n = b n + 256*k := by
      refine ⟨-branch (f n+b n),?_⟩
      unfold u reduceArc
      push_cast
      ring
    unfold phase
    filter_upwards [rigid d u b z hd e] with n hn
    obtain ⟨k,hk⟩ := e n
    refine ⟨-k,?_⟩
    simp only [Function.iterate_zero_apply,Int.cast_neg]
    linarith
  | succ m ih =>
    obtain ⟨d,hd⟩ := hb
    have t : phase d (delta2 b) := by
      simpa only [phase,Function.iterate_succ_apply] using higher b d hd (d+1) (by omega)
    unfold test at h
    rw [Function.iterate_succ_apply,step _ _ _ _ hp] at h
    simpa only [phase,Function.iterate_succ_apply] using
      ih _ _ (delta_zero f hf) ⟨d,t⟩ h

theorem exactOrder (S : Finset ℕ) (m : ℕ) (b : ℕ → ℝ) (hb : ∃ d, phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) :
    test m (view (threeScale (observed S blockBase)) b g p) ↔
      RiemannHypothesis ∧ phase m b := by
  obtain ⟨ht,hc⟩ := raw_rate (observed S blockBase) (primeCenter S) (limit S)
  constructor
  · intro h
    exact ⟨(NativeHopfSingleOrder.single S b hb g p hp).mp ⟨m,h⟩,
      witness m _ b ht hb g p hp h⟩
  · rintro ⟨rh,t⟩
    exact (fixed m _ b ht t g p hp).mpr (hc.mpr ((speed S).mpr rh))

theorem reconstructAt (S : Finset ℕ) (m : ℕ) (b : ℕ → ℝ) (hb : ∃ d, phase d b)
    (g : ℕ → Fin 64) (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1) :
    let y := view (threeScale (observed S blockBase)) b g p
    test m y → tail (tail (decode m y)) =ᶠ[atTop] remainder S := by
  intro y h
  obtain ⟨rh,t⟩ := (exactOrder S m b hb g p hp).mp h
  exact primeFinite S m b t g p hp rh

#print axioms exactOrder
#print axioms reconstructAt
#print axioms witness
end
end NativeHopfOrderWitness
