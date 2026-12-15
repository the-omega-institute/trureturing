import NativeSlotRigidity
namespace NativeSlotTracking
open Real Filter NativeSlotWave NativeSlotHeightLaw NativeSlotPrimeSeries
open NativeSlotProfileLimit NativeSlotPrimeArc NativeSlotAllAngles NativeSlotCycle
open scoped Topology
noncomputable section

def error (h T y : ℕ → ℝ) (n : ℕ) :=
  (full (y n) (h n)-finite (y n) (h n) (T n))/h n

variable (rh : RiemannHypothesis) (h T y : ℕ → ℝ) (d : ℝ)
    (p : 0 < d) (b : ∀ n, 0 < h n) (c : ∀ n, 0 < y n) (ht : Tendsto T atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d))
    (hy : Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0))
include rh p b c ht hh hy

theorem tracking :
    Tendsto (fun n => error h T y n - profile (y n*T n)/(9*d)) atTop (𝓝 0) := by
  let x (n : ℕ) := y n*T n
  let f (n : ℕ) := error h T y n - profile (x n)/(9*d)
  change Tendsto f atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra bad
  have fr : ∃ᶠ n in atTop, ε ≤ dist (f n) 0 := by
    intro v
    apply bad
    filter_upwards [v] with n hn
    exact lt_of_not_ge hn
  obtain ⟨φ,k,r⟩ := subseq_forall_of_frequently (x := fun n : ℕ => n)
    (p := fun n => ε ≤ dist (f n) 0) tendsto_id fr
  have deny (ψ : ℕ → ℕ) (l : Tendsto (f ∘ φ ∘ ψ) atTop (𝓝 0)) : False := by
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp l ε he).exists
    exact (r (ψ n)).not_gt hn
  by_cases v : Tendsto (x ∘ φ) atTop atTop
  · have t := NativeSlotPhaseEscape.window rh (T ∘ φ) (y ∘ φ) (h ∘ φ) d p
      (fun n => c (φ n)) (fun n => b (φ n)) (ht.comp k) (hy.comp k) (hh.comp k) v
    have w := t.sub ((NativeSlotDecay.limit.comp v).div_const (9*d))
    rw [zero_div,sub_zero] at w
    exact deny id w
  rw [tendsto_atTop] at v
  obtain ⟨R,hR⟩ := not_forall.mp v
  have low : ∀ᶠ n in atTop, 0 ≤ x (φ n) := by
    filter_upwards [(ht.comp k).eventually (eventually_gt_atTop 0)] with n hn
    exact (mul_pos (c _) hn).le
  have often : ∃ᶠ n in atTop, (x ∘ φ) n ∈ Set.Icc 0 R := by
    intro u
    apply hR
    filter_upwards [low,u] with n hn un
    exact le_of_not_ge (fun e => un ⟨hn,e⟩)
  obtain ⟨a,_,ψ,s,ha⟩ := isCompact_Icc.tendsto_subseq' often
  have l := k.comp s.tendsto_atTop
  have t := NativeSlotRigidity.direct rh (h ∘ φ ∘ ψ) (T ∘ φ ∘ ψ) (y ∘ φ ∘ ψ) d p
    (fun n => b _) (fun n => c _) (ht.comp l) (hh.comp l) (hy.comp l) a ha
  have w := t.sub ((NativeSlotProfileLimit.continuous.continuousAt.tendsto.comp ha).div_const (9*d))
  rw [sub_self] at w
  exact deny ψ w

theorem equivalent (g U z : ℕ → ℝ) (e : ℝ) (q : 0 < e)
    (bg : ∀ n, 0 < g n) (cz : ∀ n, 0 < z n) (hu : Tendsto U atTop atTop)
    (hg : Tendsto (fun n => g n*U n/log (U n)) atTop (𝓝 e))
    (hz : Tendsto (fun n => z n*U n/log (U n)) atTop (𝓝 0)) :
    Tendsto (fun n => error h T y n - error g U z n) atTop (𝓝 0) ↔
    Tendsto (fun n => profile (y n*T n)/(9*d) - profile (z n*U n)/(9*e)) atTop (𝓝 0) := by
  have r := (tracking rh h T y d p b c ht hh hy).sub (tracking rh g U z e q bg cz hu hg hz)
  rw [sub_zero] at r
  constructor
  · intro w
    have v := w.sub r
    rw [sub_zero] at v
    apply v.congr
    intro n
    ring
  intro w
  have v := w.add r
  rw [add_zero] at v
  apply v.congr
  intro n
  ring

#print axioms tracking
#print axioms equivalent
end
end NativeSlotTracking
