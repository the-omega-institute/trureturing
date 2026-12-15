import NativeSlotFiniteProbe
namespace NativeSlotRawProbe
open Filter NativeSlotHeightLaw NativeSlotFiniteProbe NativeSlotEighteen
open NativeSlotIsolatedHit NativeSlotIntegerGain NativeSlotDecoder
open scoped Topology
noncomputable section

def raw (t c : ℝ) (u v : Vec) : Vec := fun i => (u i + v i - 2*c)/t

theorem identity (y h t : ℝ) (i : Fin 18) :
    probe y h t i = (traceAt y h i t + traceAt y h i (-t) - 2*full y h)/t := by
  simp only [probe,slope_def_field,sub_zero,show traceAt y h i 0 = full y h by simp [traceAt]]
  ring

theorem bound (y h t c e : ℝ) (u v : Vec) (p : 0 < t) (q : 0 ≤ e)
    (a : |c-full y h| ≤ e) (b : ∀ i, |u i-traceAt y h i t| ≤ e)
    (d : ∀ i, |v i-traceAt y h i (-t)| ≤ e) :
    ‖raw t c u v - probe y h t‖ ≤ 4*e/t := by
  rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4*e/t)]
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,identity]
  unfold raw
  rw [← sub_div,abs_div,abs_of_pos p,div_le_div_iff_of_pos_right p,abs_le]
  constructor <;> linarith [abs_le.mp a,abs_le.mp (b i),abs_le.mp (d i)]

theorem sharp (y h t e : ℝ) (p : 0 < t) (q : 0 ≤ e) :
    ∃ (c : ℝ) (u v : Vec), |c-full y h| ≤ e ∧
      (∀ i, |u i-traceAt y h i t| ≤ e) ∧ (∀ i, |v i-traceAt y h i (-t)| ≤ e) ∧
      ‖raw t c u v - probe y h t‖ = 4*e/t := by
  let c := full y h-e
  let u : Vec := fun i => traceAt y h i t+e
  let v : Vec := fun i => traceAt y h i (-t)+e
  have a : |c-full y h| ≤ e := by unfold c; rw [abs_le]; constructor <;> linarith
  have b : ∀ i, |u i-traceAt y h i t| ≤ e := by simp [u,abs_of_nonneg q]
  have d : ∀ i, |v i-traceAt y h i (-t)| ≤ e := by simp [v,abs_of_nonneg q]
  refine ⟨c,u,v,a,b,d,le_antisymm (bound y h t c e u v p q a b d) ?_⟩
  apply le_trans _ (norm_le_pi_norm (raw t c u v - probe y h t) 0)
  rw [Pi.sub_apply,Real.norm_eq_abs,identity]
  apply le_trans _ (le_abs_self _)
  unfold raw u v c
  exact le_of_eq (by ring)

theorem recover (rh : RiemannHypothesis) (B y h r : ℝ) (p : 0 < B)
    (w : Valid B y h) (q : 0 ≤ r) (m : 4*r < level B/72) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (c : ℝ) (u v : Vec), |c-full y h| ≤ r*t →
      (∀ i, |u i-traceAt y h i t| ≤ r*t) → (∀ i, |v i-traceAt y h i (-t)| ≤ r*t) →
      ∀ k, rule B (raw t c u v) k ↔ Hit y h k := by
  filter_upwards [NativeSlotFiniteProbe.finite rh B y h (4*r) p w m,self_mem_nhdsWithin]
    with t ht pt
  change 0 < t at pt
  intro c u v a b d
  apply ht
  have l := bound y h t c (r*t) u v pt (by positivity) a b d
  rwa [← mul_assoc,mul_div_cancel_right₀ _ pt.ne'] at l

#print axioms bound
#print axioms sharp
#print axioms recover
end
end NativeSlotRawProbe
