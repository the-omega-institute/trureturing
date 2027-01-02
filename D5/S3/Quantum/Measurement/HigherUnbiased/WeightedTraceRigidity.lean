/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/WeightedTraceRigidity
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/WeightedTraceRigidity
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Weighted Davenport trace inequality and exact finite perturbation rigidity. -/
import D5.S3.Quantum.Measurement.HigherUnbiased.WeightedModalInvariant

set_option autoImplicit false
open scoped BigOperators
open Matrix
noncomputable section

namespace D5.S3.Quantum.Measurement.HigherUnbiased.WeightedTraceRigidity
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedDavenportCore
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedModalInvariant

/-- Strictly positive linear tail of the quartic certifies a strict quaternion quadratic bound. -/
theorem weighted_quad_lt (a b c w u v z bound : ℝ) (hn : a^2+b^2+c^2=1)
    (hw : w ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0)
    (htail : 0 < 2*bound-traceT a b c w*weightSum u v z+traceK a b c w u v z)
    (q : Fin 4 → ℝ) (hq : q ⬝ᵥ q=1) :
    q ⬝ᵥ (davenport (weightedMidpoint a b c w u v z) *ᵥ q) < bound := by
  apply quadratic_lt_of_no_root _ (davenport_hermitian _) bound _ q hq
  intro lam hlam
  rw [weighted_davenport_quartic _ _ _ _ _ _ _ _ hn]
  have h1 : 0 < 2*lam-traceT a b c w*weightSum u v z+traceK a b c w u v z := by linarith
  have h2 : 0 < 16*w^2*(a*b*c)^2*weightProd u v z := by
    unfold weightProd
    positivity
  exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h2 h1))

theorem weighted_trace_inequality (a b c w u v z : ℝ) (hn : a^2+b^2+c^2=1)
    (hw : w ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0)
    (q : Fin 4 → ℝ) (hq : q ⬝ᵥ q=1)
    (ht : q ⬝ᵥ (davenport (weightedMidpoint a b c w u v z) *ᵥ q) =
      traceK a b c w u v z) :
    3*traceK a b c w u v z ≤ traceT a b c w*weightSum u v z := by
  by_contra! h
  have hlt := weighted_quad_lt a b c w u v z (traceK a b c w u v z) hn hw ha hb hc hu hv hz
    (by linarith) q hq
  linarith

theorem weighted_trace_equality_square (a b c w u v z : ℝ) (hn : a^2+b^2+c^2=1)
    (hw : w ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0)
    (q : Fin 4 → ℝ) (hq : q ⬝ᵥ q=1)
    (ht : q ⬝ᵥ (davenport (weightedMidpoint a b c w u v z) *ᵥ q) =
      traceK a b c w u v z)
    (heq : 3*traceK a b c w u v z = traceT a b c w*weightSum u v z) :
    (traceK a b c w u v z)^2 = traceA a b c w*weightPair u v z := by
  by_contra! hs
  have hlt := quadratic_lt_of_no_root (davenport (weightedMidpoint a b c w u v z))
    (davenport_hermitian _) (traceK a b c w u v z) (by
      intro lam hlam
      rw [weighted_davenport_quartic _ _ _ _ _ _ _ _ hn]
      rcases eq_or_lt_of_le hlam with he | hlt
      · rw [← he]
        have hz0 : 2*traceK a b c w u v z-traceT a b c w*weightSum u v z+
          traceK a b c w u v z=0 := by linarith
        rw [hz0,mul_zero,add_zero]
        exact pow_ne_zero _ (sub_ne_zero.mpr hs)
      · have h1 : 0 < 2*lam-traceT a b c w*weightSum u v z+traceK a b c w u v z := by linarith
        have h2 : 0 < 16*w^2*(a*b*c)^2*weightProd u v z := by unfold weightProd; positivity
        exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h2 h1))) q hq
  linarith

/-- Rational choice of a nonzero perturbation with strictly positive linear tail. -/
theorem exists_perturbation (B T : ℝ) (hne : 3*B ≠ T) :
    ∃ e : ℝ, -1 < e ∧ 0 < 2*e*(3*B-T)+e^2*(B-T) := by
  let d := 3*B-T
  let v := B-T
  let den := 1+d^2+v^2
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hp : 0 < den := by dsimp [den]; positivity
  refine ⟨d/den, ?_, ?_⟩
  · apply (lt_div_iff₀ hp).mpr
    dsimp [den]
    nlinarith [sq_nonneg (d+1/2), sq_nonneg v]
  · have hh : 0 < 2*den+v := by
      dsimp [den]
      nlinarith [sq_nonneg d,sq_nonneg (v+1/4)]
    have hz : 0 < d^2*(2*den+v)/den^2 := by positivity
    change 0 < 2*(d/den)*d+(d/den)^2*v
    convert hz using 1
    field_simp [ne_of_gt hp]

/-- Literal diagonal contribution to the trace from a fixed third quaternion rotation. -/
def traceContribution (a b c w u v z : ℝ) (q : Fin 4 → ℝ) (i : Fin 3) : ℝ :=
  (weightedMidpoint a b c w u v z * qRotation q) i i

theorem traceContribution_sum (a b c w u v z : ℝ) (q : Fin 4 → ℝ) :
    ∑ i, traceContribution a b c w u v z q i =
      q ⬝ᵥ (davenport (weightedMidpoint a b c w u v z) *ᵥ q) := by
  rw [davenport_quadratic]
  rfl

theorem perturb_trace_z (a b c w u v z e : ℝ) (q : Fin 4 → ℝ) :
    q ⬝ᵥ (davenport (weightedMidpoint a b c w u v ((1+e)*z)) *ᵥ q) =
      q ⬝ᵥ (davenport (weightedMidpoint a b c w u v z) *ᵥ q)+
        e*(traceContribution a b c w u v z q 1+traceContribution a b c w u v z q 2) := by
  rw [davenport_quadratic,davenport_quadratic]
  simp [Matrix.trace,Matrix.diag,traceContribution,weightedMidpoint,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem perturb_trace_v (a b c w u v z e : ℝ) (q : Fin 4 → ℝ) :
    q ⬝ᵥ (davenport (weightedMidpoint a b c w u ((1+e)*v) z) *ᵥ q) =
      q ⬝ᵥ (davenport (weightedMidpoint a b c w u v z) *ᵥ q)+
        e*(traceContribution a b c w u v z q 0+traceContribution a b c w u v z q 2) := by
  rw [davenport_quadratic,davenport_quadratic]
  simp [Matrix.trace,Matrix.diag,traceContribution,weightedMidpoint,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem perturb_trace_u (a b c w u v z e : ℝ) (q : Fin 4 → ℝ) :
    q ⬝ᵥ (davenport (weightedMidpoint a b c w ((1+e)*u) v z) *ᵥ q) =
      q ⬝ᵥ (davenport (weightedMidpoint a b c w u v z) *ᵥ q)+
        e*(traceContribution a b c w u v z q 0+traceContribution a b c w u v z q 1) := by
  rw [davenport_quadratic,davenport_quadratic]
  simp [Matrix.trace,Matrix.diag,traceContribution,weightedMidpoint,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

/-- The fixed-frame diagonal trace equations and literal spectral bound force uniform matching sums. -/
theorem weighted_trace_equality_rigid (a b c w u v z : ℝ) (hn : a^2+b^2+c^2=1)
    (hw : w ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0)
    (q : Fin 4 → ℝ) (hq : q ⬝ᵥ q=1)
    (ht : q ⬝ᵥ (davenport (weightedMidpoint a b c w u v z) *ᵥ q) =
      traceK a b c w u v z)
    (heq : 3*traceK a b c w u v z = traceT a b c w*weightSum u v z)
    (hd0 : traceContribution a b c w u v z q 0 = traceK a b c w u v z-2*z^2*traceB a b c w 0)
    (hd1 : traceContribution a b c w u v z q 1 = traceK a b c w u v z-2*v^2*traceB a b c w 1)
    (hd2 : traceContribution a b c w u v z q 2 = traceK a b c w u v z-2*u^2*traceB a b c w 2) :
    ∀ i : Fin 3, 3*traceB a b c w i = traceT a b c w := by
  have hsum := traceContribution_sum a b c w u v z q
  rw [ht, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at hsum
  change traceContribution a b c w u v z q 0 +
      (traceContribution a b c w u v z q 1 + traceContribution a b c w u v z q 2) =
      traceK a b c w u v z at hsum
  intro i
  fin_cases i
  · by_contra h
    obtain ⟨e,he,hplus⟩ := exists_perturbation (traceB a b c w 0) (traceT a b c w) h
    let bound := traceK a b c w u v z + 2*e*z^2*traceB a b c w 0
    have htrace : q ⬝ᵥ (davenport (weightedMidpoint a b c w u v ((1+e)*z)) *ᵥ q)=bound := by
      rw [perturb_trace_z,ht]
      dsimp [bound]
      linear_combination e*(hsum-hd0)
    have htail : 0 < 2*bound-traceT a b c w*weightSum u v ((1+e)*z)+traceK a b c w u v ((1+e)*z) := by
      have hp : 0 < z^2*(2*e*(3*traceB a b c w 0-traceT a b c w)+e^2*(traceB a b c w 0-traceT a b c w)) := by positivity
      convert hp using 1
      dsimp [bound]
      unfold weightSum traceK at heq ⊢
      linear_combination heq
    have hlt := weighted_quad_lt a b c w u v ((1+e)*z) bound hn hw ha hb hc hu hv
      (mul_ne_zero (by linarith) hz) htail q hq
    linarith
  · by_contra h
    obtain ⟨e,he,hplus⟩ := exists_perturbation (traceB a b c w 1) (traceT a b c w) h
    let bound := traceK a b c w u v z + 2*e*v^2*traceB a b c w 1
    have htrace : q ⬝ᵥ (davenport (weightedMidpoint a b c w u ((1+e)*v) z) *ᵥ q)=bound := by
      rw [perturb_trace_v,ht]
      dsimp [bound]
      linear_combination e*(hsum-hd1)
    have htail : 0 < 2*bound-traceT a b c w*weightSum u ((1+e)*v) z+traceK a b c w u ((1+e)*v) z := by
      have hp : 0 < v^2*(2*e*(3*traceB a b c w 1-traceT a b c w)+e^2*(traceB a b c w 1-traceT a b c w)) := by positivity
      convert hp using 1
      dsimp [bound]
      unfold weightSum traceK at heq ⊢
      linear_combination heq
    have hlt := weighted_quad_lt a b c w u ((1+e)*v) z bound hn hw ha hb hc hu
      (mul_ne_zero (by linarith) hv) hz htail q hq
    linarith
  · by_contra h
    obtain ⟨e,he,hplus⟩ := exists_perturbation (traceB a b c w 2) (traceT a b c w) h
    let bound := traceK a b c w u v z + 2*e*u^2*traceB a b c w 2
    have htrace : q ⬝ᵥ (davenport (weightedMidpoint a b c w ((1+e)*u) v z) *ᵥ q)=bound := by
      rw [perturb_trace_u,ht]
      dsimp [bound]
      linear_combination e*(hsum-hd2)
    have htail : 0 < 2*bound-traceT a b c w*weightSum ((1+e)*u) v z+traceK a b c w ((1+e)*u) v z := by
      have hp : 0 < u^2*(2*e*(3*traceB a b c w 2-traceT a b c w)+e^2*(traceB a b c w 2-traceT a b c w)) := by positivity
      convert hp using 1
      dsimp [bound]
      unfold weightSum traceK at heq ⊢
      linear_combination heq
    have hlt := weighted_quad_lt a b c w ((1+e)*u) v z bound hn hw ha hb hc
      (mul_ne_zero (by linarith) hu) hv hz htail q hq
    linarith

end D5.S3.Quantum.Measurement.HigherUnbiased.WeightedTraceRigidity
