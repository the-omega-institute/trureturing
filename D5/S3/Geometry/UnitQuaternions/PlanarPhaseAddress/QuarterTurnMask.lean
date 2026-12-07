/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/QuarterTurnMask
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/QuarterTurnMask
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The uniform quarter-turn mask retains the three orbit masses, recovered from the normalized fourth complex moment. -/

import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability
import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Harmonics

open scoped BigOperators ComplexConjugate

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability

open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader

noncomputable section

def orbitRepresentative : Fin 3 → Phase := ![0,5,4]

def orbitExponent : Phase → Fin 4 := ![0,2,1,3,0,0,2,2,1,3]

private theorem node_by_orbit (p : Phase) :
    node p = Complex.I ^ (orbitExponent p).val * node (orbitRepresentative (phaseOrbit p)) := by
  fin_cases p <;> apply Complex.ext <;>
    norm_num [node,orbitRepresentative,orbitExponent,phaseOrbit,phaseCoordinates,pow_succ,
      Complex.mul_re,Complex.mul_im]

private theorem phase_power_reindex (k t : Fin 4) :
    Complex.I ^ (k+t).val = Complex.I ^ k.val * Complex.I ^ t.val := by
  change Complex.I ^ ((k.val+t.val)%4) = _
  rw [← pow_add]
  exact (Complex.I_pow_eq_pow_mod (k.val+t.val)).symm

def maskedExpectation (q : Phase → ℝ) (f : ℂ → ℝ) : ℝ :=
  ∑ p : Phase, q p * ((∑ k : Fin 4, f (Complex.I^k.val * node p))/4)

theorem masked_expectation_by_orbit (q : Phase → ℝ) (f : ℂ → ℝ) :
    maskedExpectation q f =
      ∑ c : Fin 3, collapse q c * ((∑ k : Fin 4, f (Complex.I^k.val * node (orbitRepresentative c)))/4) := by
  let mean (z : ℂ) := (∑ k : Fin 4, f (Complex.I^k.val * z))/4
  have mean_eq (p : Phase) : mean (node p) = mean (node (orbitRepresentative (phaseOrbit p))) := by
    dsimp [mean]
    conv_lhs => rw [node_by_orbit p]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight (orbitExponent p)) _ _ (fun k => by
      rw [Equiv.coe_addRight, phase_power_reindex, mul_assoc])
  change (∑ p : Phase, q p * mean (node p)) =
    ∑ c : Fin 3, (∑ p : Phase, (if phaseOrbit p = c then 1 else 0) * q p) * mean (node (orbitRepresentative c))
  conv_lhs =>
    arg 2
    ext p
    rw [mean_eq p]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [ite_mul, zero_mul, one_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

def fourthNode : Fin 3 → ℂ :=
  ![1,⟨-527/625,336/625⟩,⟨-527/625,-336/625⟩]

private theorem fourth_by_orbit (p : Phase) : node p ^ (4:ℤ) = fourthNode (phaseOrbit p) := by
  rw [show (4:ℤ) = (4:ℕ) by rfl, zpow_natCast]
  fin_cases p <;> apply Complex.ext <;>
    norm_num [node,fourthNode,phaseOrbit,phaseCoordinates,pow_succ,Complex.mul_re,Complex.mul_im]

theorem fourth_moment_is_class_moment (q : Phase → ℝ) :
    moment q 4 = ∑ c : Fin 3, (collapse q c : ℂ)*fourthNode c := by
  unfold moment
  simp_rw [fourth_by_orbit]
  have hc (c : Fin 3) : ((collapse q c : ℝ):ℂ) = ∑ p : Phase,
      ((if phaseOrbit p = c then 1 else 0 : ℝ):ℂ) * (q p : ℂ) := by
    change ((∑ p : Phase, (if phaseOrbit p = c then 1 else 0 : ℝ) * q p : ℝ) : ℂ) = _
    push_cast
    rfl
  simp_rw [hc, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))) (t := (Finset.univ : Finset Phase))]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul,
    zero_mul, one_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

theorem fourth_moment_inverts_orbits (q : Phase → ℝ) (h : ∑ p : Phase, q p = 1) :
    collapse q 0 = (625*(moment q 4).re+527)/1152 ∧
    collapse q 1-collapse q 2 = (625/336)*(moment q 4).im ∧
    collapse q 1+collapse q 2 = 1-collapse q 0 := by
  let u := collapse q
  have tot : u 0+u 1+u 2=1 := by
    have e := (collapse_total q).trans h
    simp [Fin.sum_univ_succ, u] at e ⊢
    linarith
  rw [fourth_moment_is_class_moment]
  simp [Fin.sum_univ_succ, fourthNode, Complex.mul_re, Complex.mul_im]
  change u 0 = _ ∧ u 1-u 2 = _ ∧ u 1+u 2=1-u 0
  exact ⟨by linarith,by ring,by linarith⟩

end
end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability
