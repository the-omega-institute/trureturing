/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPhaseOrbit
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/CartesianPhaseOrbit
   mirror-E: none(waiver:symbolic-path-phase-orbit)
   anchors: []
   utility: none
   digest: The common positive-time phase closure of two path spectra is a product. -/

import D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianCyclotomicSeparation
import D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer

/-! Common positive times for a power-of-two path and an odd prime-square path. -/

open Set
open scoped BigOperators

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPhaseOrbit

open CartesianCyclotomicSeparation
open PrimePowerRelations (PathIndex frequency)
open PositiveOrbitTransfer (phaseOrbit foldedPhaseTorus closure_positive_phaseOrbit)
open D5.S3.Fourier.WeightedPhaseRelationLattice (closure_real_phase_orbit)

/-- The common strictly positive orbit is dense in the product of the left full
torus and the right folded torus on the signed even-mode frequencies. Each factor
is its own positive-time orbit closure. -/
theorem closure_positive_joint_phaseOrbit {a p : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    let leftOrbit (t : ℝ) (i : PositiveIndex (2 ^ a)) :=
      Circle.exp (positiveFrequency (2 ^ a) i * t)
    let rightOrbit := phaseOrbit (p ^ 2)
    let joint := closure ((fun t => (leftOrbit t, rightOrbit t)) '' Ioi 0)
    joint = closure (leftOrbit '' Ioi 0) ×ˢ closure (rightOrbit '' Ioi 0) ∧
      joint = (univ : Set (PositiveIndex (2 ^ a) → Circle)) ×ˢ foldedPhaseTorus (p ^ 2) p := by
  intro leftOrbit rightOrbit joint
  let L := PositiveIndex (2 ^ a)
  let R := PathIndex (p ^ 2)
  let left := positiveFrequency (2 ^ a)
  let right := frequency (p ^ 2)
  let γ : L ⊕ R → ℝ := Sum.elim left right
  let e : (L ⊕ R → Circle) ≃ₜ (L → Circle) × (R → Circle) :=
    Homeomorph.sumArrowHomeomorphProdArrow
  let rightKernel : Set (R → Circle) :=
    {w | ∀ d : R → ℤ, (∑ j, (d j : ℝ) * right j) = 0 → (∏ j, w j ^ d j) = 1}
  have hp2 : Odd (p ^ 2) := hpodd.pow
  have hsplit (k : L ⊕ R → ℤ) :
      (∑ j, (k j : ℝ) * γ j) = 0 ↔
        (∀ i, k (.inl i) = 0) ∧ (∑ j, (k (.inr j) : ℝ) * right j) = 0 := by
    rw [Fintype.sum_sum_type]
    exact mixed_integer_relation_iff hp2 (k ∘ Sum.inl) (k ∘ Sum.inr)
  have hleft : closure (leftOrbit '' Ioi 0) = univ := by
    have hc := closure_real_phase_orbit left
    change closure ((fun (t : ℝ) (i : L) => Circle.exp (left i * t)) '' Ioi 0) = univ
    rw [(hc.2 0).2, hc.1]
    refine eq_univ_of_forall fun z k hk => ?_
    let c : L ⊕ R → ℤ := Sum.elim k (fun _ => 0)
    have hrel : (∑ j, (c j : ℝ) * γ j) = 0 := by
      rw [Fintype.sum_sum_type]
      change (∑ i : L, (k i : ℝ) * left i) + (∑ j : R, ((0 : ℤ) : ℝ) * right j) = 0
      rw [Int.cast_zero]
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      exact hk
    have hzero : ∀ i, k i = 0 := ((hsplit c).mp hrel).1
    simp [hzero]
  have hright : closure (rightOrbit '' Ioi 0) = foldedPhaseTorus (p ^ 2) p := by
    simpa using closure_positive_phaseOrbit (e := 1) hp hpodd
  have hrightKernel : rightKernel = foldedPhaseTorus (p ^ 2) p := by
    have hr := closure_real_phase_orbit right
    have hc := (hr.2 0).2.trans hr.1
    change closure (phaseOrbit (p ^ 2) '' Ioi 0) = rightKernel at hc
    exact hc.symm.trans hright
  have hkernel : e '' {z | ∀ k : L ⊕ R → ℤ, (∑ j, (k j : ℝ) * γ j) = 0 →
        (∏ j, z j ^ k j) = 1} = (univ : Set (L → Circle)) ×ˢ rightKernel := by
    ext w
    rw [e.image_eq_preimage_symm]
    change (∀ k : L ⊕ R → ℤ, (∑ j, (k j : ℝ) * γ j) = 0 →
        (∏ j, e.symm w j ^ k j) = 1) ↔ w.1 ∈ univ ∧ w.2 ∈ rightKernel
    have hchar (k : L ⊕ R → ℤ) :
        (∏ j, e.symm w j ^ k j) =
          (∏ i, w.1 i ^ k (.inl i)) * (∏ j, w.2 j ^ k (.inr j)) :=
      Fintype.prod_sum_type _
    constructor
    · intro h
      refine ⟨mem_univ _, fun d hd => ?_⟩
      let k : L ⊕ R → ℤ := Sum.elim (fun _ => 0) d
      have hk := h k ((hsplit k).mpr ⟨fun _ => rfl, hd⟩)
      simpa [hchar, k] using hk
    · rintro ⟨_, hw⟩ k hk
      obtain ⟨hl, hr⟩ := (hsplit k).mp hk
      simpa only [hchar, hl, zpow_zero, Finset.prod_const_one, one_mul, Function.comp_apply] using
        hw (k ∘ Sum.inr) hr
  let orbit (t : ℝ) (j : L ⊕ R) := Circle.exp (γ j * t)
  have hsets : (fun t : ℝ => ((fun i : L => Circle.exp (left i * t)),
        phaseOrbit (p ^ 2) t)) '' Ioi 0 = e '' (orbit '' Ioi 0) := by
    rw [image_image]
    rfl
  have hproduct : joint = (univ : Set (L → Circle)) ×ˢ foldedPhaseTorus (p ^ 2) p := by
    change closure ((fun t => (leftOrbit t, rightOrbit t)) '' Ioi 0) = _
    rw [hsets, ← e.image_closure]
    have hclosure := closure_real_phase_orbit γ
    change e '' closure (orbit '' Ioi 0) = _
    rw [(hclosure.2 0).2, hclosure.1, hkernel, hrightKernel]
  exact ⟨by rw [hleft, hright, hproduct], hproduct⟩

end D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPhaseOrbit
