/- GID: D5/S3/Quantum/TensorNetworks/PeriodicMPS/Reflection/HardCoreAmbiguityDimension
   generality: I
   mirror-B: D5/B/S3/Quantum/TensorNetworks/PeriodicMPS/Reflection/HardCoreAmbiguityDimension
   mirror-E: none(waiver:static-algebraic-identifiability)
   anchors: [lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry.AnalyticFoldDimension,
     lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection.HardCoreCollisionLipschitz,
     lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPSUniformHardCoreRecovery]
   utility: none
   digest: A seven-dimensional ambiguity locus for adjacent pair observations. -/
import D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry.AnalyticFoldDimension
import D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection.HardCoreCollisionLipschitz
import D5.S3.Quantum.TensorNetworks.PeriodicMPSUniformHardCoreRecovery

/-! # Sharp local Hausdorff dimension of the hard-core ambiguity locus -/

set_option autoImplicit false

namespace D5.S3.Quantum.TensorNetworks.PeriodicMPSUniformHardCoreRecovery

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology ComplexConjugate Matrix.Norms.Elementwise
open PeriodicMPSAnalyticFold
open PeriodicMPSUniformHardCoreAnalyticChart
open PeriodicMPSUniformHardCoreLocalization
open PeriodicMPSUniformHardCoreFirstJet (Coord witness cores regularReadout component)
open PeriodicMPSUniformHardCoreFoldCurvature (nullSlope observation)
open PeriodicMPSUniformHardCoreAnalyticPartner (chart exists_opposite_curve)
open PeriodicMPSUniformHardCoreAnalyticSeparation
  (hasParityTaylor_of_fourth_order exists_certified_path_of_parity_taylor
    hasSeparatedPairs_of_matched_taylor)
open PeriodicMPSUniformHardCoreNormalizedJet (coordinates)
open PeriodicMPSProjectiveCoordinates (projector mass mass_pos outer)
open UniformMPSExpectedDimensionRefutation (traceWord)
open HardCoreConstructiveAmbiguity (MovingParameter exists_lipschitz_moving_axis_collision_family)

open private chartProjector exists_chart_localization observation_eq_of_marginal_eq
  eventually_nonzero_traceWord from
  D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSUniformHardCoreAnalyticChart
open private smooth_amplitude from
  D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSUniformHardCoreFoldCurvature
open private reference_eq_chart from D5.S3.Quantum.TensorNetworks.PeriodicMPSUniformHardCoreRecovery
open private verticalDeriv_neg from D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSAnalyticFold

/-- Actual periodic bond-two projectors with a distinct actual projector sharing the
literal adjacent two-site marginal. The chain length is `2 + m`. -/
def ambiguousProjectors (m : ℕ) : Set (StateMatrix m) :=
  {P ∈ actualProjectors m | ∃ Q ∈ actualProjectors m,
    Q ≠ P ∧ twoSiteObservation m Q = twoSiteObservation m P}

private theorem hasSeparatedPairs (r : ℕ) (hr : 3 ≤ r) : HasSeparatedPairs r := by
  have h := exists_opposite_curve (r + 4) (by omega)
  simp only [Nat.add_sub_cancel] at h
  obtain ⟨w, _, _, _, _, _, _, _, _, hEq, _, ht⟩ := h
  have hpair : ∀ᶠ ε in 𝓝 (0 : ℝ),
      regularReadout r (chart ε (w ε)) =
        regularReadout r (coordinates (r + 4) PeriodicMPSUniformHardCoreJetElimination.original ε) ∧
      component false r 3 (chart ε (w ε)) =
        component false r 3
          (coordinates (r + 4) PeriodicMPSUniformHardCoreJetElimination.original ε) := by
    simpa only [← reference_eq_chart] using hEq
  obtain ⟨x, hx, hjet⟩ := exists_certified_path_of_parity_taylor r hr
    (hasParityTaylor_of_fourth_order ht) rfl (hpair.mono fun _ he => he.1)
  exact hasSeparatedPairs_of_matched_taylor r hr x _ hx hjet hpair

private theorem differentiableAt_chartProjector (r : ℕ) {x : Coord}
    (hx : traceWord 2 2 (2 + (r + 2)) (cores x) ≠ 0) :
    DifferentiableAt ℝ (chartProjector r) x := by
  let A (y : Coord) := traceWord 2 2 (2 + (r + 2)) (cores y)
  have hA (i : PeriodicMPSParentIntersection.Word (2 + (r + 2))) :
      ContDiff ℝ 1 (fun y => A y i) := smooth_amplitude 1 i
  have hm : ContDiff ℝ 1 (fun y => mass (A y)) := by
    unfold mass
    apply ContDiff.sum
    intro i _
    simp only [Complex.normSq_apply]
    have hr := Complex.reCLM.contDiff.comp (hA i)
    have hi := Complex.imCLM.contDiff.comp (hA i)
    exact (hr.mul hr).add (hi.mul hi)
  apply ContDiffAt.differentiableAt _ (by simp : (1 : WithTop ℕ∞) ≠ 0)
  change ContDiffAt ℝ 1 (fun y => (mass (A y))⁻¹ • outer (A y)) x
  apply (hm.contDiffAt.inv (mass_pos _ hx).ne').smul
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    ((hA i).mul (Complex.conjCLE.contDiff.comp (hA j))).contDiffAt

/-- There is an open neighborhood of the hard-core witness in which the actual ambiguity
locus has Hausdorff dimension at most seven in the entrywise supremum norm. -/
theorem exists_open_dimH_ambiguousProjectors_le_seven (r : ℕ) (hr : 3 ≤ r) :
    ∃ W : Set (StateMatrix (r + 2)), IsOpen W ∧ witnessProjector (r + 2) ∈ W ∧
      dimH (W ∩ ambiguousProjectors (r + 2)) ≤ 7 := by
  obtain ⟨e, he, hw, hi, hh, hj, hh₁, _, hh₂, _⟩ := exists_analytic_chart r hr
  have ht : foldBase r ∈ e.target := by simpa [he] using e.map_source hw
  have hiw : e.symm (foldBase r) = witness := by
    simpa [← straighten_witness, ← he] using e.left_inv hw
  have hnonzero : ∀ᶠ y in 𝓝 (foldBase r),
      traceWord 2 2 (2 + (r + 2)) (cores (e.symm y)) ≠ 0 := by
    exact (hi.continuousAt.tendsto.trans (le_of_eq (congrArg nhds hiw)))
      (eventually_nonzero_traceWord r hr)
  have hnear : ∀ᶠ y in 𝓝 (foldBase r), y ∈ e.target := e.open_target.mem_nhds ht
  obtain ⟨C, hC⟩ := exists_foldChart_pos hh.neg
    (by rw [verticalDeriv_neg, Pi.neg_apply, hh₁, neg_zero])
    (by rw [verticalDeriv_neg, verticalDeriv_neg, Pi.neg_apply]; exact neg_pos.mpr hh₂)
    (hnear.and
      (hi.eventually_analyticAt.and (hj.eventually_analyticAt.and hnonzero)))
  have hstrip {y : Regular × ℝ} (hy : y ∈ C.source) :=
    hC (show y ∈ C.U ×ˢ Icc C.left C.right from ⟨hy.1.1, Ioo_subset_Icc_self hy.1.2⟩)
  have htarget : C.source ⊆ e.target := fun _ hy => (hstrip hy).1
  let U := e.symm '' C.source
  have hUo : IsOpen U := e.symm.isOpen_image_of_subset_source C.open_source htarget
  have hUw : witness ∈ U := ⟨foldBase r, C.mem_source, hiw⟩
  have hread {y : Regular × ℝ} (hy : y ∈ C.source) :
      observation r (e.symm y) = (y.1, coherence r e y, forbidden r e y) := by
    have h := e.right_inv (htarget hy)
    rw [he] at h
    have hregular := congrArg Prod.fst h
    exact Prod.ext hregular rfl
  have hpair :
      ∃ x ∈ C.source, ∃ z ∈ C.source,
        (x.1, (-coherence r e) x) = (z.1, (-coherence r e) z) ∧
          forbidden r e x ≠ forbidden r e z := by
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, hz, rfl⟩, hpair, hne⟩ :=
      hasSeparatedPairs r hr U (hUo.mem_nhds hUw)
    have h := congrArg (fun p : Regular × ℝ => (p.1, -p.2)) hpair
    have hx' := congrArg Prod.fst (hread hx)
    have hz' := congrArg Prod.fst (hread hz)
    change regularReadout r (e.symm x) = x.1 at hx'
    change regularReadout r (e.symm z) = z.1 at hz'
    rw [hx', hz'] at h
    exact ⟨x, hx, z, hz, h, hne⟩
  let P := chartProjector r ∘ e.symm
  have hP : DifferentiableOn ℝ P C.source := fun y hy =>
    ((differentiableAt_chartProjector r (hstrip hy).2.2.2).comp y
      (hstrip hy).2.1.differentiableAt).differentiableWithinAt
  have hdim := C.dimH_image_ambiguous_le (fun y hy => (hstrip hy).2.2.1) hP hpair
  have hrank : finrank ℝ Regular = 7 := by
    simp [Regular, finrank_prod]
  obtain ⟨V, hVo, hVw, hV⟩ := exists_chart_localization r hr (hUo.mem_nhds hUw)
  let F := twoSiteObservation (r + 2)
  refine ⟨F ⁻¹' V, hVo.preimage (continuous_twoSiteObservation _), ?_, ?_⟩
  · change twoSiteObservation (r + 2) (witnessProjector (r + 2)) ∈ V
    rw [witnessProjector, PeriodicMPSUniformHardCorePencilDecoder.witnessTensor,
      twoSiteObservation_traceWord]
    exact hVw
  · have hcover : (F ⁻¹' V ∩ ambiguousProjectors (r + 2)) ⊆
        P '' {x ∈ C.source | ∃ z ∈ C.source, z ≠ x ∧
          (z.1, (-coherence r e) z, forbidden r e z) =
            (x.1, (-coherence r e) x, forbidden r e x)} := by
      rintro p ⟨hpV, hp, q, hq, hqp, hobs⟩
      have hqV : F q ∈ V := hobs.symm ▸ hpV
      obtain ⟨_, ⟨x, hx, rfl⟩, hpx⟩ := hV p hp hpV
      obtain ⟨_, ⟨z, hz, rfl⟩, hqz⟩ := hV q hq hqV
      refine ⟨x, ⟨hx, z, hz, ?_, ?_⟩, hpx⟩
      · intro h
        exact hqp (hqz.symm.trans ((congrArg P h).trans hpx))
      · have ho := observation_eq_of_marginal_eq (r := r) (x := e.symm z) (z := e.symm x) (by
          simpa only [F, chartProjector, twoSiteObservation_traceWord] using
            (congrArg F hqz).trans (hobs.trans (congrArg F hpx).symm))
        rw [hread hz, hread hx] at ho
        exact congrArg (fun a : Regular × ℝ × ℝ => (a.1, -a.2.1, a.2.2)) ho
    exact (dimH_mono hcover).trans (by simpa only [hrank, Nat.cast_ofNat] using hdim)

/-- The local lower bound in every ambient neighborhood, using a Lipschitz decoder
from projectors in the entrywise supremum norm to the seven real parameters. -/
theorem seven_le_dimH_ambiguousProjectors (m : ℕ) (hm : 7 ≤ 2 + m)
    {W : Set (StateMatrix m)} (hW : W ∈ 𝓝 (witnessProjector m)) :
    7 ≤ dimH (W ∩ ambiguousProjectors m) := by
  have he : 2 + m - 2 = m := by omega
  obtain ⟨U, b, P, Q, recover, K, V, hUo, _, hb, _, _, hP, _, hPbase, _, _, hLip, hdata⟩ :=
    he ▸ exists_lipschitz_moving_axis_collision_family (2 + m) hm
  have hpre : P ⁻¹' W ∈ 𝓝 b := hP (hPbase.symm ▸ hW)
  obtain ⟨H, hH, hHo, hbH⟩ := mem_nhds_iff.mp hpre
  let T := U ∩ H
  have hTo : IsOpen T := hUo.inter hHo
  obtain ⟨p₀, hp₀H, hp₀U⟩ := mem_closure_iff_nhds.mp hb H (hHo.mem_nhds hbH)
  have hrank : finrank ℝ MovingParameter = 7 := by
    simp [MovingParameter, HardCoreConstructiveAmbiguity.Parameter, HardCoreConstructiveAmbiguity.Tilt,
      finrank_prod]
  have hT : dimH T = 7 := by
    rw [Real.dimH_of_mem_nhds (hTo.mem_nhds (show p₀ ∈ T from ⟨hp₀U, hp₀H⟩)), hrank]
    norm_num
  have hmaps : P '' T ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hdata p hp.1).1
  have hre : recover '' (P '' T) = T := by
    rw [image_image]
    refine (image_congr (f := recover ∘ P) (g := id) ?_).trans (image_id T)
    intro p hp
    obtain ⟨_, _, _, _, _, _, hrecover, _⟩ := hdata p hp.1
    exact hrecover
  have hsub : P '' T ⊆ W ∩ ambiguousProjectors m := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨_, _, hPact, hQact, hne, hobs, _, _⟩ := hdata p hp.1
    exact ⟨hH hp.2, hPact, Q p, hQact, hne.symm, hobs.symm⟩
  calc
    7 = dimH (recover '' (P '' T)) := by rw [hre, hT]
    _ ≤ dimH (P '' T) := (hLip.mono hmaps).dimH_image_le
    _ ≤ dimH (W ∩ ambiguousProjectors m) := dimH_mono hsub

/-- For every chain length at least seven, the ambiguity locus has Hausdorff dimension
exactly seven in every ambient witness neighborhood restricted to a sufficiently small
open neighborhood. Both targets and their competitors are actual periodic bond-two
projectors, and competitors range over the whole actual projector space. -/
theorem exists_open_dimH_ambiguousProjectors_eq_seven (m : ℕ) (hm : 7 ≤ 2 + m) :
    ∃ O : Set (StateMatrix m), IsOpen O ∧ witnessProjector m ∈ O ∧
      ∀ W ∈ 𝓝 (witnessProjector m), dimH ((W ∩ O) ∩ ambiguousProjectors m) = 7 := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℕ, 3 ≤ r ∧ m = r + 2 := ⟨m - 2, by omega, by omega⟩
  obtain ⟨O, hOo, hOw, hdim⟩ := exists_open_dimH_ambiguousProjectors_le_seven r hr
  refine ⟨O, hOo, hOw, fun W hW => le_antisymm ?_ ?_⟩
  · exact (dimH_mono (fun _ h => ⟨h.1.2, h.2⟩ :
      (W ∩ O) ∩ ambiguousProjectors (r + 2) ⊆ O ∩ ambiguousProjectors (r + 2))).trans hdim
  · exact seven_le_dimH_ambiguousProjectors _ hm (inter_mem hW (hOo.mem_nhds hOw))

end D5.S3.Quantum.TensorNetworks.PeriodicMPSUniformHardCoreRecovery

#print axioms D5.S3.Quantum.TensorNetworks.PeriodicMPSUniformHardCoreRecovery.exists_open_dimH_ambiguousProjectors_le_seven
#print axioms D5.S3.Quantum.TensorNetworks.PeriodicMPSUniformHardCoreRecovery.seven_le_dimH_ambiguousProjectors
#print axioms D5.S3.Quantum.TensorNetworks.PeriodicMPSUniformHardCoreRecovery.exists_open_dimH_ambiguousProjectors_eq_seven
