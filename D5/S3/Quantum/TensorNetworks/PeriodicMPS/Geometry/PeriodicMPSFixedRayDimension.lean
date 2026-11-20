/- GID: D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSFixedRayDimension
   generality: I
   mirror-B: D5/B/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSFixedRayDimension
   mirror-E: none(waiver:static-algebraic-identifiability)
   anchors: [lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry.SignChangingZeroLocusDimension, lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry.AntiunitaryFixedLocusDimension, lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPSAntiunitaryFiber]
   utility: none
   digest: A sign-changing marginal determinant forces a large collision set when the antiunitary fixed exceptions have lower dimension. -/
import D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry.AntiunitaryFixedLocusDimension
import D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry.SignChangingZeroLocusDimension
import D5.S3.Quantum.TensorNetworks.PeriodicMPSAntiunitaryFiber
import Mathlib.Analysis.Matrix.Normed

/-!
# Fixed rays and dimension of periodic MPS collisions

The chart cover hypothesis in this file is a geometric input about the actual projector locus.
The reflection and the production of a distinct actual partner use the literal adjacent marginal.
-/

set_option autoImplicit false

open Filter MeasureTheory Module Set
open scoped ENNReal Matrix Matrix.Norms.Elementwise Topology

namespace D5.S3.Quantum.TensorNetworks.PeriodicMPSFixedRayDimension

open InvolutionFixedLocus
open QubitBlochReflection (BlochVector krylovMatrix)
open PeriodicMPSUniformChirality (blochVector blochCorrelation)
open PeriodicMPSParentIntersection (TwoSiteSpanning)
open PeriodicMPSAntiunitaryFiber
  (Core reflectedCore collectiveReflection twoSiteSpanning_reflectedCore traceWord_reflectedCore
    traceWord_reflectedCore_ne_zero actual_reflection_fiber_of_det_zero)
open PeriodicMPSUniformHardCoreLocalization
  (StateMatrix actualProjectors twoSiteObservation twoSiteObservation_traceWord)
open PeriodicMPSProjectiveCoordinates (projector)
open UniformMPSExpectedDimensionRefutation (traceWord)

noncomputable section

/-- The actual projectors represented by a core whose length-two products span the bond algebra. -/
def spanningProjectors (m : ℕ) : Set (StateMatrix m) :=
  (fun A : Core => projector (traceWord 2 2 (2 + m) A)) ''
    {A | traceWord 2 2 (2 + m) A ≠ 0 ∧ TwoSiteSpanning A}

/-- Actual rays fixed by at least one collective reflection, parametrized by unit normals. -/
def reflectionFixedProjectors (m : ℕ) : Set (StateMatrix m) :=
  {P | ∃ (A : Core) (v : BlochVector), v ⬝ᵥ v = 1 ∧ traceWord 2 2 (2 + m) A ≠ 0 ∧
    projector (traceWord 2 2 (2 + m) A) = P ∧
    projector (collectiveReflection v (traceWord 2 2 (2 + m) A)) = P}

/-- The determinant of the Bloch Krylov matrix of the literal adjacent marginal. -/
def observationDet (m : ℕ) (P : StateMatrix m) : ℝ :=
  (krylovMatrix (blochVector (twoSiteObservation m P))
    (blochCorrelation (twoSiteObservation m P))).det

/-- Actual states with a distinct partner in the same adjacent marginal fiber, with both
states admitting length-two spanning cores. -/
def spanningCollisionProjectors (m : ℕ) : Set (StateMatrix m) :=
  {P | P ∈ spanningProjectors m ∧ ∃ Q ∈ spanningProjectors m,
    Q ≠ P ∧ twoSiteObservation m Q = twoSiteObservation m P}

/-- Outside the fixed-ray exceptions, determinant zero produces a distinct spanning partner
at every total length `k + 4`. -/
theorem det_zero_diff_subset_collision (k : ℕ) {U : Set (StateMatrix (k + 2))}
    (hU : U ⊆ spanningProjectors (k + 2)) :
    {P ∈ U | observationDet (k + 2) P = 0} \ reflectionFixedProjectors (k + 2) ⊆
      spanningCollisionProjectors (k + 2) := by
  rintro P ⟨⟨hPU, hdet⟩, hnotfixed⟩
  rcases hU hPU with ⟨A, ⟨hA, hspan⟩, rfl⟩
  have hdet' := hdet
  rw [observationDet, twoSiteObservation_traceWord] at hdet'
  obtain ⟨v, hv, _, _, _, hobs, _⟩ := actual_reflection_fiber_of_det_zero A k hA hdet'
  refine ⟨⟨A, ⟨hA, hspan⟩, rfl⟩, _, ⟨reflectedCore v A, ⟨?_, ?_⟩, rfl⟩, ?_, ?_⟩
  · exact traceWord_reflectedCore_ne_zero v hv A _ hA
  · exact twoSiteSpanning_reflectedCore A hspan v hv
  · intro heq
    apply hnotfixed
    refine ⟨A, v, hv, hA, rfl, ?_⟩
    rw [← traceWord_reflectedCore]
    exact heq
  · exact hobs.trans (twoSiteObservation_traceWord A).symm

/-- A countable cover of the fixed-ray exceptions by two-real-parameter, four-complex-state
charts gives an ambient six-dimensional bound in the elementwise matrix metric. -/
theorem dimH_reflectionFixedProjectors_le_six (m : ℕ) {U : Set (StateMatrix m)}
    {ι : Type*} [Countable ι]
    {s : ι → Set ((Fin 2 → ℝ) × (Fin 4 → ℂ))}
    {J : ι → ((Fin 2 → ℝ) × (Fin 4 → ℂ)) → ((Fin 2 → ℝ) × (Fin 4 → ℂ))}
    {g : ι → ((Fin 2 → ℝ) × (Fin 4 → ℂ)) → StateMatrix m}
    (hcover : U ∩ reflectionFixedProjectors m ⊆ ⋃ i, g i '' s i)
    (hfixed : ∀ i, ∀ x ∈ s i, IsFixedPointOfAntilinearFamily (J i) x)
    (hLip : ∀ i, LocallyLipschitzOn (s i) (g i)) :
    dimH (U ∩ reflectionFixedProjectors m) ≤ 6 := by
  have h := dimH_le_of_fixed_incidence_cover hcover hfixed hLip
  simpa [Module.finrank_pi] using h

/-- The six-dimensional fixed-ray estimate and a seven-dimensional determinant zero locus
give a seven-dimensional family of actual adjacent-marginal collisions. -/
theorem seven_le_dimH_spanningCollisionProjectors (k : ℕ) {U : Set (StateMatrix (k + 2))}
    (hU : U ⊆ spanningProjectors (k + 2))
    (hzero : 7 ≤ dimH {P ∈ U | observationDet (k + 2) P = 0})
    (hfixed : dimH (U ∩ reflectionFixedProjectors (k + 2)) ≤ 6) :
    7 ≤ dimH (spanningCollisionProjectors (k + 2)) := by
  let Z := {P ∈ U | observationDet (k + 2) P = 0}
  let T := U ∩ reflectionFixedProjectors (k + 2)
  have hsub : Z \ T ⊆ spanningCollisionProjectors (k + 2) :=
    (show Z \ T ⊆ Z \ reflectionFixedProjectors (k + 2) from
      fun _ ⟨hP, hPT⟩ => ⟨hP, fun hfix => hPT ⟨hP.1, hfix⟩⟩).trans
      (det_zero_diff_subset_collision k hU)
  have hlt : dimH T < dimH Z :=
    (hfixed.trans_lt (show (6 : ℝ≥0∞) < 7 by norm_num)).trans_le hzero
  rw [← SignChangingZeroLocus.dimH_diff_eq hlt] at hzero
  exact hzero.trans (dimH_mono hsub)

/-- Opposite determinant signs and empty interior on one complex four-dimensional state chart
suffice for the lower bound. A locally Lipschitz inverse chart transports the zero-locus bound
to the ambient projector metric. -/
theorem seven_le_dimH_spanningCollisionProjectors_of_chart (k : ℕ)
    {U : Set (StateMatrix (k + 2))} {s : Set (Fin 4 → ℂ)}
    {g : (Fin 4 → ℂ) → StateMatrix (k + 2)} {inv : StateMatrix (k + 2) → (Fin 4 → ℂ)}
    (hU : U ⊆ spanningProjectors (k + 2)) (hgU : MapsTo g s U)
    (hinv : LeftInvOn inv g s) (hLip : LocallyLipschitzOn (g '' s) inv)
    (hs : IsOpen s) (hc : IsPreconnected s) (hf : ContinuousOn (observationDet (k + 2) ∘ g) s)
    (hzero : interior {z ∈ s | observationDet (k + 2) (g z) = 0} = ∅)
    {x y : Fin 4 → ℂ} (hx : x ∈ s) (hy : y ∈ s)
    (hneg : observationDet (k + 2) (g x) < 0) (hpos : 0 < observationDet (k + 2) (g y))
    (hfixed : dimH (U ∩ reflectionFixedProjectors (k + 2)) ≤ 6) :
    7 ≤ dimH (spanningCollisionProjectors (k + 2)) := by
  let Z := {z ∈ s | observationDet (k + 2) (g z) = 0}
  have hdim : finrank ℝ (Fin 4 → ℂ) = 8 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Fin 4 → ℂ), Complex.finrank_real_complex,
      Module.finrank_pi]
    decide
  have hlower := SignChangingZeroLocus.le_dimH_zero hs hc hf hzero hx hy hneg hpos
  have hZ : 7 ≤ dimH Z := by simpa [Z, hdim, Function.comp_def] using hlower
  have hsub : Z ⊆ s := fun _ hz => hz.1
  have hLipZ := hLip.mono (image_mono hsub)
  have hrew : inv '' (g '' Z) = Z := by
    rw [image_image]
    exact (image_congr fun z hz => hinv (hsub hz)).trans (image_id Z)
  have htransport := dimH_image_le_of_locally_lipschitzOn (fun _ hz => hLipZ hz)
  rw [hrew] at htransport
  have himage : g '' Z ⊆ {P ∈ U | observationDet (k + 2) P = 0} := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hgU hz.1, hz.2⟩
  exact seven_le_dimH_spanningCollisionProjectors k hU
    (hZ.trans (htransport.trans (dimH_mono himage))) hfixed

end

end D5.S3.Quantum.TensorNetworks.PeriodicMPSFixedRayDimension
