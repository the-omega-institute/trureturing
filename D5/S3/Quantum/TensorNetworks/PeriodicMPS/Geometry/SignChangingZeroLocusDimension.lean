/- GID: D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/SignChangingZeroLocusDimension
   generality: G
   mirror-B: D5/B/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/SignChangingZeroLocusDimension
   mirror-E: none(waiver:static-algebraic-identifiability)
   anchors: []
   utility: none
   digest: Translations of a sign-crossing segment bound the dimension of a zero set from below. -/
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff dimension of a sign-changing zero locus

Translated sign segments project their zeros onto a nonempty open region of a hyperplane.
On a preconnected open chart, the closures of the two sign regions meet when the zero locus
has empty interior, so a ball in the chart supplies the initial segment.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Topology

namespace SignChangingZeroLocus

private theorem exists_mem_closure_signs {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : X → ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    (hzero : interior {z | z ∈ s ∧ f z = 0} = ∅)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) (hneg : f x < 0) (hpos : 0 < f y) :
    (s ∩ (closure {z | z ∈ s ∧ f z < 0} ∩ closure {z | z ∈ s ∧ 0 < f z})).Nonempty := by
  let neg : Set X := {z | z ∈ s ∧ f z < 0}
  let pos : Set X := {z | z ∈ s ∧ 0 < f z}
  have hcover : s ⊆ closure neg ∪ closure pos := by
    intro z hz
    by_contra h
    have hsub : s \ (closure neg ∪ closure pos) ⊆ {w | w ∈ s ∧ f w = 0} := by
      rintro w ⟨hw, hw'⟩
      refine ⟨hw, le_antisymm ?_ ?_⟩
      · exact le_of_not_gt (fun hp => hw' (Or.inr (subset_closure (show w ∈ pos from ⟨hw, hp⟩))))
      · exact le_of_not_gt (fun hn => hw' (Or.inl (subset_closure (show w ∈ neg from ⟨hw, hn⟩))))
    have hopen : IsOpen (s \ (closure neg ∪ closure pos)) :=
      hs.sdiff (isClosed_closure.union isClosed_closure)
    have hz' := interior_maximal hsub hopen (show z ∈ s \ (closure neg ∪ closure pos) from ⟨hz, h⟩)
    rw [hzero] at hz'
    exact hz'
  exact isPreconnected_closed_iff.mp hc _ _ isClosed_closure isClosed_closure hcover
    ⟨x, hx, subset_closure (show x ∈ neg from ⟨hx, hneg⟩)⟩
    ⟨y, hy, subset_closure (show y ∈ pos from ⟨hy, hpos⟩)⟩

private theorem le_dimH_zero_of_convex_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {f : E → ℝ} (hs : IsOpen s) (hc : Convex ℝ s) (hf : ContinuousOn f s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hneg : f x < 0) (hpos : 0 < f y) :
    ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) ≤ dimH {z | z ∈ s ∧ f z = 0} := by
  have hdir : y - x ≠ 0 := sub_ne_zero.mpr fun h => hpos.not_gt (h ▸ hneg)
  let L := ℝ ∙ (y - x)
  let H := Lᗮ
  let P := H.orthogonalProjectionOnto
  have hkill : P (y - x) = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
      (Submodule.mem_span_singleton_self (y - x))
  have hdim : finrank ℝ H = finrank ℝ E - 1 := by
    have h := L.finrank_add_finrank_orthogonal
    rw [show finrank ℝ L = 1 from finrank_span_singleton hdir] at h
    change 1 + finrank ℝ H = finrank ℝ E at h
    omega
  -- The endpoints over a proposed projection q are translated by q - P x.
  let a (q : H) := x + (↑(q - P x) : E)
  let b (q : H) := y + (↑(q - P x) : E)
  let V : Set H := (a ⁻¹' (s ∩ f ⁻¹' Iio 0)) ∩ (b ⁻¹' (s ∩ f ⁻¹' Ioi 0))
  have htranslate : Continuous (fun q : H => (↑(q - P x) : E)) :=
    continuous_subtype_val.comp (continuous_id.sub continuous_const)
  have hV : IsOpen V :=
    ((hf.isOpen_inter_preimage hs isOpen_Iio).preimage (continuous_const.add htranslate)).inter
      ((hf.isOpen_inter_preimage hs isOpen_Ioi).preimage (continuous_const.add htranslate))
  have hVmem : P x ∈ V := by
    simpa [V, a, b] using And.intro (And.intro hx hneg) (And.intro hy hpos)
  have hproj : V ⊆ P '' {z | z ∈ s ∧ f z = 0} := by
    intro q hq
    rcases hq with ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩
    have hsub : b q - a q = y - x := by dsimp [a, b]; abel
    let g (t : ℝ) := AffineMap.lineMap (a q) (b q) t
    have hmaps : MapsTo g (Icc 0 1) s := fun _ ht => hc.lineMap_mem ha hb ht
    have hg : Continuous g := by
      simp only [g, AffineMap.lineMap_apply_module']
      fun_prop
    have hz : (0 : ℝ) ∈ Icc ((f ∘ g) 0) ((f ∘ g) 1) := by
      simpa [g] using And.intro (le_of_lt ha') (le_of_lt hb')
    obtain ⟨t, ht, htzero⟩ :=
      intermediate_value_Icc zero_le_one (hf.comp hg.continuousOn hmaps) hz
    refine ⟨g t, ⟨hmaps ht, htzero⟩, ?_⟩
    have hpa : P (a q) = q := by
      change P (x + (↑(q - P x) : E)) = q
      rw [map_add, H.orthogonalProjectionOnto_mem_subspace_eq_self]
      abel
    change P (AffineMap.lineMap (a q) (b q) t) = q
    rw [AffineMap.lineMap_apply_module', map_add, map_smul, hsub, hkill, smul_zero, zero_add, hpa]
  calc
    ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) = dimH V := by
      rw [Real.dimH_of_mem_nhds (hV.mem_nhds hVmem), hdim]
    _ ≤ dimH (P '' {z | z ∈ s ∧ f z = 0}) := dimH_mono hproj
    _ ≤ dimH {z | z ∈ s ∧ f z = 0} := dimH_orthogonalProjectionOnto_le H _

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Opposite signs on an open convex chart give a codimension-one lower bound for its zero locus. -/
theorem le_dimH_zero_of_convex {s : Set E} {f : E → ℝ}
    (hs : IsOpen s) (hc : Convex ℝ s) (hf : ContinuousOn f s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hneg : f x < 0) (hpos : 0 < f y) :
    ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) ≤ dimH {z | z ∈ s ∧ f z = 0} := by
  let e := toEuclidean (E := E)
  have hs' : IsOpen (e '' s) := e.toHomeomorph.isOpenMap s hs
  have hf' : ContinuousOn (f ∘ e.symm) (e '' s) :=
    hf.comp e.symm.continuous.continuousOn (by rintro _ ⟨w, hw, rfl⟩; simpa using hw)
  have hmain := le_dimH_zero_of_convex_inner hs'
    (hc.linear_image e.toLinearMap) hf' (mem_image_of_mem e hx) (mem_image_of_mem e hy)
    (show (f ∘ e.symm) (e x) < 0 by simpa using hneg)
    (show 0 < (f ∘ e.symm) (e y) by simpa using hpos)
  have himage : {z | z ∈ e '' s ∧ (f ∘ e.symm) z = 0} = e '' {z | z ∈ s ∧ f z = 0} := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      exact ⟨w, ⟨hw, by simpa using hz⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hz⟩, rfl⟩
      exact ⟨mem_image_of_mem e hw, by simpa using hz⟩
  rw [himage, e.dimH_image] at hmain
  simpa only [finrank_euclideanSpace_fin] using hmain

/-- A continuous scalar that takes both signs on a preconnected open chart has a zero locus of
Hausdorff dimension at least the chart dimension minus one if that locus has empty interior. -/
theorem le_dimH_zero {s : Set E} {f : E → ℝ}
    (hs : IsOpen s) (hc : IsPreconnected s) (hf : ContinuousOn f s)
    (hzero : interior {z | z ∈ s ∧ f z = 0} = ∅)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hneg : f x < 0) (hpos : 0 < f y) :
    ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) ≤ dimH {z | z ∈ s ∧ f z = 0} := by
  obtain ⟨p, hp, hpneg, hppos⟩ := exists_mem_closure_signs hs hc hzero hx hy hneg hpos
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hs p hp
  have hball : ball p r ∈ 𝓝 p := Metric.ball_mem_nhds p hr
  obtain ⟨a, hab, _, ha⟩ := mem_closure_iff_nhds.mp hpneg _ hball
  obtain ⟨b, hbb, _, hb⟩ := mem_closure_iff_nhds.mp hppos _ hball
  exact (le_dimH_zero_of_convex isOpen_ball (convex_ball p r) (hf.mono hrs) hab hbb ha hb).trans
    (dimH_mono fun _ ⟨hz, hfz⟩ => ⟨hrs hz, hfz⟩)

end NormedSpace

/-- Deleting a set of strictly smaller Hausdorff dimension preserves the dimension of a set. -/
theorem dimH_diff_eq {X : Type*} [EMetricSpace X] {s t : Set X}
    (ht : dimH t < dimH s) : dimH (s \ t) = dimH s := by
  refine le_antisymm (dimH_mono sdiff_subset) (le_of_not_gt fun h => ?_)
  have hle := dimH_mono (subset_sdiff_union s t)
  rw [dimH_union] at hle
  exact ((max_lt h ht).not_ge hle)

/-- The zero-locus bound survives excluding any set of dimension below the codimension-one
threshold, including an exceptional set where the zero does not produce a distinct partner. -/
theorem le_dimH_zero_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s t : Set E} {f : E → ℝ}
    (hs : IsOpen s) (hc : IsPreconnected s) (hf : ContinuousOn f s)
    (hzero : interior {z | z ∈ s ∧ f z = 0} = ∅)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hneg : f x < 0) (hpos : 0 < f y)
    (ht : dimH t < ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞)) :
    ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) ≤ dimH ({z | z ∈ s ∧ f z = 0} \ t) := by
  have h := le_dimH_zero hs hc hf hzero hx hy hneg hpos
  rwa [dimH_diff_eq (ht.trans_le h)]

end SignChangingZeroLocus
