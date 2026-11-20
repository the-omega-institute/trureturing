/- GID: D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/AnalyticZeroDimension
   generality: G
   mirror-B: D5/B/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/AnalyticZeroDimension
   mirror-E: none(waiver:static-algebraic-identifiability)
   anchors: []
   utility: none
   digest: Dimension of the zero set of a nonzero analytic function. -/
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Hausdorff dimension of scalar analytic zero sets -/

set_option autoImplicit false

open Filter MeasureTheory Module Set
open scoped ENNReal Topology

namespace AnalyticZeroLocus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem eventuallyEq_zero_of_iteratedFDeriv_eq_zero {f : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (hflat : ∀ n, iteratedFDeriv ℝ n f x = 0) :
    f =ᶠ[𝓝 x] 0 := by
  obtain ⟨p, r, hp⟩ := hf
  have hdiag (n : ℕ) (v : E) : p n (fun _ => v) = 0 := by
    have h := hp.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ => v)
    rw [hflat n] at h
    simp only [zero_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  filter_upwards [hp.eventually_hasSum_sub] with y hy
  simp only [hdiag] at hy
  exact hy.unique hasSum_zero

/-- A regular zero set has Hausdorff dimension at most the real ambient dimension minus one.
Only points included in the set need a nonzero strict derivative. -/
theorem dimH_le_of_regular_zeros [FiniteDimensional ℝ E] {f : E → ℝ} {s : Set E}
    (h : ∀ x ∈ s, f x = 0 ∧ ∃ D : E →L[ℝ] ℝ, D ≠ 0 ∧ HasStrictFDerivAt f D x) :
    dimH s ≤ ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
  let := FiniteDimensional.complete ℝ E
  by_contra! hdim
  obtain ⟨x, hx, hlarge⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hdim
  obtain ⟨hfx, D, hD, hf⟩ := h x hx
  have hD' : D.toLinearMap ≠ 0 := fun he => hD (ContinuousLinearMap.ext fun y =>
    LinearMap.congr_fun he y)
  have hsurj : D.range = ⊤ := Module.Dual.range_eq_top_of_ne_zero hD'
  have hrank : finrank ℝ D.ker = finrank ℝ E - 1 := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hD'
    omega
  let e := hf.implicitToOpenPartialHomeomorph f D hsurj
  let g := hf.implicitFunction f D hsurj (f x)
  obtain ⟨K, V, hV, hLip⟩ := (hf.to_implicitFunction hsurj).exists_lipschitzOnWith
  have he : (fun y => (e y).2) ⁻¹' V ∈ 𝓝 x := by
    have hc := (e.continuousAt (hf.mem_implicitToOpenPartialHomeomorph_source hsurj)).snd
    apply hc
    change V ∈ 𝓝 (e x).2
    rwa [show (e x).2 = 0 from congrArg Prod.snd (hf.implicitToOpenPartialHomeomorph_self hsurj)]
  have hid := hf.eq_implicitFunction hsurj
  let t : Set E := s ∩ ((fun y => (e y).2) ⁻¹' V ∩
    {y | hf.implicitFunction f D hsurj (f y) (e y).2 = y})
  have ht : t ∈ 𝓝[s] x := inter_mem_nhdsWithin s (inter_mem he hid)
  have hsub : t ⊆ g '' V := by
    rintro y ⟨hy, hyV, hyid⟩
    change hf.implicitFunction f D hsurj (f y) (e y).2 = y at hyid
    exact ⟨(e y).2, hyV, by simpa only [g, hfx, (h y hy).1] using hyid⟩
  have hle : dimH t ≤ ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := calc
    dimH t ≤ dimH (g '' V) := dimH_mono hsub
    _ ≤ dimH V := hLip.dimH_image_le
    _ ≤ dimH (univ : Set D.ker) := dimH_mono (subset_univ _)
    _ = ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by rw [Real.dimH_univ_eq_finrank, hrank]
  exact (hlarge t ht).not_ge hle

private theorem exists_regular_derivative_component [FiniteDimensional ℝ E]
    {f : E → ℝ} {U : Set E} (hf : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U)
    (hnonzero : ∃ z ∈ U, f z ≠ 0) {x : E} (hx : x ∈ U) (hfx : f x = 0)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) :
    ∃ (n : ℕ) (v : Fin n → Fin (finrank ℝ E)),
      iteratedFDeriv ℝ n f x (b ∘ v) = 0 ∧
        fderiv ℝ (fun y => iteratedFDeriv ℝ n f y (b ∘ v)) x ≠ 0 := by
  classical
  have hn : ∃ n, iteratedFDeriv ℝ n f x ≠ 0 := by
    by_contra! hflat
    obtain ⟨z, hz, hne⟩ := hnonzero
    exact hne (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hx
      (eventuallyEq_zero_of_iteratedFDeriv_eq_zero (hf x hx) hflat) hz)
  have hpos : Nat.find hn ≠ 0 := by
    intro he
    have hz := Nat.find_spec hn
    rw [he] at hz
    apply hz
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_zero, hfx, norm_zero]
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hnext : iteratedFDeriv ℝ (n + 1) f x ≠ 0 := by
    have hh : iteratedFDeriv ℝ (Nat.find hn) f x ≠ 0 := Nat.find_spec hn
    rwa [hn'] at hh
  have hprev : iteratedFDeriv ℝ n f x = 0 := by
    by_contra hne
    have hle := Nat.find_min' hn hne
    omega
  obtain ⟨v, hv⟩ : ∃ v : Fin (n + 1) → Fin (finrank ℝ E),
      iteratedFDeriv ℝ (n + 1) f x (b ∘ v) ≠ 0 := by
    by_contra! hall
    apply hnext
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Basis.ext_multilinear (fun _ => b)
    intro v
    rw [ContinuousMultilinearMap.toMultilinearMap_zero, zero_apply]
    exact hall v
  refine ⟨n, Fin.tail v, by simp [hprev], fun hd => hv ?_⟩
  have hdiff := ((hf.iteratedFDeriv n) x hx).differentiableAt
  rw [hdiff.iteratedFDeriv_succ_apply_left', show Fin.tail (b ∘ v) = b ∘ Fin.tail v from rfl,
    hd, zero_apply]

/-- In a finite-dimensional real normed space, the zero set on an open preconnected domain
of a real-analytic scalar with a nonzero value in the domain has Hausdorff dimension at most
the real ambient dimension minus one. The subtraction is in `ℕ`. -/
theorem dimH_zero_le [FiniteDimensional ℝ E] {f : E → ℝ} {U : Set E}
    (hUo : IsOpen U) (hU : IsPreconnected U) (hf : AnalyticOnNhd ℝ f U)
    (hnonzero : ∃ z ∈ U, f z ≠ 0) :
    dimH {x ∈ U | f x = 0} ≤ ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
  let b := finBasis ℝ E
  let ι := Σ n : ℕ, Fin n → Fin (finrank ℝ E)
  let component (i : ι) (x : E) := iteratedFDeriv ℝ i.1 f x (b ∘ i.2)
  let regular (i : ι) := {x ∈ U | component i x = 0 ∧ fderiv ℝ (component i) x ≠ 0}
  have hcover : {x ∈ U | f x = 0} ⊆ ⋃ i : ι, regular i := by
    rintro x ⟨hx, hfx⟩
    obtain ⟨n, v, hz, hd⟩ := exists_regular_derivative_component hf hU hnonzero hx hfx b
    exact mem_iUnion.mpr ⟨⟨n, v⟩, hx, hz, hd⟩
  apply (dimH_mono hcover).trans
  have : Countable ι := inferInstanceAs (Countable (Σ n : ℕ, Fin n → Fin (finrank ℝ E)))
  rw [dimH_iUnion]
  refine iSup_le fun i => dimH_le_of_regular_zeros (f := component i) ?_
  rintro x ⟨hx, hz, hd⟩
  have ha : AnalyticAt ℝ (component i) x :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i.1 => E) ℝ (b ∘ i.2)).analyticAt _).comp
      ((hf.iteratedFDeriv_of_isOpen hUo i.1) x hx)
  exact ⟨hz, _, hd, ha.hasStrictFDerivAt⟩

end AnalyticZeroLocus

#print axioms AnalyticZeroLocus.dimH_le_of_regular_zeros
#print axioms AnalyticZeroLocus.dimH_zero_le
