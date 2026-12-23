/- GID: D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compact invariant frame families give eventual SUNTF existence. -/

import D5.S3.QuantumBounds.Designs.StratifiedTightFrames.Connected
import D5.S3.QuantumBounds.Designs.StratifiedTightFrames.Orbit
import D5.S3.QuantumBounds.Designs.StratifiedTightFrames.RealExistence
import D5.S3.QuantumBounds.Designs.StratifiedTightFrames.Reduction
import D5.S3.Topology.EqualWeightDesign.Existence

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators InnerProductSpace Matrix

namespace D5.S3.QuantumBounds.Designs.StratifiedTightFrames

variable {D N : ℕ}

private theorem continuous_synthesis :
    Continuous (synthesis (D := D) (N := N)) :=
  continuous_pi fun k => continuous_pi fun i =>
    Continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin D => ℝ) k) (continuous_apply i)

section Moments

variable {𝕜 : Type} [RCLike 𝕜]

/-- A compact, path-connected, permutation-invariant family of synthesis matrices
supplies SUNTF layers in that family for every sufficiently large count. -/
theorem eventual_suntf_of_compact_invariant (hD : 0 < D) (hN : 1 < N)
    {K : Set (UNTF 𝕜 D N)} (hcompact : IsCompact K) (hpath : IsPathConnected K)
    (hperm : ∀ σ A, A ∈ K → permute σ A ∈ K) :
    ∃ R₀ : ℕ, 0 < R₀ ∧ ∀ R ≥ R₀,
      ∃ A : Fin R → UNTF 𝕜 D N, (∀ r, A r ∈ K) ∧ IsSUNTF (fun r => (A r).val) := by
  classical
  let Y := momentVector '' K
  have hY : IsPathConnected Y := hpath.image' continuous_momentVector.continuousOn
  have hbounded : Bornology.IsBounded Y := (hcompact.image continuous_momentVector).isBounded
  obtain ⟨s, hsY, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) Y).mp
      ((Submodule.fg_iff_finiteDimensional _).mpr inferInstance)
  have hpre (v : s) : ∃ A ∈ K, momentVector A = (v : EuclideanSpace ℝ (Labels N)) :=
    hsY v.property
  choose base hbase hmoment using hpre
  let orbit (v : s × Equiv.Perm (Fin N)) := momentVector (permute v.2 (base v.1))
  have horbit (v : s × Equiv.Perm (Fin N)) : orbit v ∈ Y :=
    ⟨_, hperm _ _ (hbase v.1), rfl⟩
  have hsum : ∑ v, orbit v = 0 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun v _ => sum_momentVector_orbit hD hN (base v)
  -- The identity permutation retains every generator from the finite spanning subset.
  have hspan' : Submodule.span ℝ (Set.range orbit) = Submodule.span ℝ Y := by
    apply le_antisymm
    · exact Submodule.span_mono (Set.range_subset_iff.mpr horbit)
    · rw [hspan]
      apply Submodule.span_mono
      intro v hv
      exact ⟨(⟨v, hv⟩, 1), by simp only [orbit, permute_one, hmoment]⟩
  let e := Fintype.equivFin (s × Equiv.Perm (Fin N))
  let y := orbit ∘ e.symm
  have hy : ∀ i, y i ∈ Y := fun i => horbit (e.symm i)
  have hysum : ∑ i, y i = 0 := by
    change (∑ i, orbit (e.symm i)) = 0
    rw [e.symm.sum_comp orbit]
    exact hsum
  have hyspan : Submodule.span ℝ (Set.range y) = Submodule.span ℝ Y := by
    rw [show Set.range y = Set.range orbit from e.symm.surjective.range_comp orbit, hspan']
  obtain ⟨R₀, hR₀⟩ := D5.S3.Topology.EqualWeightDesign.eventual_zero_sum hY hbounded y hy hysum hyspan
  refine ⟨max 1 R₀, by omega, fun R hR => ?_⟩
  obtain ⟨z, hz⟩ := hR₀ R (le_trans (le_max_right _ _) hR)
  have hframes (r : Fin R) : ∃ A ∈ K, momentVector A = (z r).val := (z r).property
  choose A hmem hA using hframes
  refine ⟨A, hmem, isSUNTF_of_sum_momentVector_eq_zero (by omega) A ?_⟩
  simpa only [hA] using hz

end Moments

/-- The geometric invariant family in the synthesis-matrix carrier, obtained from a
basis and one smaller real UNTF. -/
theorem compact_invariant_real (hD : 1 < D) (hDN : D < N)
    {f : Fin (N - D) → EuclideanSpace ℝ (Fin D)} (hf : IsVectorUNTF f) :
    ∃ K : Set (UNTF ℝ D N), IsCompact K ∧ IsPathConnected K ∧
      ∀ σ A, A ∈ K → permute σ A ∈ K := by
  classical
  have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (N - D)) := ⟨⟨0, by omega⟩⟩
  let b := EuclideanSpace.basisFun (Fin D) ℝ
  obtain ⟨K, hK, _, hcompact, hpath, hperm⟩ :=
    compactInvariantFrames (by simpa using hD) b hf
  let e : Fin D ⊕ Fin (N - D) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hDN.le))
  have hreindex (g : K) : IsVectorUNTF (g.val ∘ e.symm) := by
    obtain ⟨hn, c, hc, ht⟩ := hK g.val g.property
    refine ⟨fun i => hn (e.symm i), c, hc, fun x => ?_⟩
    exact (e.symm.sum_comp (fun i => ⟪g.val i, x⟫_ℝ ^ 2)).trans (ht x)
  let asMatrix (g : K) : UNTF ℝ D N :=
    ⟨synthesis (g.val ∘ e.symm), isUNTF_synthesis (by omega) (hreindex g)⟩
  have hcontinuous : Continuous asMatrix := by
    refine (continuous_synthesis.comp (continuous_pi fun i => ?_)).subtype_mk _
    exact (continuous_apply (e.symm i)).comp continuous_subtype_val
  let : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  let : PathConnectedSpace K := isPathConnected_iff_pathConnectedSpace.mp hpath
  refine ⟨Set.range asMatrix, isCompact_range hcontinuous, isPathConnected_range hcontinuous, ?_⟩
  rintro σ _ ⟨g, rfl⟩
  -- Vector relabeling composes with the inverse, while matrix relabeling composes with σ.
  let τ := e.symm.permCongr σ.symm
  let g' : K := ⟨relabel τ g.val, (hperm τ g.val).mpr g.property⟩
  refine ⟨g', Subtype.ext ?_⟩
  funext k i
  change g.val (e.symm (σ.symm.symm (e (e.symm i)))) k = g.val (e.symm (σ i)) k
  simp

/-- A single smaller real vector UNTF suffices for eventual real SUNTF existence. -/
theorem eventual_suntf_real_of_smaller_untf (hD : 1 < D) (hDN : D < N)
    {f : Fin (N - D) → EuclideanSpace ℝ (Fin D)} (hf : IsVectorUNTF f) :
    ∃ R₀ : ℕ, 0 < R₀ ∧ ∀ R ≥ R₀, ∃ A : Fin R → Frames ℝ D N, IsSUNTF A := by
  obtain ⟨K, hcompact, hpath, hperm⟩ := compact_invariant_real hD hDN hf
  obtain ⟨R₀, hR₀, h⟩ :=
    eventual_suntf_of_compact_invariant (by omega) (by omega) hcompact hpath hperm
  refine ⟨R₀, hR₀, fun R hR => ?_⟩
  obtain ⟨A, _, hA⟩ := h R hR
  exact ⟨fun r => (A r).val, hA⟩

/-- The large-cardinality branch of Problem 4.3 from one smaller real UNTF,
with a common positive threshold for the real and complex conclusions. -/
theorem eventual_suntf_real_complex_of_smaller_untf (hD : 1 < D) (hN : 2 * D ≤ N)
    (hsmall : ∃ B : Frames ℝ D (N - D), IsUNTF B) :
    ∃ R₀ : ℕ, 0 < R₀ ∧ ∀ R ≥ R₀,
      (∃ A : Fin R → Frames ℝ D N, IsSUNTF A) ∧
      (∃ A : Fin R → Frames ℂ D N, IsSUNTF A) := by
  obtain ⟨B, hB⟩ := hsmall
  have hf := isVectorUNTF_columns (by omega) (by omega) B hB
  obtain ⟨R₀, hR₀, hreal⟩ := eventual_suntf_real_of_smaller_untf hD (by omega) hf
  refine ⟨R₀, hR₀, fun R hR => ?_⟩
  obtain ⟨A, hA⟩ := hreal R hR
  exact ⟨⟨A, hA⟩, ⟨fun r => complexify (A r), isSUNTF_complexify hA⟩⟩

end D5.S3.QuantumBounds.Designs.StratifiedTightFrames
