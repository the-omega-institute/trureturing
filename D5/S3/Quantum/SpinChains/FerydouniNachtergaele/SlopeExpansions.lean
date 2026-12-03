/- GID: D5/S3/Quantum/SpinChains/FerydouniNachtergaele/SlopeExpansions
   generality: I
   mirror-B: D5/B/S3/Quantum/SpinChains/FerydouniNachtergaele/SlopeExpansions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The ordered gap derivatives from ground and excited compressions. -/

import D5.S3.Quantum.SpinChains.FerydouniNachtergaele.SingletGap

section

open scoped BigOperators InnerProductSpace
open Filter Set Topology Asymptotics

namespace FN27269
noncomputable section

private theorem fullDimension (n : ℕ) :
    Module.finrank ℂ (Hilbert (n+2)) = 3^(n+2) := by simp [Hilbert]

theorem singlet_gap_on_ground_orthogonal (n : ℕ) (v : Hilbert (n+2))
    (hv : v ∈ (groundSpace (n+2))ᗮ) :
    gap (n+2) * ‖v‖ ^ 2 ≤ (⟪v, singletHamiltonian n v⟫_ℂ).re := by
  let hs := openPerturbed_symmetric n 0
  let b := sortedBasis hs (fullDimension n)
  have he := sorted_form_eq_sum hs (fullDimension n) v
  have hn : ‖v‖^2 = ∑ j, ‖b.repr v j‖^2 := by
    rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  rw [← openPerturbed_zero n, he, hn, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change gap (n+2) * ‖b.repr v j‖^2 ≤ eigenvalueIncreasing n 0 j * ‖b.repr v j‖^2
  by_cases hj : j.val < groundDimension n
  · have hjz := (eigenvalueIncreasing_zero_eq_zero_iff n j).mpr hj
    have hb := sortedBasis_apply hs (fullDimension n) j
    change openPerturbed n 0 (b j) = (eigenvalueIncreasing n 0 j : ℂ) • b j at hb
    rw [openPerturbed_zero, hjz, Complex.ofReal_zero, zero_smul] at hb
    have hbG : b j ∈ groundSpace (n+2) := by
      rw [← singletHamiltonian_ker, LinearMap.mem_ker]
      exact hb
    rw [b.repr_apply_apply, (Submodule.mem_orthogonal _ _).mp hv _ hbG]
    simp
  · let k : Fin (3^(n+2)) := ⟨groundDimension n, (groundDimension_valid n).2⟩
    have hk : eigenvalueIncreasing n 0 k = gap (n+2) := by
      rw [← upperEndpoint_zero n, upperEndpoint, eigenvalueAt, dite_eq_left k.isLt]
    have hle := eigenvalueIncreasing_monotone n 0 (show k ≤ j from Nat.le_of_not_lt hj)
    rw [hk] at hle
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

private theorem groundTriplet_inner (n : ℕ) (u v : groundSpace (n+2)) :
    ⟪u, groundTriplet (n+2) v⟫_ℂ = ⟪u.val, tripletMap (n+2) v.val⟫_ℂ :=
  (groundSpace (n+2)).inner_orthogonalProjectionOnto_eq_of_mem_left u _

theorem groundTriplet_symmetric (n : ℕ) :
    LinearMap.IsSymmetric (𝕜 := ℂ) (E := groundSpace (n+2)) (groundTriplet (n+2)).toLinearMap := by
  intro u v
  change ⟪groundTriplet (n+2) u, v⟫_ℂ = ⟪u, groundTriplet (n+2) v⟫_ℂ
  rw [← inner_conj_symm (𝕜 := ℂ) (groundTriplet (n+2) u) v, groundTriplet_inner,
    inner_conj_symm, groundTriplet_inner]
  exact tripletMap_symmetric (n+2) u.val v.val

private def groundMaxIndex (n : ℕ) : Fin (groundDimension n) :=
  ⟨0, (groundDimension_valid n).1⟩

/-- The greatest triplet-compression eigenvalue of the ground space on n+2 sites. -/
def groundTripletMax (n : ℕ) : ℝ :=
  (groundTriplet_symmetric n).eigenvalues rfl (groundMaxIndex n)

theorem groundTripletMax_spec (n : ℕ) :
    (∀ v : groundSpace (n+2),
      (⟪v.val, tripletMap (n+2) v.val⟫_ℂ).re ≤ groundTripletMax n * ‖v.val‖^2) ∧
    ∃ q : groundSpace (n+2), ‖q.val‖ = 1 ∧
      (groundTriplet (n+2)) q = (groundTripletMax n : ℂ) • q := by
  let hs := groundTriplet_symmetric n
  have hd : Module.finrank ℂ (groundSpace (n+2)) = groundDimension n := rfl
  let b := sortedBasis hs hd
  constructor
  · intro v
    rw [← groundTriplet_inner]
    have hf := sorted_form_eq_sum hs hd v
    change (⟪v, groundTriplet (n+2) v⟫_ℂ).re = _ at hf
    rw [hf]
    have hn : ‖v.val‖^2 = ∑ j, ‖b.repr v j‖^2 := by
      change ‖v‖^2 = _
      rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    rw [hn, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hmin : groundMaxIndex n ≤ j.rev := Nat.zero_le _
    exact mul_le_mul_of_nonneg_right (hs.eigenvalues_antitone hd hmin) (sq_nonneg _)
  · let e := hs.eigenvectorBasis hd
    refine ⟨e (groundMaxIndex n), ?_, hs.apply_eigenvectorBasis hd (groundMaxIndex n)⟩
    change ‖e (groundMaxIndex n)‖ = 1
    exact e.orthonormal.norm_eq_one _


end
end FN27269

end

section

open scoped BigOperators InnerProductSpace
open Filter Set Topology Asymptotics

namespace FN27269
noncomputable section

private theorem perturbed_form (n : ℕ) (t : ℝ) (v : Hilbert (n+2)) :
    (⟪v, openPerturbed n t v⟫_ℂ).re =
      (⟪v, singletHamiltonian n v⟫_ℂ).re - t * (⟪v, tripletMap (n+2) v⟫_ℂ).re := by
  change (⟪v, singletHamiltonian n v - (t : ℂ) • tripletMap (n+2) v⟫_ℂ).re = _
  rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem singlet_vanishes_on_ground (n : ℕ) (v : Hilbert (n+2))
    (hv : v ∈ groundSpace (n+2)) : singletHamiltonian n v = 0 :=
  LinearMap.mem_ker.mp ((singletHamiltonian_ker n).symm ▸ hv)

private theorem ground_max_line_form (n : ℕ) {q : groundSpace (n+2)}
    (hq : groundTriplet (n+2) q = (groundTripletMax n : ℂ) • q)
    (u : Hilbert (n+2)) (hu : u ∈ ℂ ∙ q.val) :
    (⟪u, tripletMap (n+2) u⟫_ℂ).re = groundTripletMax n * ‖u‖^2 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  let v : groundSpace (n+2) := c • q
  have he : groundTriplet (n+2) v = (groundTripletMax n : ℂ) • v := by
    change groundTriplet (n+2) (c • q) = _
    rw [map_smul, hq, smul_comm]
  have hf := (groundSpace (n+2)).inner_orthogonalProjectionOnto_eq_of_mem_left v
    (tripletMap (n+2) v.val)
  change ⟪v, groundTriplet (n+2) v⟫_ℂ = ⟪v.val, tripletMap (n+2) v.val⟫_ℂ at hf
  change (⟪v.val, tripletMap (n+2) v.val⟫_ℂ).re = _
  rw [← hf, he]
  change (⟪v, (groundTripletMax n : ℂ) • v⟫_ℂ).re = groundTripletMax n * ‖v‖^2
  have hs := inner_smul_right (𝕜 := ℂ) v v (groundTripletMax n : ℂ)
  have hn := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  rw [hs, hn]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem symmetric_form_cross_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : E →L[ℂ] E) (hB : B.toLinearMap.IsSymmetric) (u w : E) :
    (⟪u, B u⟫_ℂ).re + (⟪w, B w⟫_ℂ).re - 2 * ‖B‖ * ‖u‖ * ‖w‖ ≤
      (⟪u + w, B (u + w)⟫_ℂ).re := by
  have hnorm : ‖⟪u, B w⟫_ℂ‖ ≤ ‖B‖ * ‖u‖ * ‖w‖ :=
    calc
      _ ≤ ‖u‖ * ‖B w‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖B‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (B.le_opNorm w) (norm_nonneg _)
      _ = _ := by ring
  have hcross := (abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1
  have hsym : (⟪w, B u⟫_ℂ).re = (⟪u, B w⟫_ℂ).re := by
    have hsym : ⟪B u, w⟫_ℂ = ⟪u, B w⟫_ℂ := hB u w
    rw [← inner_conj_symm (𝕜 := ℂ) w (B u), hsym]
    rfl
  simp only [map_add, inner_add_right, inner_add_left, Complex.add_re]
  linarith only [hsym, hcross]

/-- A square absorbs the off-diagonal block into half the isolation gap. -/
theorem absorb_quadratic_cross (g y x : ℝ) (hg : 0 < g) :
    2 * x * y ≤ (g/2) * y^2 + (2/g) * x^2 := by
  apply le_of_mul_le_mul_left _ hg
  have he : (2/g) * x^2 * g = 2 * x^2 := by field_simp
  rw [mul_add, mul_comm g ((2/g) * x^2), he]
  nlinarith only [sq_nonneg (g*y - 2*x)]

/-- At the upper end of the ground cluster, negative perturbation selects the largest ground compression eigenvalue. -/
theorem lowerEndpoint_left_quadratic (n : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hsmall : s * groundTripletMax n ≤ gap (n+2) / 2) :
    s * groundTripletMax n - (2 * ‖tripletMap (n+2)‖^2 / gap (n+2)) * s^2 ≤ lowerEndpoint n (-s) ∧
    lowerEndpoint n (-s) ≤ s * groundTripletMax n := by
  let g := gap (n+2)
  let a := groundTripletMax n
  let B := tripletMap (n+2)
  let C := 2 * ‖B‖^2 / g
  let G := groundSpace (n+2)
  let N := 3^(n+2)
  have hd : Module.finrank ℂ (Hilbert (n+2)) = N := by simp [N, Hilbert]
  have hdim := groundDimension_valid n
  have hdG : Module.finrank ℂ G = groundDimension n := rfl
  let i : Fin N := ⟨groundDimension n - 1, by dsimp [N]; omega⟩
  have hidx : lowerEndpoint n (-s) = sortedValue (openPerturbed_symmetric n (-s)) hd i := by
    rw [lowerEndpoint, eigenvalueAt, dite_eq_left i.isLt]
    rfl
  have hg : 0 < g := (gap_is_least_positive n).1.1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨ha, q, hqnorm, hq⟩ := groundTripletMax_spec n
  have hqne : q.val ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hqnorm
    exact zero_ne_one hqnorm
  let Q : Submodule ℂ (Hilbert (n+2)) := ℂ ∙ q.val
  have hQG : Q ≤ G := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr q.property)
  let S := Q ⊔ Gᗮ
  have hdimS : N - i.val ≤ Module.finrank ℂ S := by
    have hdis : Disjoint Q Gᗮ := G.isCompl_orthogonal.disjoint.mono_left hQG
    have h := Q.finrank_sup_add_finrank_inf_eq Gᗮ
    rw [hdis.eq_bot, finrank_bot, add_zero, finrank_span_singleton hqne] at h
    have hc := G.finrank_add_finrank_orthogonal
    rw [hd, hdG] at hc
    change N - (groundDimension n - 1) ≤ Module.finrank ℂ ((Q ⊔ Gᗮ : Submodule ℂ (Hilbert (n+2))))
    omega
  rw [hidx]
  constructor
  · apply le_sortedValue_of_subspace _ hd i S hdimS
    intro v hv
    obtain ⟨u, huQ, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    have huG := hQG huQ
    have horth := (Submodule.mem_orthogonal G w).mp hw u huG
    have hn : ‖u + w‖^2 = ‖u‖^2 + ‖w‖^2 :=
      by simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have hh : (⟪u+w, singletHamiltonian n (u+w)⟫_ℂ).re =
        (⟪w, singletHamiltonian n w⟫_ℂ).re := by
      have hHu := singlet_vanishes_on_ground n u huG
      have hsym := singletHamiltonian_symmetric n u w
      rw [hHu, inner_zero_left] at hsym
      simp only [map_add, hHu, zero_add, inner_add_left, ← hsym, zero_add]
    have hgap : g * ‖w‖^2 ≤ (⟪w, singletHamiltonian n w⟫_ℂ).re :=
      singlet_gap_on_ground_orthogonal n w hw
    have hTu : (⟪u, B u⟫_ℂ).re = a * ‖u‖^2 := ground_max_line_form n hq u huQ
    have hTw : 0 ≤ (⟪w, B w⟫_ℂ).re := (tripletMap_expectation_bounds n w).1
    have hcross := symmetric_form_cross_bound B (tripletMap_symmetric (n+2)) u w
    rw [hTu] at hcross
    have hT := mul_le_mul_of_nonneg_left hcross hs
    have habsorb := absorb_quadratic_cross g ‖w‖ (s * ‖B‖ * ‖u‖) hg
    have hCeq : (2/g) * (s * ‖B‖ * ‖u‖)^2 = C * s^2 * ‖u‖^2 := by
      dsimp [C]
      ring
    rw [hCeq] at habsorb
    have hgain := mul_le_mul_of_nonneg_right (show s*a ≤ g/2 from hsmall) (sq_nonneg ‖w‖)
    have hrem : 0 ≤ C * s^2 * ‖w‖^2 := by positivity
    have hwpos := mul_nonneg hs hTw
    rw [perturbed_form, hh, hn]
    change (s*a - C*s^2) * (‖u‖^2 + ‖w‖^2) ≤
      (⟪w, singletHamiltonian n w⟫_ℂ).re - -s * (⟪u+w, B (u+w)⟫_ℂ).re
    nlinarith only [hgap, hT, habsorb, hgain, hrem, hwpos]
  · apply sortedValue_le_of_subspace _ hd i G (by rw [hdG]; change groundDimension n - 1 < _; omega)
    intro v hv
    have h := mul_le_mul_of_nonneg_left (ha ⟨v, hv⟩) hs
    rw [perturbed_form, singlet_vanishes_on_ground n v hv, inner_zero_right, Complex.zero_re]
    change s * (⟪v, B v⟫_ℂ).re ≤ s * (a * ‖v‖^2) at h
    linarith only [h]

theorem lowerEndpoint_left_expansion (n : ℕ) :
    (fun t => lowerEndpoint n t - lowerEndpoint n 0 + groundTripletMax n * t)
      =o[𝓝[<] (0:ℝ)] fun t => t := by
  let g := gap (n+2)
  let a := groundTripletMax n
  let C := 2 * ‖tripletMap (n+2)‖^2 / g
  have hg : 0 < g := (gap_is_least_positive n).1.1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcont : Tendsto (fun t : ℝ => -t * a) (𝓝[<] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => -t * a) (0 : ℝ) := continuousAt_id.neg.mul_const a
    have hw := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (0:ℝ)))
    simpa using hw
  have hsmall := hcont.eventually (eventually_lt_nhds (show 0 < g/2 by positivity))
  have hquad : (fun t => lowerEndpoint n t - lowerEndpoint n 0 + a*t) =O[𝓝[<] (0:ℝ)]
      fun t => t^2 := by
    apply IsBigO.of_bound C
    filter_upwards [hsmall, self_mem_nhdsWithin (a := (0:ℝ)) (s := Iio 0)] with t ht hneg
    change -t * a < g/2 at ht
    have h := lowerEndpoint_left_quadratic n (-t) (neg_nonneg.mpr hneg.le) ht.le
    change -t * a - C * (-t)^2 ≤ lowerEndpoint n (- -t) ∧ lowerEndpoint n (- -t) ≤ -t*a at h
    rw [neg_neg, neg_sq] at h
    rw [Real.norm_of_nonneg (sq_nonneg t), lowerEndpoint_zero, sub_zero, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2, mul_nonneg hC (sq_nonneg t)]⟩
  exact hquad.trans_isLittleO ((isLittleO_pow_id (𝕜 := ℝ) (by decide : 1 < 2)).mono nhdsWithin_le_nhds)


end
end FN27269

end

section

open scoped BigOperators InnerProductSpace
open Finset

namespace FN27269
noncomputable section

def excitedSpace (n : ℕ) : Submodule ℂ (Hilbert (n+2)) :=
  Module.End.eigenspace (singletHamiltonian n) (gap (n+2) : ℂ)

theorem mem_excitedSpace (n : ℕ) (v : Hilbert (n+2)) :
    v ∈ excitedSpace n ↔ singletHamiltonian n v = (gap (n+2) : ℂ) • v :=
  Module.End.mem_eigenspace_iff

theorem excited_le_ground_orthogonal (n : ℕ) : excitedSpace n ≤ (groundSpace (n+2))ᗮ := by
  intro v hv
  rw [Submodule.mem_orthogonal]
  intro w hw
  have hzero : (0 : ℂ) ≠ (gap (n+2) : ℂ) := by
    have hg := (gap_is_least_positive n).1.1.ne
    exact_mod_cast hg
  have hw0 : w ∈ Module.End.eigenspace (singletHamiltonian n) (0 : ℂ) := by
    rw [Module.End.eigenspace_zero, singletHamiltonian_ker]
    exact hw
  exact (singletHamiltonian_symmetric n).orthogonalFamily_eigenspaces.pairwise hzero.symm hv w hw0

private theorem excited_finrank_pos (n : ℕ) : 0 < Module.finrank ℂ (excitedSpace n) := by
  have h := (singletHamiltonian_hasEigenvalue_iff n _).mpr (gap_is_least_positive n).1.2
  obtain ⟨v, hv, hne⟩ := h.exists_hasEigenvector
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, fun hz => hne (congrArg Subtype.val hz)⟩

/-- On the complement of the first two eigenspaces there is a strict lower energy margin. -/
theorem excited_complement_margin (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ (groundSpace (n+2))ᗮ, v ∈ (excitedSpace n)ᗮ →
      (gap (n+2) + δ) * ‖v‖^2 ≤ (⟪v, singletHamiltonian n v⟫_ℂ).re := by
  let N := 3^(n+2)
  have hd : Module.finrank ℂ (Hilbert (n+2)) = N := by simp [N, Hilbert]
  let g := gap (n+2)
  let e := eigenvalueIncreasing n 0
  let S := Finset.univ.filter (fun j : Fin N => g < e j)
  have hmargin : ∃ δ : ℝ, 0 < δ ∧ ∀ j : Fin N, g < e j → g + δ ≤ e j := by
    by_cases hS : S.Nonempty
    · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S e hS
      change i ∈ Finset.univ.filter _ at hi
      exact ⟨e i - g, sub_pos.mpr (Finset.mem_filter.mp hi).2, fun j hj => by
        have h := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        linarith only [h]⟩
    · refine ⟨1, zero_lt_one, fun j hj => False.elim (hS ?_)⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨δ, hδ, hmargin⟩ := hmargin
  refine ⟨δ, hδ, fun v hvG hvE => ?_⟩
  let hs := openPerturbed_symmetric n 0
  let b := sortedBasis hs hd
  have hn : ‖v‖^2 = ∑ j, ‖b.repr v j‖^2 := by
    rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  rw [← openPerturbed_zero n, sorted_form_eq_sum hs hd v, hn, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change (g + δ) * ‖b.repr v j‖^2 ≤ e j * ‖b.repr v j‖^2
  by_cases hj : g < e j
  · exact mul_le_mul_of_nonneg_right (hmargin j hj) (sq_nonneg _)
  · have hz : e j = 0 ∨ e j = g := by
      by_cases hz : e j = 0
      · exact Or.inl hz
      · have hp : 0 < e j := lt_of_le_of_ne (eigenvalueIncreasing_zero_nonneg n j) (Ne.symm hz)
        have ha := (eigenvalueIncreasing_zero_attains_iff n (e j)).mp ⟨j, rfl⟩
        exact Or.inr (le_antisymm (le_of_not_gt hj) ((gap_is_least_positive n).2 ⟨hp, ha⟩))
    have hb := sortedBasis_apply hs hd j
    change openPerturbed n 0 (b j) = (e j : ℂ) • b j at hb
    rw [openPerturbed_zero] at hb
    have hbv : ⟪b j, v⟫_ℂ = 0 := by
      rcases hz with hz | hg
      · apply (Submodule.mem_orthogonal _ _).mp hvG
        rw [← singletHamiltonian_ker, LinearMap.mem_ker, hb, hz, Complex.ofReal_zero, zero_smul]
      · apply (Submodule.mem_orthogonal _ _).mp hvE
        rw [mem_excitedSpace, hb, hg]
    simp [b.repr_apply_apply, hbv]

def excitedTriplet (n : ℕ) : excitedSpace n →L[ℂ] excitedSpace n :=
  (excitedSpace n).orthogonalProjectionOnto ∘L (tripletMap (n+2) ∘L (excitedSpace n).subtypeL)

theorem excitedTriplet_inner (n : ℕ) (u v : excitedSpace n) :
    ⟪u, excitedTriplet n v⟫_ℂ = ⟪u.val, tripletMap (n+2) v.val⟫_ℂ :=
  (excitedSpace n).inner_orthogonalProjectionOnto_eq_of_mem_left u _

theorem excitedTriplet_symmetric (n : ℕ) :
    LinearMap.IsSymmetric (𝕜 := ℂ) (E := excitedSpace n) (excitedTriplet n).toLinearMap := by
  intro u v
  change ⟪excitedTriplet n u, v⟫_ℂ = ⟪u, excitedTriplet n v⟫_ℂ
  rw [← inner_conj_symm (𝕜 := ℂ) (excitedTriplet n u) v, excitedTriplet_inner,
    inner_conj_symm, excitedTriplet_inner]
  exact tripletMap_symmetric (n+2) u.val v.val

private def excitedFirst (n : ℕ) : Fin (Module.finrank ℂ (excitedSpace n)) :=
  ⟨0, excited_finrank_pos n⟩

def excitedTripletMin (n : ℕ) : ℝ :=
  (excitedTriplet_symmetric n).eigenvalues rfl (excitedFirst n).rev

def excitedTripletMax (n : ℕ) : ℝ :=
  (excitedTriplet_symmetric n).eigenvalues rfl (excitedFirst n)

theorem excitedTriplet_form_bounds (n : ℕ) (v : excitedSpace n) :
    excitedTripletMin n * ‖v.val‖^2 ≤ (⟪v.val, tripletMap (n+2) v.val⟫_ℂ).re ∧
    (⟪v.val, tripletMap (n+2) v.val⟫_ℂ).re ≤ excitedTripletMax n * ‖v.val‖^2 := by
  let hs := excitedTriplet_symmetric n
  let b := sortedBasis hs rfl
  have h := sorted_form_eq_sum hs rfl v
  change (⟪v, excitedTriplet n v⟫_ℂ).re = _ at h
  have hn : ‖v.val‖^2 = ∑ j, ‖b.repr v j‖^2 := by
    change ‖v‖^2 = _
    rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  rw [← excitedTriplet_inner, h, hn, Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro j _
    have hj : (excitedFirst n) ≤ j := Nat.zero_le _
    exact mul_le_mul_of_nonneg_right (sortedValue_monotone hs rfl hj) (sq_nonneg _)
  · apply Finset.sum_le_sum
    intro j _
    have hj : (excitedFirst n) ≤ j.rev := Nat.zero_le _
    exact mul_le_mul_of_nonneg_right (hs.eigenvalues_antitone rfl hj) (sq_nonneg _)

theorem excitedTriplet_extrema_attained (n : ℕ) :
    (∃ q : excitedSpace n, ‖q.val‖ = 1 ∧ excitedTriplet n q = (excitedTripletMin n : ℂ) • q) ∧
    (∃ q : excitedSpace n, ‖q.val‖ = 1 ∧ excitedTriplet n q = (excitedTripletMax n : ℂ) • q) := by
  let hs := excitedTriplet_symmetric n
  let b := hs.eigenvectorBasis rfl
  exact ⟨⟨b _, b.orthonormal.norm_eq_one _, hs.apply_eigenvectorBasis rfl _⟩,
    ⟨b _, b.orthonormal.norm_eq_one _, hs.apply_eigenvectorBasis rfl _⟩⟩


end
end FN27269

end

section

open scoped BigOperators InnerProductSpace
open Filter Set Topology Asymptotics

namespace FN27269
noncomputable section

private theorem triplet_inner_abs_le (m : ℕ) (u v : Hilbert m) :
    |(⟪u, tripletMap m v⟫_ℂ).re| ≤ ‖tripletMap m‖ * ‖u‖ * ‖v‖ :=
  calc
    _ ≤ ‖⟪u, tripletMap m v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖u‖ * ‖tripletMap m v‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖tripletMap m‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((tripletMap m).le_opNorm v) (norm_nonneg _)
    _ = _ := by ring

private theorem open_perturbed_form (n : ℕ) (t : ℝ) (v : Hilbert (n+2)) :
    (⟪v, openPerturbed n t v⟫_ℂ).re =
      (⟪v, singletHamiltonian n v⟫_ℂ).re - t * (⟪v, tripletMap (n+2) v⟫_ℂ).re := by
  change (⟪v, singletHamiltonian n v - (t : ℂ) • tripletMap (n+2) v⟫_ℂ).re = _
  rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem perturbed_self_error (n : ℕ) (t : ℝ) (v : Hilbert (n+2)) :
    |(⟪v, openPerturbed n t v⟫_ℂ).re - (⟪v, singletHamiltonian n v⟫_ℂ).re| ≤
      (|t| * ‖tripletMap (n+2)‖) * ‖v‖^2 := by
  rw [open_perturbed_form, sub_sub_cancel_left, abs_neg, abs_mul]
  calc
    _ ≤ |t| * (‖tripletMap (n+2)‖ * ‖v‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (triplet_inner_abs_le _ v v) (abs_nonneg t)
    _ = _ := by ring

private theorem singlet_excited_form (n : ℕ) (u : Hilbert (n+2)) (hu : u ∈ excitedSpace n) :
    (⟪u, singletHamiltonian n u⟫_ℂ).re = gap (n+2) * ‖u‖^2 := by
  rw [inner_product_apply_eigenvector ((mem_excitedSpace n u).mp hu)]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem perturbed_cross_error (n : ℕ) (t : ℝ) (u w : Hilbert (n+2))
    (hu : u ∈ excitedSpace n) (horth : ⟪u, w⟫_ℂ = 0) :
    |(⟪u+w, openPerturbed n t (u+w)⟫_ℂ).re -
      ((⟪u, openPerturbed n t u⟫_ℂ).re + (⟪w, openPerturbed n t w⟫_ℂ).re)| ≤
      2 * (|t| * ‖tripletMap (n+2)‖) * ‖u‖ * ‖w‖ := by
  let H := singletHamiltonian n
  let P := openPerturbed n t
  have hH : ⟪u, H w⟫_ℂ = 0 := by
    have hsym : ⟪H u, w⟫_ℂ = ⟪u, H w⟫_ℂ := singletHamiltonian_symmetric n u w
    rw [← hsym]
    change ⟪singletHamiltonian n u, w⟫_ℂ = 0
    rw [(mem_excitedSpace n u).mp hu, inner_smul_left, horth, mul_zero]
  have hP : (⟪u, P w⟫_ℂ).re = -t * (⟪u, tripletMap (n+2) w⟫_ℂ).re := by
    change (⟪u, H w - (t : ℂ) • tripletMap (n+2) w⟫_ℂ).re = _
    rw [inner_sub_right, inner_smul_right, hH]
    simp [Complex.mul_re]
  have hsym : (⟪w, P u⟫_ℂ).re = (⟪u, P w⟫_ℂ).re := by
    have hr : ⟪P u, w⟫_ℂ = ⟪u, P w⟫_ℂ := openPerturbed_symmetric n t u w
    rw [← inner_conj_symm (𝕜 := ℂ) w (P u), hr]
    rfl
  have he :
      (⟪u+w, P (u+w)⟫_ℂ).re - ((⟪u, P u⟫_ℂ).re + (⟪w, P w⟫_ℂ).re) =
      2 * (-t * (⟪u, tripletMap (n+2) w⟫_ℂ).re) := by
    simp only [map_add, inner_add_right, inner_add_left, Complex.add_re]
    linarith only [hP, hsym]
  change |(⟪u+w, P (u+w)⟫_ℂ).re - ((⟪u, P u⟫_ℂ).re + (⟪w, P w⟫_ℂ).re)| ≤ _
  rw [he, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (|t| * (‖tripletMap (n+2)‖ * ‖u‖ * ‖w‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (triplet_inner_abs_le _ u w) (abs_nonneg _)) (by norm_num)
    _ = _ := by ring

private theorem excited_eigenline_form (n : ℕ) {q : excitedSpace n} (b : ℝ)
    (hq : excitedTriplet n q = (b : ℂ) • q)
    (u : Hilbert (n+2)) (hu : u ∈ ℂ ∙ q.val) :
    (⟪u, tripletMap (n+2) u⟫_ℂ).re = b * ‖u‖^2 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  let v : excitedSpace n := c • q
  have he : excitedTriplet n v = (b : ℂ) • v := by
    change excitedTriplet n (c • q) = _
    rw [map_smul, hq, smul_comm]
  change (⟪v.val, tripletMap (n+2) v.val⟫_ℂ).re = _
  rw [← excitedTriplet_inner, he]
  change (⟪v, (b : ℂ) • v⟫_ℂ).re = b * ‖v‖^2
  rw [inner_smul_right (𝕜 := ℂ) v v (b : ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Quadratic comparison at the first excited index for the compression extremum selected by t. -/
theorem upperEndpoint_quadratic_of_extremum (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hmargin : ∀ v ∈ (groundSpace (n+2))ᗮ, v ∈ (excitedSpace n)ᗮ →
      (gap (n+2) + δ) * ‖v‖^2 ≤ (⟪v, singletHamiltonian n v⟫_ℂ).re)
    (t b : ℝ) (q : excitedSpace n) (hqne : q.val ≠ 0)
    (hq : excitedTriplet n q = (b : ℂ) • q)
    (hmin : ∀ u : excitedSpace n, (-t*b) * ‖u.val‖^2 ≤
      -t * (⟪u.val, tripletMap (n+2) u.val⟫_ℂ).re)
    (ht : |t| * ‖tripletMap (n+2)‖ + |t*b| ≤ min (gap (n+2)) δ / 2) :
    |upperEndpoint n t - gap (n+2) + t*b| ≤
      (2 * ‖tripletMap (n+2)‖^2 / min (gap (n+2)) δ) * t^2 := by
  let g := gap (n+2)
  let E := excitedSpace n
  let G := groundSpace (n+2)
  let d := min g δ
  let M := |t| * ‖tripletMap (n+2)‖
  let C := 2 * ‖tripletMap (n+2)‖^2 / d
  let a := g - t*b
  let H := singletHamiltonian n
  let P := openPerturbed n t
  let B := tripletMap (n+2)
  let N := 3^(n+2)
  have hd : Module.finrank ℂ (Hilbert (n+2)) = N := by simp [N, Hilbert]
  have hdG : Module.finrank ℂ G = groundDimension n := rfl
  have hg : 0 < g := (gap_is_least_positive n).1.1
  have hdpos : 0 < d := lt_min hg hδ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let i : Fin N := ⟨groundDimension n, (groundDimension_valid n).2⟩
  have hidx : upperEndpoint n t = sortedValue (openPerturbed_symmetric n t) hd i := by
    rw [upperEndpoint, eigenvalueAt, dite_eq_left i.isLt]
    rfl
  have hEG : E ≤ Gᗮ := excited_le_ground_orthogonal n
  let Q : Submodule ℂ (Hilbert (n+2)) := ℂ ∙ q.val
  have hQE : Q ≤ E := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr q.property)
  have hQG : Q ≤ Gᗮ := hQE.trans hEG
  have huForm : ∀ u ∈ E, a * ‖u‖^2 ≤ (⟪u, P u⟫_ℂ).re := by
    intro u hu
    change a * ‖u‖^2 ≤ (⟪u, openPerturbed n t u⟫_ℂ).re
    rw [open_perturbed_form, singlet_excited_form n u hu]
    have hh := hmin ⟨u, hu⟩
    change (-t*b) * ‖u‖^2 ≤ -t * (⟪u, B u⟫_ℂ).re at hh
    dsimp [a]
    linarith only [hh]
  have huEq : ∀ u ∈ Q, (⟪u, P u⟫_ℂ).re = a * ‖u‖^2 := by
    intro u hu
    change (⟪u, openPerturbed n t u⟫_ℂ).re = _
    rw [open_perturbed_form, singlet_excited_form n u (hQE hu), excited_eigenline_form n b hq u hu]
    dsimp [a, g]
    ring
  have huAbsorb : ∀ u w : Hilbert (n+2),
      2 * M * ‖u‖ * ‖w‖ ≤ (d/2) * ‖w‖^2 + C * t^2 * ‖u‖^2 := by
    intro u w
    have hh := absorb_quadratic_cross d ‖w‖ (M * ‖u‖) hdpos
    have he : (2/d) * (M * ‖u‖)^2 = C * t^2 * ‖u‖^2 := by
      dsimp [M, C]
      rw [mul_pow, mul_pow, sq_abs]
      ring
    rw [he] at hh
    linarith only [hh]
  have hhigh : ∀ w ∈ Gᗮ, w ∈ Eᗮ → (a + d/2) * ‖w‖^2 ≤ (⟪w, P w⟫_ℂ).re := by
    intro w hw hwE
    have hh := hmargin w hw hwE
    have herr := (abs_le.mp (perturbed_self_error n t w)).1
    have hrel : a + d/2 ≤ g + δ - M := by
      have hb := neg_abs_le (t*b)
      have hdd : d ≤ δ := min_le_right _ _
      dsimp [a]
      change M + |t*b| ≤ d/2 at ht
      linarith only [hb, hdd, ht]
    have hmul := mul_le_mul_of_nonneg_right hrel (sq_nonneg ‖w‖)
    change (g+δ) * ‖w‖^2 ≤ (⟪w,H w⟫_ℂ).re at hh
    change -(M * ‖w‖^2) ≤ (⟪w,P w⟫_ℂ).re - (⟪w,H w⟫_ℂ).re at herr
    linarith only [hh, herr, hmul]
  have hground : ∀ w ∈ G, (⟪w, P w⟫_ℂ).re ≤ (a - d/2) * ‖w‖^2 := by
    intro w hw
    have hwH : singletHamiltonian n w = 0 :=
      LinearMap.mem_ker.mp ((singletHamiltonian_ker n).symm ▸ hw)
    have herr := (abs_le.mp (perturbed_self_error n t w)).2
    rw [hwH, inner_zero_right, Complex.zero_re, sub_zero] at herr
    have hrel : M ≤ a - d/2 := by
      have hb := le_abs_self (t*b)
      have hdd : d ≤ g := min_le_left _ _
      dsimp [a]
      change M + |t*b| ≤ d/2 at ht
      linarith only [hb, hdd, ht]
    exact herr.trans (mul_le_mul_of_nonneg_right hrel (sq_nonneg _))
  have hLow : a - C*t^2 ≤ upperEndpoint n t := by
    rw [hidx]
    apply le_sortedValue_of_subspace _ hd i Gᗮ
    · have h := G.finrank_add_finrank_orthogonal
      rw [hd, hdG] at h
      change N - groundDimension n ≤ _
      omega
    · intro v hv
      let u : Hilbert (n+2) := (E.orthogonalProjectionOnto v).val
      let w := v-u
      have hu : u ∈ E := (E.orthogonalProjectionOnto v).property
      have hwE : w ∈ Eᗮ := E.sub_starProjection_mem_orthogonal v
      have hw : w ∈ Gᗮ := Gᗮ.sub_mem hv (hEG hu)
      have he : v = u+w := by
        change v = u + (v-u)
        abel
      have horth := (Submodule.mem_orthogonal E w).mp hwE u hu
      have hn : ‖u+w‖^2 = ‖u‖^2+‖w‖^2 := by
        simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u w horth
      have herr := (abs_le.mp (perturbed_cross_error n t u w hu horth)).1
      change -(2*M*‖u‖*‖w‖) ≤ (⟪u+w,P (u+w)⟫_ℂ).re -
        ((⟪u,P u⟫_ℂ).re + (⟪w,P w⟫_ℂ).re) at herr
      have hrem : 0 ≤ C*t^2*‖w‖^2 := by positivity
      rw [he, hn]
      change (a-C*t^2)*(‖u‖^2+‖w‖^2) ≤ (⟪u+w,P (u+w)⟫_ℂ).re
      nlinarith only [herr, hhigh w hw hwE, huForm u hu, huAbsorb u w, hrem]
  have hUp : upperEndpoint n t ≤ a + C*t^2 := by
    rw [hidx]
    apply sortedValue_le_of_subspace _ hd i (Q ⊔ G)
    · have hdis : Disjoint Q G := (G.isCompl_orthogonal.disjoint.symm).mono_left hQG
      have h := Q.finrank_sup_add_finrank_inf_eq G
      rw [hdis.eq_bot, finrank_bot, add_zero, finrank_span_singleton hqne, hdG] at h
      change groundDimension n < _
      omega
    · intro v hv
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
      have horth := inner_eq_zero_symm.mp ((Submodule.mem_orthogonal G u).mp (hQG hu) w hw)
      have hn : ‖u+w‖^2 = ‖u‖^2+‖w‖^2 := by
        simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u w horth
      have herr := (abs_le.mp (perturbed_cross_error n t u w (hQE hu) horth)).2
      change (⟪u+w,P (u+w)⟫_ℂ).re - ((⟪u,P u⟫_ℂ).re + (⟪w,P w⟫_ℂ).re) ≤
        2*M*‖u‖*‖w‖ at herr
      have hrem : 0 ≤ C*t^2*‖w‖^2 := by positivity
      rw [hn]
      change (⟪u+w,P (u+w)⟫_ℂ).re ≤ (a+C*t^2)*(‖u‖^2+‖w‖^2)
      nlinarith only [herr, hground w hw, huEq u hu, huAbsorb u w, hrem]
  change |upperEndpoint n t - g + t*b| ≤ C*t^2
  exact abs_le.mpr ⟨by dsimp [a] at hLow; linarith only [hLow], by dsimp [a] at hUp; linarith only [hUp]⟩

private theorem upper_expansion_of_eventual_extremum (n : ℕ) (F : Filter ℝ) (hF : F ≤ 𝓝 0)
    (b : ℝ) (q : excitedSpace n) (hqnorm : ‖q.val‖ = 1)
    (hq : excitedTriplet n q = (b : ℂ) • q)
    (hmin : ∀ᶠ t : ℝ in F, ∀ u : excitedSpace n, (-t*b) * ‖u.val‖^2 ≤
      -t * (⟪u.val, tripletMap (n+2) u.val⟫_ℂ).re) :
    (fun t => upperEndpoint n t - upperEndpoint n 0 + b*t) =o[F] fun t => t := by
  obtain ⟨δ, hδ, hmargin⟩ := excited_complement_margin n
  let d := min (gap (n+2)) δ
  let C := 2 * ‖tripletMap (n+2)‖^2 / d
  have hd : 0 < d := lt_min (gap_is_least_positive n).1.1 hδ
  have hqne : q.val ≠ 0 := by
    intro h
    rw [h, norm_zero] at hqnorm
    exact zero_ne_one hqnorm
  have hc : ContinuousAt (fun t : ℝ => |t| * ‖tripletMap (n+2)‖ + |t*b|) 0 := by fun_prop
  have hcont : Tendsto (fun t : ℝ => |t| * ‖tripletMap (n+2)‖ + |t*b|) F (𝓝 0) := by
    simpa using hc.tendsto.mono_left hF
  have hsmall := hcont.eventually (eventually_lt_nhds (show 0 < d/2 by positivity))
  have hquad : (fun t => upperEndpoint n t - upperEndpoint n 0 + b*t) =O[F] fun t => t^2 := by
    apply IsBigO.of_bound C
    filter_upwards [hmin, hsmall] with t h ht
    rw [Real.norm_of_nonneg (sq_nonneg t), upperEndpoint_zero, Real.norm_eq_abs, mul_comm b t]
    exact upperEndpoint_quadratic_of_extremum n δ hδ hmargin t b q hqne hq h ht.le
  exact hquad.trans_isLittleO ((isLittleO_pow_id (𝕜 := ℝ) (by decide : 1 < 2)).mono hF)

theorem upperEndpoint_right_expansion (n : ℕ) :
    (fun t => upperEndpoint n t - upperEndpoint n 0 + excitedTripletMax n*t)
      =o[𝓝[>] (0:ℝ)] fun t => t := by
  obtain ⟨q, hqnorm, hq⟩ := (excitedTriplet_extrema_attained n).2
  apply upper_expansion_of_eventual_extremum n _ nhdsWithin_le_nhds _ q hqnorm hq
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
  intro u
  have h := mul_le_mul_of_nonpos_left (excitedTriplet_form_bounds n u).2 (neg_nonpos.mpr ht.le)
  convert h using 1
  ring

theorem upperEndpoint_left_expansion (n : ℕ) :
    (fun t => upperEndpoint n t - upperEndpoint n 0 + excitedTripletMin n*t)
      =o[𝓝[<] (0:ℝ)] fun t => t := by
  obtain ⟨q, hqnorm, hq⟩ := (excitedTriplet_extrema_attained n).1
  apply upper_expansion_of_eventual_extremum n _ nhdsWithin_le_nhds _ q hqnorm hq
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Iio 0)] with t ht
  intro u
  have h := mul_le_mul_of_nonneg_left (excitedTriplet_form_bounds n u).1 (neg_nonneg.mpr ht.le)
  convert h using 1
  ring

/-- Both one-sided slopes in Eq. (6.10) at each finite open-chain length of at least two. -/
theorem source_signed_gap_slopes (n : ℕ) :
    Tendsto (sourceSlopeQuotient n) (𝓝[>] (0:ℝ)) (𝓝 (-excitedTripletMax n)) ∧
    Tendsto (sourceSlopeQuotient n) (𝓝[<] (0:ℝ)) (𝓝 (groundTripletMax n - excitedTripletMin n)) :=
  source_slopes_of_endpoint_estimates n _ _ _
    (upperEndpoint_right_expansion n) (lowerEndpoint_right_expansion n)
    (upperEndpoint_left_expansion n) (lowerEndpoint_left_expansion n)


end
end FN27269

end

section

open scoped InnerProductSpace

namespace FN27269
noncomputable section

/-- Inserting two sites lowers the available triplet Rayleigh maximum by at most 36. -/
theorem groundTripletMax_le_excitedTripletMax_add (n : ℕ) :
    groundTripletMax n ≤ excitedTripletMax (n+2) + 36 := by
  obtain ⟨_, q, hqnorm, hq⟩ := groundTripletMax_spec n
  let v : State (n+2) := WithLp.ofLp q.val
  have hv : Ground (n+2) v := (mem_groundSpace_iff q.val).mp q.property
  have hvnorm : l2 v = 1 := by simpa [v, l2] using hqnorm
  have hbound : ∀ w : State (n+4), l2 w = 1 →
      hamiltonian w = (gap (n+4) : ℂ) • w →
      (pairing w (tripletSum (n+4) w)).re ≤ excitedTripletMax (n+2) := by
    intro w hw he
    let u : Hilbert (n+4) := WithLp.toLp 2 w
    have hu : u ∈ excitedSpace (n+2) := by
      apply (mem_excitedSpace (n+2) u).mpr
      change WithLp.toLp 2 (hamiltonian w) = _
      rw [he, WithLp.toLp_smul]
    have h := (excitedTriplet_form_bounds (n+2) ⟨u, hu⟩).2
    change (⟪u, tripletMap (n+4) u⟫_ℂ).re ≤ excitedTripletMax (n+2) * l2 w^2 at h
    rw [hw, one_pow, mul_one] at h
    rw [pairing_inner]
    exact h
  have h := triplet_rayleigh_upper_transport v hv hvnorm _ hbound
  have hform : (pairing v (tripletSum (n+2) v)).re = groundTripletMax n := by
    rw [pairing_inner]
    change (⟪q.val, tripletMap (n+2) q.val⟫_ℂ).re = _
    have hp := (groundSpace (n+2)).inner_orthogonalProjectionOnto_eq_of_mem_left q
      (tripletMap (n+2) q.val)
    change ⟪q, groundTriplet (n+2) q⟫_ℂ = _ at hp
    rw [← hp, hq]
    have hs := inner_smul_right (𝕜 := ℂ) q q (groundTripletMax n : ℂ)
    have hn := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) q
    have hnorm : ‖q‖ = 1 := hqnorm
    rw [hs, hn, hnorm]
    simp
  rwa [hform] at h


end
end FN27269

end
