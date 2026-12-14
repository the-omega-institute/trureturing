/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/SharpPrimitiveHeight
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp primitive height for a single projective depth preparation. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.NormFiveOptimum
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealSingleProbeOptimum

/-!
Omega original.

Every primitive integer preparation of squared norm at most four has an
optimal decision strictly below the complete-endpoint value. The preparation
with coordinates (2,1,0,0) is primitive, has squared norm five, and attains
that value. Its elementary addresses still occupy two points per output fiber.
-/

open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.ShortIntegerProbes
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealProbeFibers
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealSingleProbeOptimum
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.NormFiveOptimum

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.SharpPrimitiveHeight

private theorem realProbeGroup (q : ℍ[ℚ]) :
    realCommonGroup (realify q) = CommonProbeFiber.commonGroup q :=
  common_group_of_fibers (fun a b => by
    rw [realEndpoint_on_rational, realEndpoint_on_rational]
    exact ⟨congrArg realReadoutInclusion, fun h => realReadoutInclusion.injective h⟩)

private theorem primitive_nonzero {q : ℍ[ℤ]} (h : primitive q) : realify (rationalProbe q) ≠ 0 := by
  intro he
  have haz := congrArg (fun x : ℍ[ℝ] => x.re) he
  have hbz := congrArg (fun x : ℍ[ℝ] => x.imI) he
  have hcz := congrArg (fun x : ℍ[ℝ] => x.imJ) he
  have hdz := congrArg (fun x : ℍ[ℝ] => x.imK) he
  norm_cast at haz hbz hcz hdz
  have ha : q.re = 0 := by
    exact_mod_cast (show ((q.re : ℚ) : ℝ) = 0 from haz)
  have hb : q.imI = 0 := by
    exact_mod_cast (show ((q.imI : ℚ) : ℝ) = 0 from hbz)
  have hc : q.imJ = 0 := by
    exact_mod_cast (show ((q.imJ : ℚ) : ℝ) = 0 from hcz)
  have hd : q.imK = 0 := by
    exact_mod_cast (show ((q.imK : ℚ) : ℝ) = 0 from hdz)
  exact (by decide : ¬ IsUnit (0 : ℤ)) (h 0 (by simp [ha]) (by simp [hb])
    (by simp [hc]) (by simp [hd]))

/-- Every primitive preparation of squared height at most four attains the
compressed value, strictly below complete-endpoint success. -/
theorem low_height_strictly_below_full {q : ℍ[ℤ]} (hprim : primitive q)
    (hheight : Quaternion.normSq q ≤ 4) (n : ℕ) :
    let p := zeroResidueMass (n+2)
    let compressed := 1/2 + p*(2-3*p)/4
    let endpoint := 1-(1-p)^2/2
    let read := fun o : ℍ[ℝ] → ProjectiveReadout ℝ => o (realify (rationalProbe q))
    (∀ D : ProjectiveReadout ℝ → Bool, wordSuccess n read D ≤ compressed) ∧
    (∃ D : ProjectiveReadout ℝ → Bool, wordSuccess n read D = compressed) ∧
    compressed < endpoint := by
  have h := (word_real_single_probe_optimum (primitive_nonzero hprim) n).2
  have hlarge : ¬ (realCommonGroup (realify (rationalProbe q))).card ≤ 2 := by
    rw [realProbeGroup]
    rcases primitive_low_height_common_group hprim hheight with h₃ | h₁₂
    · simp [h₃]
    · simp [h₁₂]
  simp only [hlarge, ite_false] at h
  refine ⟨h.1,h.2,?_⟩
  have positive : 0 < zeroResidueMass (n+2) := by
    rw [show n+2 = (n+1)+1 from rfl, zeroResidueMass]
    linarith [zeroResidueMass_succ_bounds n]
  nlinarith [sq_nonneg (zeroResidueMass (n+2))]

/-- The one-preparation complete-endpoint optimum first occurs at primitive
squared height five, for all depths compared to one. -/
theorem sharp_primitive_height (n : ℕ) :
    let p := zeroResidueMass (n+2)
    let endpoint := 1-(1-p)^2/2
    IsLeast {height : ℤ | ∃ q : ℍ[ℤ], primitive q ∧ Quaternion.normSq q = height ∧
      ∃ D : ProjectiveReadout ℝ → Bool,
        wordSuccess n (fun o => o (realify (rationalProbe q))) D = endpoint} 5 := by
  refine ⟨?_,?_⟩
  · refine ⟨⟨2,1,0,0⟩,?_,by decide,?_⟩
    · intro d _ hd _ _
      exact isUnit_of_dvd_one hd
    · exact (norm_five_word_optimum n).2
  · intro h hh
    obtain ⟨q,hprim,rfl,D,hD⟩ := hh
    by_contra! hheight
    have hs := low_height_strictly_below_full hprim (by omega) n
    exact (not_lt_of_ge (hD ▸ hs.1 D)) hs.2.2

/-- The height-five preparation yields 32 different projective readings on the
64 elementary addresses, with exactly two addresses in each output fiber. -/
theorem height_five_output_count :
    (Set.range fun p : Fin 8 × Fin 8 => realReadoutInclusion
      (signQuotient (normFiveNativeOutput p))).ncard = 32 := by
  classical
  let address : Finset (Fin 8 × Fin 8) := Finset.univ
  let output := fun p : Fin 8 × Fin 8 =>
    realReadoutInclusion (signQuotient (normFiveNativeOutput p))
  have hset : Set.range output = ↑(address.image output) := by
    simp [address, Finset.coe_image]
  rw [show (fun p : Fin 8 × Fin 8 => realReadoutInclusion
    (signQuotient (normFiveNativeOutput p))) = output from rfl, hset, Set.ncard_coe_finset]
  have hcard (z) (hz : z ∈ address.image output) :
      (address.filter fun p => output p = z).card = 2 := by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz
    have hval (p : Fin 8 × Fin 8) :
        output p = output q ↔ sameProjectiveClass (normFiveNativeOutput q) (normFiveNativeOutput p) := by
      rw [eq_comm]
      change (realReadoutInclusion _ = realReadoutInclusion _) ↔ _
      rw [realReadoutInclusion.injective.eq_iff]
      change Quotient.mk (signSetoid ℚ) (normFiveNativeOutput q) =
        Quotient.mk (signSetoid ℚ) (normFiveNativeOutput p) ↔ _
      rw [Quotient.eq]
      simp only [sameProjectiveClass, decide_eq_true_eq]
      rfl
    simpa only [address,hval] using normFive_native_output_fiber_two q
  have h : 64 = (address.image output).card * 2 := by
    calc
      64 = address.card := by simp [address]
      _ = ∑ b ∈ address.image output, (address.filter fun p => output p = b).card :=
        Finset.card_eq_sum_card_image output address
      _ = ∑ _b ∈ address.image output, 2 := Finset.sum_congr rfl hcard
      _ = (address.image output).card * 2 := by simp
  omega

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.SharpPrimitiveHeight
