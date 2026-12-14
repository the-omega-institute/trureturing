/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/ShortIntegerProbes
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Primitive integer quaternion heights and their possible common Hurwitz groups. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber
import Mathlib.Tactic.Linarith

/-!
Omega original.

The first four squared heights can realize only the common-group orders three
and twelve. The quaternion with coordinates (2,1,0,0) has squared height five
and common-group order two. Its native single-gate readings come in pairs.
-/

open Finset
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction (twoSided)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.ShortIntegerProbes

def normFiveProbe : ℍ[ℚ] := ⟨2,1,0,0⟩

def normFiveOutput (p : Side × Side) : ℍ[ℚ] :=
  twoSided (projectiveHurwitz p.1) (projectiveHurwitz p.2) normFiveProbe

def normFiveNativeOutput (p : Fin 8 × Fin 8) : ℍ[ℚ] :=
  normFiveOutput (Sum.inr p.1,Sum.inr p.2)

/-- No axis-bearing route shares the height-five output of a one-step route. -/
theorem normFive_separates_native_support : ∀ (p : Side × Side) (q : Fin 8 × Fin 8),
    (isAxisClass p.1 || isAxisClass p.2) →
    sameProjectiveClass (normFiveOutput p) (normFiveNativeOutput q) = false := by
  decide +kernel

/-- Exactly 32 distinct projective outputs occur among the 64 elementary addresses. -/
theorem normFive_native_output_fiber_two : ∀ p : Fin 8 × Fin 8,
    (univ.filter (fun q : Fin 8 × Fin 8 =>
      sameProjectiveClass (normFiveNativeOutput p) (normFiveNativeOutput q))).card = 2 := by
  decide +kernel

def primitive (q : ℍ[ℤ]) : Prop :=
  ∀ d : ℤ, d ∣ q.re → d ∣ q.imI → d ∣ q.imJ → d ∣ q.imK → IsUnit d

private theorem scalar_range {x y z w : ℤ} (h : x^2+y^2+z^2+w^2 ≤ 4)
    (hprim : ¬ (2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w)) : -1 ≤ x ∧ x ≤ 1 := by
  have hl : -2 ≤ x := by
    by_contra hh
    have hx : x ≤ -3 := by omega
    have hprod := mul_nonneg (show 0 ≤ -3-x by omega) (show 0 ≤ -3-x by omega)
    nlinarith only [h,hx,hprod,sq_nonneg y,sq_nonneg z,sq_nonneg w]
  have hu : x ≤ 2 := by
    by_contra hh
    have hx : 3 ≤ x := by omega
    have hprod := mul_nonneg (show 0 ≤ x-3 by omega) (show 0 ≤ x-3 by omega)
    nlinarith only [h,hx,hprod,sq_nonneg y,sq_nonneg z,sq_nonneg w]
  have htwo : x ≠ 2 ∧ x ≠ -2 := by
    suffices hw : x^2 = 4 → False from ⟨fun he => hw (by rw [he]; norm_num),
      fun he => hw (by rw [he]; norm_num)⟩
    intro he
    have hy : y = 0 := by nlinarith only [h,he,sq_nonneg z,sq_nonneg w]
    have hz : z = 0 := by nlinarith only [h,he,sq_nonneg y,sq_nonneg w]
    have hw : w = 0 := by nlinarith only [h,he,sq_nonneg y,sq_nonneg z]
    have hx : 2 ∣ x := by
      have hr : (x-2)*(x+2) = 0 := by nlinarith only [he]
      have hx' : x = 2 ∨ x = -2 := by rcases mul_eq_zero.mp hr with h | h <;> omega
      rcases hx' with hx' | hx' <;> norm_num [hx']
    exact hprim ⟨hx,hy ▸ dvd_zero 2,hz ▸ dvd_zero 2,hw ▸ dvd_zero 2⟩
  omega

/-- Every primitive probe of squared norm at most four has coordinates in {-1, 0, 1}. -/
theorem primitive_coordinates_low_height {q : ℍ[ℤ]} (hp : primitive q) (h : Quaternion.normSq q ≤ 4) :
    q.re ∈ ({-1,0,1} : Set ℤ) ∧ q.imI ∈ ({-1,0,1} : Set ℤ) ∧
      q.imJ ∈ ({-1,0,1} : Set ℤ) ∧ q.imK ∈ ({-1,0,1} : Set ℤ) := by
  have hbound : q.re^2+q.imI^2+q.imJ^2+q.imK^2 ≤ 4 := by
    simpa [Quaternion.normSq_def', pow_two] using h
  have h2 : ¬ (2 ∣ q.re ∧ 2 ∣ q.imI ∧ 2 ∣ q.imJ ∧ 2 ∣ q.imK) := by
    rintro ⟨a,b,c,d⟩
    have hu : (2 : ℤ) ∣ 1 := isUnit_iff_dvd_one.mp (hp 2 a b c d)
    omega
  have h₀ := scalar_range hbound h2
  have h₁ : -1 ≤ q.imI ∧ q.imI ≤ 1 := scalar_range
    (by nlinarith only [hbound] : q.imI^2+q.re^2+q.imJ^2+q.imK^2 ≤ 4)
    (fun ⟨a,b,c,d⟩ => h2 ⟨b,a,c,d⟩)
  have h₂ : -1 ≤ q.imJ ∧ q.imJ ≤ 1 := scalar_range
    (by nlinarith only [hbound] : q.imJ^2+q.re^2+q.imI^2+q.imK^2 ≤ 4)
    (fun ⟨a,b,c,d⟩ => h2 ⟨b,c,a,d⟩)
  have h₃ : -1 ≤ q.imK ∧ q.imK ≤ 1 := scalar_range
    (by nlinarith only [hbound] : q.imK^2+q.re^2+q.imI^2+q.imJ^2 ≤ 4)
    (fun ⟨a,b,c,d⟩ => h2 ⟨b,c,d,a⟩)
  simpa [Set.mem_insert_iff,Set.mem_singleton_iff] using
    (show (q.re = -1 ∨ q.re = 0 ∨ q.re = 1) ∧
        (q.imI = -1 ∨ q.imI = 0 ∨ q.imI = 1) ∧
        (q.imJ = -1 ∨ q.imJ = 0 ∨ q.imJ = 1) ∧
        (q.imK = -1 ∨ q.imK = 0 ∨ q.imK = 1) by omega)

def rationalProbe (q : ℍ[ℤ]) : ℍ[ℚ] := ⟨q.re,q.imI,q.imJ,q.imK⟩

private def smallCoordinate (j : Fin 3) : ℤ := (j.val : ℤ) - 1

private theorem smallCoordinate_covers {x : ℤ} (hx : x ∈ ({-1,0,1} : Set ℤ)) :
    ∃ j, smallCoordinate j = x := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with h | h | h
  · exact ⟨0,h.symm⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨2,h.symm⟩

private def smallProbe (j : Fin 3 × Fin 3 × Fin 3 × Fin 3) : ℍ[ℤ] :=
  ⟨smallCoordinate j.1,smallCoordinate j.2.1,smallCoordinate j.2.2.1,smallCoordinate j.2.2.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem commonGroup_small : ∀ j : Fin 3 × Fin 3 × Fin 3 × Fin 3,
    (commonGroup (rationalProbe (smallProbe j))).card = 3 ∨
      (commonGroup (rationalProbe (smallProbe j))).card = 12 := by
  decide +kernel

/-- Integer probes of primitive squared norm at most four have common group of order three or twelve. -/
theorem primitive_low_height_common_group {q : ℍ[ℤ]} (hp : primitive q) (h : Quaternion.normSq q ≤ 4) :
    (commonGroup (rationalProbe q)).card = 3 ∨ (commonGroup (rationalProbe q)).card = 12 := by
  obtain ⟨ha,hb,hc,hd⟩ := primitive_coordinates_low_height hp h
  obtain ⟨a,ha⟩ := smallCoordinate_covers ha
  obtain ⟨b,hb⟩ := smallCoordinate_covers hb
  obtain ⟨c,hc⟩ := smallCoordinate_covers hc
  obtain ⟨d,hd⟩ := smallCoordinate_covers hd
  have hq : smallProbe (a,b,c,d) = q := Quaternion.ext _ _ ha hb hc hd
  simpa only [hq] using commonGroup_small (a,b,c,d)

/-- At height five the norm-five probe has precisely two conjugation matches. -/
theorem normFive_common_group : (commonGroup normFiveProbe).card = 2 := by
  decide +kernel

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.ShortIntegerProbes
