/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/AnchorPhaseGauge
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/AnchorPhaseGauge
   mirror-E: none(waiver:fixed-positive-metric-phase-gauge-converse)
   anchors: []
   utility: none
   digest: Three root-free anchor triangle equalities certify one common unit diagonal gauge for all entries of the locked nonzero recovery Gram. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
namespace RTAnchorGauge
local notation "𝒞" => starRingEnd ℂ
variable {ι : Type*}

/-- The Gram entries here are actual correlations after normalization. No
positivity, existence, or metric search follows from this phase-only theorem. -/
theorem anchor_triangle_iff_gauge
    (A C : ι → ι → ℂ) (o : ι)
    (hA : ∀ i, A i i = 1) (hC : ∀ i, C i i = 1)
    (ha : ∀ i j, A j i = 𝒞 (A i j)) (hc : ∀ i j, C j i = 𝒞 (C i j))
    (hn : ∀ i, A o i ≠ 0)
    (hm : ∀ i j, C i j * 𝒞 (C i j) = A i j * 𝒞 (A i j)) :
    (∀ i j, C o i * C i j * C j o = A o i * A i j * A j o) ↔
    ∃ u : ι → ℂ, u o = 1 ∧ (∀ i, u i * 𝒞 (u i) = 1) ∧
      ∀ i j, C i j = 𝒞 (u i) * u j * A i j := by
  constructor
  · intro h
    let r : ι → ℂ := fun i => C o i / A o i
    have hre (i : ι) : C o i = r i * A o i :=
      (div_mul_cancel₀ (C o i) (hn i)).symm
    have hback (i : ι) : C i o = 𝒞 (r i) * A i o := by
      rw [hc o i, hre i, map_mul, ← ha o i]
    have hnback (i : ι) : A i o ≠ 0 := by
      rw [ha o i]
      exact (map_ne_zero (𝒞)).mpr (hn i)
    have hunit (i : ι) : r i * 𝒞 (r i) = 1 := by
      dsimp [r]
      rw [map_div₀, div_mul_div_comm, hm, div_self]
      exact mul_ne_zero (hn i) ((map_ne_zero (𝒞)).mpr (hn i))
    refine ⟨r, by simp [r, hA, hC], hunit, ?_⟩
    intro i j
    have htriangle := h i j
    rw [hre i, hback j] at htriangle
    have hedge : r i * 𝒞 (r j) * C i j = A i j := by
      apply mul_right_cancel₀ (mul_ne_zero (hn i) (hnback j))
      linear_combination htriangle
    calc
      C i j = (r i * 𝒞 (r i)) * (r j * 𝒞 (r j)) * C i j := by
        rw [hunit i, hunit j, one_mul, one_mul]
      _ = 𝒞 (r i) * r j * (r i * 𝒞 (r j) * C i j) := by ring
      _ = _ := by rw [hedge]
  · rintro ⟨u,ho,hu,he⟩ i j
    rw [he o i,he i j,he j o,ho,map_one]
    calc
      _ = (u i*𝒞 (u i))*(u j*𝒞 (u j))*(A o i*A i j*A j o) := by ring
      _ = _ := by rw [hu i,hu j]; ring

/-- Full anchored converse with the unnormalized metric readout M. The given
positive s are the actual square roots of the diagonal intensities of M.
All square roots cancel from the three-edge input tests. -/
theorem unnormalized_anchor_iff_gauge
    (M C : ι → ι → ℂ) (o : ι) (s : ι → ℝ)
    (hs : ∀ i, 0 < s i)
    (hM : ∀ i, M i i = (s i:ℂ)^2) (hC : ∀ i, C i i = 1)
    (ha : ∀ i j, M j i = 𝒞 (M i j)) (hc : ∀ i j, C j i = 𝒞 (C i j))
    (hn : ∀ i, M o i ≠ 0)
    (hm : ∀ i j, C i j * 𝒞 (C i j) * ((s i:ℂ)^2*(s j:ℂ)^2) = M i j * 𝒞 (M i j)) :
    (∀ i j, C o i * C i j * C j o * ((s o:ℂ)^2*(s i:ℂ)^2*(s j:ℂ)^2) =
      M o i * M i j * M j o) ↔
    ∃ u : ι → ℂ, u o = 1 ∧ (∀ i, u i * 𝒞 (u i) = 1) ∧
      ∀ i j, C i j = 𝒞 (u i) * u j * (M i j / ((s i:ℂ)*(s j:ℂ))) := by
  let A := fun i j => M i j / ((s i:ℂ)*(s j:ℂ))
  have hsn (i : ι) : (s i:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (hs i))
  have hg (i) : A i i = 1 := by
    dsimp [A]
    rw [hM,pow_two, div_self (mul_ne_zero (hsn i) (hsn i))]
  have hga (i j) : A j i = 𝒞 (A i j) := by
    dsimp [A]
    rw [ha i j, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, mul_comm (s j:ℂ)]
  have hgn (i : ι) : A o i ≠ 0 := div_ne_zero (hn i) (mul_ne_zero (hsn o) (hsn i))
  have hgm (i j) : C i j * 𝒞 (C i j) = A i j * 𝒞 (A i j) := by
    dsimp [A]
    rw [map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,div_mul_div_comm]
    apply (eq_div_iff (by exact mul_ne_zero (mul_ne_zero (hsn i) (hsn j)) (mul_ne_zero (hsn i) (hsn j)))).mpr
    linear_combination hm i j
  change _ ↔ ∃ u : ι → ℂ, u o=1 ∧ (∀ i, u i*𝒞 (u i)=1) ∧
    ∀ i j, C i j=𝒞 (u i)*u j*A i j
  rw [←anchor_triangle_iff_gauge A C o hg hC hga hc hgn hgm]
  constructor <;> intro h i j
  · have hh := h i j
    dsimp [A]
    rw [div_mul_div_comm,div_mul_div_comm]
    have nz : ((s o:ℂ)*s i) * ((s i:ℂ)*s j) * ((s j:ℂ)*s o) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hsn o) (hsn i)) (mul_ne_zero (hsn i) (hsn j)))
        (mul_ne_zero (hsn j) (hsn o))
    apply (eq_div_iff nz).mpr
    linear_combination hh
  · have hh := h i j
    dsimp [A] at hh
    rw [div_mul_div_comm,div_mul_div_comm] at hh
    have nz : ((s o:ℂ)*s i) * ((s i:ℂ)*s j) * ((s j:ℂ)*s o) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hsn o) (hsn i)) (mul_ne_zero (hsn i) (hsn j)))
        (mul_ne_zero (hsn j) (hsn o))
    have hh' := (eq_div_iff nz).mp hh
    linear_combination hh'

#print axioms unnormalized_anchor_iff_gauge
end RTAnchorGauge
