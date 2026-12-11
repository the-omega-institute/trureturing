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
private theorem anchor_triangle_iff_gauge
    (A C : ι → ι → ℂ) (o : ι)
    (hA : ∀ i, A i i = 1) (hC : ∀ i, C i i = 1)
    (ha : ∀ i j, A j i = 𝒞 (A i j)) (hc : ∀ i j, C j i = 𝒞 (C i j))
    (hn : ∀ i j, A i j ≠ 0)
    (hm : ∀ i j, C i j * 𝒞 (C i j) = A i j * 𝒞 (A i j)) :
    (∀ i j, C o i * C i j * C j o = A o i * A i j * A j o) ↔
    ∃ u : ι → ℂ, u o = 1 ∧ (∀ i, u i * 𝒞 (u i) = 1) ∧
      ∀ i j, C i j = 𝒞 (u i) * u j * A i j := by
  constructor
  · intro h
    let r := fun i j => C i j / A i j
    have hre (i j) : C i j = r i j*A i j := by
      exact ((div_mul_cancel₀ (C i j) (hn i j))).symm
    have hrun (i j) : r i j * 𝒞 (r i j)=1 := by
      dsimp [r]
      rw [map_div₀,div_mul_div_comm,hm,div_self (mul_ne_zero (hn i j) (by rw [←ha i j]; exact hn j i))]
    have hrf (i j) : r j i = 𝒞 (r i j) := by
      change C j i / A j i = 𝒞 (C i j / A i j)
      rw [ha i j,hc i j,map_div₀]
    have ht (i j) : r o i*r i j*𝒞 (r o j) = 1 := by
      rw [←hrf o j]
      have hh := h i j
      rw [hre o i,hre i j,hre j o] at hh
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (hn o i) (hn i j)) (hn j o))
      linear_combination hh
    refine ⟨r o, by simp [r,hA,hC],hrun o,?_⟩
    intro i j
    rw [hre i j]
    have hxy : r i j = 𝒞 (r o i)*r o j := calc
      _ = (r o i*𝒞 (r o i))*(r o j*𝒞 (r o j))*r i j := by rw [hrun o i,hrun o j]; ring
      _ = (r o i*r i j*𝒞 (r o j))*(𝒞 (r o i)*r o j) := by ring
      _ = _ := by rw [ht,one_mul]
    rw [hxy]
  · rintro ⟨u,ho,hu,he⟩ i j
    rw [he o i,he i j,he j o,ho,map_one]
    calc
      _ = (u i*𝒞 (u i))*(u j*𝒞 (u j))*(A o i*A i j*A j o) := by ring
      _ = _ := by rw [hu i,hu j]; ring

/-- Full anchored converse with the unnormalized metric readout M. The given
positive s are the actual square roots of the diagonal intensities of M.
All square roots cancel from the three-edge input tests. -/
private theorem unnormalized_anchor_iff_gauge
    (M C : ι → ι → ℂ) (o : ι) (s : ι → ℝ)
    (hs : ∀ i, 0 < s i)
    (hM : ∀ i, M i i = (s i:ℂ)^2) (hC : ∀ i, C i i = 1)
    (ha : ∀ i j, M j i = 𝒞 (M i j)) (hc : ∀ i j, C j i = 𝒞 (C i j))
    (hn : ∀ i j, M i j ≠ 0)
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
  have hgn (i j) : A i j ≠ 0 := div_ne_zero (hn i j) (mul_ne_zero (hsn i) (hsn j))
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

/-- Literal cross-multiplied triangle test, with the metric's own diagonal
intensities and no square roots in the test. -/
def metricTriangle (M C : Fin 4 → Fin 4 → ℂ) (i j : Fin 4) : Prop :=
  C 0 i*C i j*C j 0*(M 0 0*M i i*M j j)=M 0 i*M i j*M j 0

set_option maxHeartbeats 1000000 in
/-- Three root-free checks certify all sixteen entries of the original
locked Gram, for a supplied positive metric with nonzero normalized edges.
No search for that metric or claim of RT stationarity is implicit. -/
theorem three_rootfree_metric_triangles (M C : Fin 4 → Fin 4 → ℂ) (s : Fin 4 → ℝ)
    (hs : ∀ i, 0 < s i)
    (hM : ∀ i, M i i = (s i:ℂ)^2) (hC : ∀ i, C i i = 1)
    (ha : ∀ i j, M j i = 𝒞 (M i j)) (hc : ∀ i j, C j i = 𝒞 (C i j))
    (hn : ∀ i j, M i j ≠ 0)
    (hm : ∀ i j, C i j * 𝒞 (C i j) * (M i i*M j j) = M i j * 𝒞 (M i j)) :
    (metricTriangle M C 1 2 ∧ metricTriangle M C 1 3 ∧ metricTriangle M C 2 3) ↔
    ∃ u : Fin 4 → ℂ, u 0 = 1 ∧ (∀ i, u i * 𝒞 (u i) = 1) ∧
      ∀ i j, C i j = 𝒞 (u i) * u j * (M i j / ((s i:ℂ)*(s j:ℂ))) := by
  have hms (i j) : C i j * 𝒞 (C i j) * ((s i:ℂ)^2*(s j:ℂ)^2) =
      M i j * 𝒞 (M i j) := by rw [←hM,←hM,hm]
  rw [←unnormalized_anchor_iff_gauge M C 0 s hs hM hC ha hc hn hms]
  have he (i j : Fin 4) : metricTriangle M C i j ↔
      C 0 i * C i j * C j 0 * ((s 0:ℂ)^2*(s i:ℂ)^2*(s j:ℂ)^2) =
      M 0 i * M i j * M j 0 := by simp only [metricTriangle,hM]
  refine ⟨?_, fun h => ⟨(he 1 2).mpr (h 1 2),(he 1 3).mpr (h 1 3),(he 2 3).mpr (h 2 3)⟩⟩
  rintro ⟨h12,h13,h23⟩ i j
  apply (he i j).mp
  have hl (k : Fin 4) : metricTriangle M C 0 k := by
    unfold metricTriangle
    rw [hC 0,hc 0 k,ha 0 k,one_mul]
    linear_combination M 0 0 * hm 0 k
  have hr (k : Fin 4) : metricTriangle M C k 0 := by
    unfold metricTriangle
    rw [hC 0,hc 0 k,ha 0 k,mul_one]
    linear_combination M 0 0 * hm 0 k
  have hd (k : Fin 4) : metricTriangle M C k k := by
    unfold metricTriangle
    rw [hC k,hc 0 k,ha 0 k,mul_one]
    linear_combination M k k * hm 0 k
  have rev (k l : Fin 4) (h : metricTriangle M C k l) : metricTriangle M C l k := by
    have hh := congrArg (𝒞 : ℂ → ℂ) h
    simp only [map_mul,←ha 0 0,←ha k k,←ha l l,
      ←hc 0 k,←hc k l,←hc l 0,←ha 0 k,←ha k l,←ha l 0] at hh
    unfold metricTriangle
    linear_combination hh
  fin_cases i <;> fin_cases j
  · exact hl 0
  · exact hl 1
  · exact hl 2
  · exact hl 3
  · exact hr 1
  · exact hd 1
  · exact h12
  · exact h13
  · exact hr 2
  · exact rev 1 2 h12
  · exact hd 2
  · exact h23
  · exact hr 3
  · exact rev 1 3 h13
  · exact rev 2 3 h23
  · exact hd 3

/-- The anchored physical gauge is directly read from the original edges. -/
theorem anchored_gauge_unique (A C : ι → ι → ℂ) (o : ι) (u : ι → ℂ)
    (ho : u o=1) (he : ∀ i j, C i j = 𝒞 (u i)*u j*A i j)
    (hn : ∀ i, A o i≠0) : ∀ i, u i = C o i / A o i := by
  intro i
  apply (eq_div_iff (hn i)).mpr
  simpa only [ho,map_one,one_mul] using (he o i).symm

#print axioms three_rootfree_metric_triangles
#print axioms anchored_gauge_unique
end RTAnchorGauge
