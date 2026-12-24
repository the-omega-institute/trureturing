/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual
   mirror-E: none(waiver:physical-conditionally-capped-sampler)
   anchors: []
   utility: none
   digest: Exact third-moment sharpness and the two residual single-site and zero-coin arithmetic margins from the capped transfer sector. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSeparation

open scoped BigOperators
noncomputable section
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual
open CapMixtureSeparation (moment)

/-- The exact cubic separating polynomial for every finite nonnegative weighted moment family. -/
theorem separator {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0≤w i) (hx : ∀ i, 0≤x i) (l : ℝ) :
    0≤moment w x 3 - 2*l*moment w x 2 + l^2*moment w x 1 := by
  have E : moment w x 3 - 2*l*moment w x 2 + l^2*moment w x 1 =
      ∑ i, w i * x i * (x i-l)^2 := by
    unfold moment
    rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_sub_distrib, ←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [E]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hw i) (hx i)) (sq_nonneg _)

/-- The general sharp lower bound on the third moment from the first two. -/
theorem third_lower_bound {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0≤w i) (hx : ∀ i, 0≤x i)
    (ha : 0<moment w x 1) :
    (moment w x 2)^2 / moment w x 1 ≤ moment w x 3 := by
  let a := moment w x 1
  let b := moment w x 2
  change 0<a at ha
  change b^2/a ≤ moment w x 3
  have h := separator w x hw hx (b/a)
  change 0 ≤ moment w x 3 - 2*(b/a)*b+(b/a)^2*a at h
  have e : 2*(b/a)*b-(b/a)^2*a=b^2/a := by field_simp [ha.ne']; ring
  linarith only [e,h]

/-- The two-point extremizer of the degree-three moment bound with compatible
first two moments. The physical cap-law attachment remains distinct. -/
theorem two_point_attains (a b : ℝ) (ha : 0<a) (hb : a^2≤b) (hle : b≤a) :
    ∃ w x : Fin 2 → ℝ, (∀ i, 0≤w i) ∧ (∀ i, 0≤x i ∧ x i≤1) ∧
       (∑ i, w i)=1 ∧ moment w x 1=a ∧ moment w x 2=b ∧ moment w x 3=b^2/a := by
  have hbp : 0<b := lt_of_lt_of_le (sq_pos_of_pos ha) hb
  refine ⟨![1-a^2/b,a^2/b], ![0,b/a], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · have hle1 : a^2/b ≤ 1 := (div_le_iff₀ hbp).mpr (by simpa using hb)
      simp; linarith only [hle1]
    · simp; positivity
  · intro i
    fin_cases i
    · norm_num
    · simp
      exact ⟨by positivity,(div_le_iff₀ ha).mpr (by simpa using hle)⟩
  · simp [Fin.sum_univ_two]
  all_goals
    simp [moment,Fin.sum_univ_two]
    field_simp [ha.ne',hbp.ne']

/-- Exact single-site margin of the normalized capped count weights. -/
theorem original_cap_margin_exact (m : ℝ) (hm : 3≤m) :
    let Z := 128*m*(m-1)*(m+2)
    let a := 576*(m-1)/Z
    let b := 324/Z
    b^2/(a+2*b) = 729/(64*m*(m-1)*(m+2)*(8*m+1)) := by
  dsimp
  have hm0 : m≠0 := by linarith
  have hm1 : m-1≠0 := by linarith
  have hm2 : m+2≠0 := by linarith
  have hm3 : 8*m+1≠0 := by linarith
  have hm4 : 72+m*576≠0 := by linarith
  field_simp [hm0,hm1,hm2,hm3,hm4]; ring_nf
  field_simp [hm4]; ring

/-- Exact mass outside the all-zero pattern in the literal capped sector. -/
theorem zero_coin_error (m : ℝ) (hm : 3≤m) :
    1 - m*(m-1)*(128*m-158)/(128*m*(m-1)*(m+2)) = 207/(64*(m+2)) := by
  have h0 : m≠0 := by linarith
  have h1 : m-1≠0 := by linarith
  have h2 : m+2≠0 := by linarith
  field_simp [h0,h1,h2]; ring

#print axioms separator
#print axioms third_lower_bound
#print axioms two_point_attains
#print axioms original_cap_margin_exact
#print axioms zero_coin_error
end D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSharpResidual
