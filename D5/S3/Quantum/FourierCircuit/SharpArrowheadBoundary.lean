/- GID: D5/S3/Quantum/FourierCircuit/SharpArrowheadBoundary
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/SharpArrowheadBoundary
   mirror-E: none(waiver:physical-cyclic-arrowhead-sharp-scalar-gate)
   anchors: []
   utility: none
   digest: The cyclic rank-three arrowhead row energies imply a sharp shear cap and an exact scalar feasibility boundary for the Bell trace test. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace D5.S3.Quantum.FourierCircuit.SharpArrowheadBoundary
noncomputable section
set_option maxHeartbeats 400000

def energy (δ l t m z : ℝ) : ℝ := (2*m*l+6*δ*(t*z))^2 + 27*(t*z)^2

theorem row_energy_structure (δ l t : ℝ) (m z n : Fin 4 → ℝ) (hl : l = 9/4+3*δ^2)
    (hnon : ∀ i, 0 ≤ n i)
    (hn : ∀ i, 3*(m i)^2+(z i)^2+n i=1)
    (hs : n 0+n 1+n 2+n 3=2)
    (he : ∀ i, 0 < n i → energy δ l t (m i) (z i) = l^2*n i/6)
    (htot : energy δ l t (m 0) (z 0)+energy δ l t (m 1) (z 1)+
      energy δ l t (m 2) (z 2)+energy δ l t (m 3) (z 3)
      = 4*l^2/3+12*l*t^2) : ∃ i, n i = 0 ∧ (∀ j, j ≠ i → 0 < n j) ∧
      3*(m i)^2+(z i)^2=1 ∧ energy δ l t (m i) (z i) = l^2+12*l*t^2 := by
  have hl0 : 0 < l := by nlinarith [sq_nonneg δ]
  have hi : ∀ i, n i < 1 := by
    intro i
    by_contra! h
    have hmi : m i=0 := by nlinarith [hn i, sq_nonneg (z i)]
    have hzi : z i=0 := by nlinarith [hn i, sq_nonneg (m i)]
    have hni : n i=1 := by simpa [hmi,hzi] using hn i
    have hqi := he i (by linarith)
    norm_num [hmi,hzi,hni,energy] at hqi
    nlinarith [sq_pos_of_pos hl0]
  have hpair : ∀ i j, i ≠ j → n i = 0 → 0 < n j := by
    intro i j hij h
    by_contra! h'
    have hz : n j = 0 := le_antisymm h' (hnon j)
    have h0 := hi 0
    have h1 := hi 1
    have h2 := hi 2
    have h3 := hi 3
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hij rfl
      | (first | change n 0 = 0 at h | change n 1 = 0 at h | change n 2 = 0 at h | change n 3 = 0 at h)
        (first | change n 0 = 0 at hz | change n 1 = 0 at hz | change n 2 = 0 at hz | change n 3 = 0 at hz)
        linarith only [h0,h1,h2,h3,hs,h,hz]
  by_cases h : ∃ i, n i=0
  · obtain ⟨i,hi⟩ := h
    refine ⟨i, hi, fun j hj => hpair i j (Ne.symm hj) hi, ?_, ?_⟩
    · linarith [hn i]
    fin_cases i
    · change n 0=0 at hi
      change energy δ l t (m 0) (z 0) = _
      have h1 := he 1 (hpair 0 1 (by decide) hi)
      have h2 := he 2 (hpair 0 2 (by decide) hi)
      have h3 := he 3 (hpair 0 3 (by decide) hi)
      linear_combination htot-h1-h2-h3-(l^2/6)*(hs-hi)
    · change n 1=0 at hi
      change energy δ l t (m 1) (z 1) = _
      have h0 := he 0 (hpair 1 0 (by decide) hi)
      have h2 := he 2 (hpair 1 2 (by decide) hi)
      have h3 := he 3 (hpair 1 3 (by decide) hi)
      linear_combination htot-h0-h2-h3-(l^2/6)*(hs-hi)
    · change n 2=0 at hi
      change energy δ l t (m 2) (z 2) = _
      have h0 := he 0 (hpair 2 0 (by decide) hi)
      have h1 := he 1 (hpair 2 1 (by decide) hi)
      have h3 := he 3 (hpair 2 3 (by decide) hi)
      linear_combination htot-h0-h1-h3-(l^2/6)*(hs-hi)
    · change n 3=0 at hi
      change energy δ l t (m 3) (z 3) = _
      have h0 := he 0 (hpair 3 0 (by decide) hi)
      have h1 := he 1 (hpair 3 1 (by decide) hi)
      have h2 := he 2 (hpair 3 2 (by decide) hi)
      linear_combination htot-h0-h1-h2-(l^2/6)*(hs-hi)
  · have hp : ∀ i, 0 < n i := fun i => lt_of_le_of_ne (hnon i) (by intro heq; exact h ⟨i,heq.symm⟩)
    have hz : 0 = l^2+12*l*t^2 := by
      linear_combination htot-he 0 (hp 0)-he 1 (hp 1)-he 2 (hp 2)-he 3 (hp 3)-(l^2/6)*hs
    nlinarith [sq_pos_of_pos hl0, mul_nonneg hl0.le (sq_nonneg t)]

theorem inactive_shear (δ l t m z u : ℝ) (hl : l=9/4+3*δ^2)
    (hu : u=9/4-δ^2) (hn : 3*m^2+z^2=1)
    (he : energy δ l t m z=l^2+12*l*t^2) :
    4*u*t^2 ≤ (3-u)^2 := by
  have hl0 : 0 < l := by nlinarith [sq_nonneg δ]
  have hs : 0 = (l*z-12*δ*t*m)^2 + (36*u*t^2-l^2)*m^2 := by
    unfold energy at he
    linear_combination he - (l^2+12*l*t^2)*hn + (36*t^2*m^2+12*t^2*z^2)*hl +
      -(36*t^2*m^2)*hu
  have hm : m ≠ 0 := by
    intro h
    have hz : l*z = 0 := by
      rw [h] at hs
      simp at hs
      nlinarith
    have hzz := (mul_eq_zero.mp hz).resolve_left hl0.ne'
    norm_num [h,hzz] at hn
  have hcap : 36*u*t^2 ≤ l^2 := by
    by_contra! hc
    have := mul_pos (sub_pos.mpr hc) (sq_pos_of_ne_zero hm)
    nlinarith [sq_nonneg (l*z-12*δ*t*m)]
  have hrel : l=3*(3-u) := by linarith
  rw [hrel] at hcap
  nlinarith

theorem exact_scalar_window (u : ℝ) (hu : 0 < u) (hmax : u ≤ 9/4) :
    (∃ x : ℝ, 0 ≤ x ∧ x < u/3 ∧
      4*u*x ≤ (3-u)^2 ∧ (u-1)*(9-u) ≤ 4*(6-u)*x) ↔
      u ≤ 9-3*Real.sqrt 6 := by
  have hd : 0 < 4*(6-u) := by linarith
  have he : 0 < 4*u := by positivity
  have hpoly : 0 ≤ u^2-18*u+27 ↔ u ≤ 9-3*Real.sqrt 6 := by
    have hr : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg _
    have hr2 : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by norm_num)
    have hp : 0 < 9+3*Real.sqrt 6-u := by linarith
    have hh : (9-3*Real.sqrt 6-u)*(9+3*Real.sqrt 6-u) = u^2-18*u+27 := by
      linear_combination -9*hr2
    rw [← hh, mul_nonneg_iff_of_pos_right hp]
    exact sub_nonneg
  rw [← hpoly]
  constructor
  · rintro ⟨x,hx,hp,hs,hg⟩
    have h₁ := mul_nonneg (sub_nonneg.mpr hg) he.le
    have h₂ := mul_nonneg (sub_nonneg.mpr hs) hd.le
    nlinarith only [h₁,h₂]
  · intro h
    by_cases h0 : u ≤ 1
    · refine ⟨0, le_rfl, by linarith, ?_, ?_⟩
      · simpa using sq_nonneg (3-u)
      · simpa using mul_nonpos_of_nonpos_of_nonneg (show u-1 ≤ 0 by linarith)
          (show 0 ≤ 9-u by linarith)
    · let x := (u-1)*(9-u)/(4*(6-u))
      have hx : x*(4*(6-u))=(u-1)*(9-u) := div_mul_cancel₀ _ hd.ne'
      have hnon : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le
      have hlt : x < u/3 := by
        apply (mul_lt_mul_iff_of_pos_right hd).mp
        rw [hx]
        have hq : u^2 ≤ (9/4)*u := by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hmax)]
        nlinarith only [hmax,hq]
      have hs : 4*u*x ≤ (3-u)^2 := by
        apply (mul_le_mul_iff_of_pos_right hd).mp
        calc
          (4*u*x)*(4*(6-u)) = (4*u)*((u-1)*(9-u)) := by
            linear_combination (4*u)*hx
          _ ≤ _ := by nlinarith only [h]
      exact ⟨x,hnon,hlt,hs,by linarith only [hx]⟩

/-- The bound depends on the actual split parameter, not a central interval. -/
theorem shear_from_rows (δ l t u : ℝ) (m z n : Fin 4 → ℝ)
    (hl : l=9/4+3*δ^2) (hu : u=9/4-δ^2)
    (hnon : ∀ i, 0 ≤ n i) (hn : ∀ i, 3*(m i)^2+(z i)^2+n i=1)
    (hs : n 0+n 1+n 2+n 3=2)
    (he : ∀ i, 0 < n i → energy δ l t (m i) (z i) = l^2*n i/6)
    (htot : energy δ l t (m 0) (z 0)+energy δ l t (m 1) (z 1)+
      energy δ l t (m 2) (z 2)+energy δ l t (m 3) (z 3)=4*l^2/3+12*l*t^2) :
    4*u*t^2 ≤ (3-u)^2 := by
  obtain ⟨i,_,_,hni,hei⟩ := row_energy_structure δ l t m z n hl hnon hn hs he htot
  exact inactive_shear δ l t (m i) (z i) u hl hu hni hei

/-- Above the cutoff the rank-three scalar constraints cannot coexist. -/
theorem branch_excluded (u t : ℝ) (hu : 0 < u) (hmax : u ≤ 9/4)
    (h : 9-3*Real.sqrt 6 < u) (hp : t^2 < u/3)
    (hs : 4*u*t^2 ≤ (3-u)^2) : ¬ (u-1)*(9-u) ≤ 4*(6-u)*t^2 := by
  intro hg
  have := (exact_scalar_window u hu hmax).mp ⟨t^2,sq_nonneg t,hp,hs,hg⟩
  linarith

theorem balanced_shear_attained :
    ∃ m : ℝ, 3*m^2+(0:ℝ)^2=1 ∧
      energy 0 (9/4) (1/4) m 0 = (9/4:ℝ)^2+12*(9/4)*(1/4)^2 ∧
      4*(9/4:ℝ)*(1/4)^2=(3-9/4)^2 := by
  let m := Real.sqrt (1/3)
  have hm : m^2=1/3 := Real.sq_sqrt (by norm_num)
  refine ⟨m, by nlinarith only [hm], ?_, by norm_num⟩
  unfold energy
  nlinarith only [hm]

/-- Orthogonality to the inactive row turns each active energy into the same
multiple of its off-plane norm. This identifies the signed orbit's planar
radius without assuming any site equivariance. -/
theorem active_plane_two_thirds (δ l t : ℝ) (m z n : Fin 4 → ℝ) (i : Fin 4)
    (hl : 0 < l) (hi : n i=0) (hp : ∀ j, j ≠ i → 0 < n j)
    (hn : ∀ j, 3*(m j)^2+(z j)^2+n j=1)
    (hs : n 0+n 1+n 2+n 3=2)
    (ho : ∀ j, j ≠ i → 3*m i*m j+z i*z j=0)
    (he : ∀ j, 0 < n j → energy δ l t (m j) (z j) = l^2*n j/6) :
    ∀ j, j ≠ i → n j=2/3 := by
  let K := energy δ l t (-(z i)/3) (m i)
  have hk : 0 ≤ K := by unfold K energy; positivity
  have hnorm : 3*(m i)^2+(z i)^2=1 := by linarith [hn i]
  have eqn : ∀ j, j ≠ i → 3*K*(1-n j)=l^2*n j/6 := by
    intro j hj
    let s := 3*(m i*z j-z i*m j)
    have hm : m j = -(z i)*s/3 := by
      dsimp [s]
      linear_combination (m i)*ho j hj - (m j)*hnorm
    have hz : z j = m i*s := by
      dsimp [s]
      linear_combination (z i)*ho j hj - (z j)*hnorm
    have hh := hn j
    rw [hm,hz] at hh
    have hss : s^2=3*(1-n j) := by
      linear_combination 3*hh - (s^2)*hnorm
    have hE : energy δ l t (m j) (z j) = s^2*K := by
      rw [hm,hz]
      unfold K energy
      ring
    have hh' := he j (hp j hj)
    rw [hE,hss] at hh'
    linear_combination hh'
  have same : ∀ j k, j ≠ i → k ≠ i → n j=n k := by
    intro j k hj hk'
    have hz : (3*K+l^2/6)*(n j-n k)=0 := by
      linear_combination eqn k hk' - eqn j hj
    have hpos : 0 < 3*K+l^2/6 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hpos.ne')
  intro j hj
  fin_cases i
  · have e1 := same j 1 hj (by decide)
    have e2 := same j 2 hj (by decide)
    have e3 := same j 3 hj (by decide)
    change n 0 = 0 at hi
    linarith
  · have e0 := same j 0 hj (by decide)
    have e2 := same j 2 hj (by decide)
    have e3 := same j 3 hj (by decide)
    change n 1 = 0 at hi
    linarith
  · have e0 := same j 0 hj (by decide)
    have e1 := same j 1 hj (by decide)
    have e3 := same j 3 hj (by decide)
    change n 2 = 0 at hi
    linarith
  · have e0 := same j 0 hj (by decide)
    have e1 := same j 1 hj (by decide)
    have e2 := same j 2 hj (by decide)
    change n 3 = 0 at hi
    linarith


end
end D5.S3.Quantum.FourierCircuit.SharpArrowheadBoundary
