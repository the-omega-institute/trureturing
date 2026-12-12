/- GID: D5/S3/Topology/Measures/SphericalFourthLowerTailExtrema
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/SphericalFourthLowerTailExtrema
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp lower spherical tail probabilities at fixed fourth moment. -/

import D5.S3.Topology.Measures.SphericalFourthLowerTail
import Batteries.Tactic.OpenPrivate

/-! The lower strict and closed probability boundaries and their attainment. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace D5.S3.Topology.Measures.SphericalFourthLowerTailExtrema

open SphericalFourthTail SphericalFourthStrictTail SphericalFourthLowerTail

open private countFun integrable_countFun integral_countFun from
  D5.S3.Topology.Measures.SphericalFourthTail
open private strictCount strict_count_integral from D5.S3.Topology.Measures.SphericalFourthStrictTail

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

/-- Tail values of spherical laws with the specified scaled coordinate moment. -/
def Values {d : ℕ} (i : Fin d) (f : Measure (Fin d → ℝ) → ℝ) (c : ℝ) : Set ℝ :=
  {p | ∃ μ, SphereLaw μ ∧ (d : ℝ) * (∫ x, (x i) ^ 4 ∂μ) = c ∧ f μ = p}

private theorem orbit_mem {d : ℕ} {i : Fin d} {f : Measure (Fin d → ℝ) → ℝ} {c p : ℝ}
    (h : OrbitWitness i f c p) : p ∈ Values i f c := by
  obtain ⟨a, b, w, _, _, _, hμ, _, he, hp⟩ := h
  exact ⟨orbitMix (rootProfile a) (rootProfile b) w, hμ, he, hp⟩

private theorem glb_of_approx {s : Set ℝ} {r : ℝ} (hl : r ∈ lowerBounds s)
    (ha : ∀ ε > 0, ∃ p ∈ s, p < r + ε) : IsGLB s r := by
  refine ⟨hl, fun b hb => le_of_not_gt fun hlt => ?_⟩
  obtain ⟨p, hp, hlt'⟩ := ha (b - r) (sub_pos.mpr hlt)
  exact (not_lt_of_ge (hb hp)) (by linarith)

private theorem sphere_simplex {d : ℕ} {μ : Measure (Fin d → ℝ)} (h : SphereLaw μ) :
    ∀ᵐ x ∂μ, simplex (squared x) :=
  h.sphere.mono fun _ hx => ⟨fun _ => sq_nonneg _, hx⟩

private theorem support_integral {d : ℕ} {μ : Measure (Fin d → ℝ)} {i : Fin d}
    (h : SphereLaw μ) {c a b : ℝ} (hc : (d : ℝ) * (∫ x, (x i) ^ 4 ∂μ) = c)
    {k : (Fin d → ℝ) → ℝ} (hk : Integrable k μ)
    (hle : ∀ᵐ x ∂μ, a + b * (fourthSum x - c) ≤ k x) :
    a ≤ (∫ x, k x ∂μ) ∧
    ((∫ x, k x ∂μ) = a → ∀ᵐ x ∂μ, a + b * (fourthSum x - c) = k x) := by
  let := h.probability
  have hdif : Integrable (fun x => fourthSum x - c) μ :=
    (integrable_fourthSum h).sub (integrable_const c)
  have hi := (integrable_const a).add (hdif.const_mul b)
  have hI : (∫ x, a + b * (fourthSum x - c) ∂μ) = a := by
    rw [integral_add (integrable_const a)
      (hdif.const_mul b),
      integral_const_mul, integral_sub (integrable_fourthSum h) (integrable_const c),
      integral_fourthSum h i, hc]
    simp
  exact ⟨hI ▸ integral_mono_ae hi hk hle,
    fun he => (integral_eq_iff_of_ae_le hi hk hle).mp (hI.trans he.symm)⟩

private theorem integrate_threshold {d : ℕ} {μ : Measure (Fin d → ℝ)} (h : SphereLaw μ)
    (i : Fin d) (t : ℝ) (strict : Bool) :
    let k (x : Fin d → ℝ) : ℝ :=
      if strict then (strictCount t (squared x)).card else (counted t (squared x)).card
    let p := if strict then strictTail μ i t else tail μ i t
    Integrable k μ ∧ (∫ x, k x ∂μ) = (d : ℝ) * p := by
  cases strict
  · exact ⟨integrable_countFun h t, integral_countFun h i t⟩
  · exact strict_count_integral h i t

private theorem moment_extreme_ae {d : ℕ} {μ : Measure (Fin d → ℝ)} {i : Fin d}
    (h : SphereLaw μ) {c : ℝ} (hc : (d : ℝ) * (∫ x, (x i) ^ 4 ∂μ) = c)
    (he : c = 1 / (d : ℝ) ∨ c = 1) :
    ∀ᵐ x ∂μ, energy (squared x) = c := by
  let := h.probability
  have hi := integrable_fourthSum h
  have hI := (integral_fourthSum h i).trans hc
  have hIC : (∫ _ : Fin d → ℝ, c ∂μ) = c := by simp
  cases he with
  | inl he =>
    have hle : ∀ᵐ x ∂μ, c ≤ fourthSum x := (sphere_simplex h).mono fun x hx => by
      rw [he, fourthSum_eq]
      exact (energy_range hx).1
    exact ((integral_eq_iff_of_ae_le (integrable_const c) hi hle).mp
      (hIC.trans hI.symm)).mono fun x hx => by simpa [fourthSum_eq] using hx.symm
  | inr he =>
    have hle : ∀ᵐ x ∂μ, fourthSum x ≤ c := (sphere_simplex h).mono fun x hx => by
      rw [he, fourthSum_eq]
      exact (energy_range hx).2
    exact ((integral_eq_iff_of_ae_le hi (integrable_const c) hle).mp
      (hI.trans hIC.symm)).mono fun x hx => by simpa [fourthSum_eq] using hx

private theorem closed_count_at_axis {d : ℕ} {μ : Measure (Fin d → ℝ)} (h : SphereLaw μ)
    (i : Fin d) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hc : (d : ℝ) * (∫ x, (x i) ^ 4 ∂μ) = 1) : tail μ i t = 1 / (d : ℝ) := by
  let := h.probability
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  have hae : countFun t =ᵐ[μ] fun _ => 1 := by
    filter_upwards [sphere_simplex h, moment_extreme_ae h hc (Or.inr rfl)] with x hx he
    obtain ⟨j, hj⟩ := (energy_eq_one_iff hx).mp he
    rw [countFun, hj, axis_closed_count j ht ht₁, Nat.cast_one]
  apply (eq_div_iff hd).mpr
  rw [mul_comm, ← integral_countFun h i, integral_congr_ae hae]
  simp

private theorem uniform_counts {d : ℕ} {μ : Measure (Fin d → ℝ)} (h : SphereLaw μ)
    (i : Fin d) {t : ℝ} (ht : t ≤ 1 / (d : ℝ))
    (hc : (d : ℝ) * (∫ x, (x i) ^ 4 ∂μ) = 1 / (d : ℝ)) :
    strictTail μ i t = (if t < 1 / (d : ℝ) then 1 else 0) ∧ tail μ i t = 1 := by
  let := h.probability
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  have hae : ∀ᵐ x ∂μ, squared x = fun _ => 1 / (d : ℝ) := by
    filter_upwards [sphere_simplex h, moment_extreme_ae h hc (Or.inl rfl)] with x hx he
    exact funext ((energy_eq_uniform_iff i.pos hx).mp he)
  constructor
  · have hq : (fun x => ((strictCount t (squared x)).card : ℝ)) =ᵐ[μ]
        fun _ => (if t < 1 / (d : ℝ) then (d : ℝ) else 0) := by
      filter_upwards [hae] with x hx
      rw [hx, uniform_strict_count]
      split <;> simp
    have hI := (strict_count_integral h i t).2
    rw [integral_congr_ae hq, integral_const, probReal_univ, one_smul] at hI
    by_cases hlt : t < 1 / (d : ℝ)
    · rw [ite_eq_left hlt] at hI ⊢
      exact mul_left_cancel₀ hd (by simpa using hI.symm)
    · rw [ite_eq_right hlt] at hI ⊢
      exact (mul_eq_zero.mp hI.symm).resolve_left hd
  · have hq : countFun t =ᵐ[μ] fun _ => (d : ℝ) := by
      filter_upwards [hae] with x hx
      rw [countFun, hx, uniform_closed_count ht]
    have hI := integral_countFun h i t
    rw [integral_congr_ae hq, integral_const, probReal_univ, one_smul] at hI
    exact mul_left_cancel₀ hd (by simpa using hI.symm)

/-- The two boundaries use the same low adjacent segments and cap, with separate
counts at the mean and terminal thresholds. The last parameter marks closed attainment. -/
inductive Boundary (d : ℕ) (t c : ℝ) : ℝ → ℝ → Prop → Prop
  | uniform (ht : t ≤ 1 / (d : ℝ)) (hc : c = 1 / (d : ℝ)) :
      Boundary d t c (if t < 1 / (d : ℝ) then 1 else 0) 1 True
  | lowAdjacent (j : ℕ) (ht : (d : ℝ) * t < 1) (hj : j + 1 < d)
      (hc : c ∈ Ioc (lowerEnergy d t j) (lowerEnergy d t (j + 1))) :
      Boundary d t c
        (((d : ℝ) - j - (c - lowerEnergy d t j) /
          (lowerEnergy d t (j + 1) - lowerEnergy d t j)) / (d : ℝ))
        (((d : ℝ) - j - (c - lowerEnergy d t j) /
          (lowerEnergy d t (j + 1) - lowerEnergy d t j)) / (d : ℝ)) False
  | lowFinal (ht : (d : ℝ) * t < 1) (hc : c ∈ Ioc (lowerEnergy d t (d - 1)) 1) :
      Boundary d t c (1 / (d : ℝ)) (1 / (d : ℝ)) True
  | mean (ht : t = 1 / (d : ℝ)) (hd : 1 < d) (hc : c ∈ Ioc (1 / (d : ℝ)) 1) :
      Boundary d t c (((c - 1 / (d : ℝ)) / (1 - 1 / (d : ℝ))) / (d : ℝ)) (1 / (d : ℝ)) True
  | high (ht : 1 / (d : ℝ) < t) (ht₁ : t < 1) :
      Boundary d t c
        (max 0 ((c - upperEnergy t (maxCount d t + 1)) /
          (1 - upperEnergy t (maxCount d t + 1))) / (d : ℝ))
        (max 0 ((c - upperEnergy t (maxCount d t + 1)) /
          (1 - upperEnergy t (maxCount d t + 1))) / (d : ℝ))
        (c < upperEnergy t (maxCount d t + 1) ∨ c = 1)
  | terminal (ht : t = 1) :
      Boundary d t c 0 (if c < 1 then 0 else 1 / (d : ℝ)) True

/-- A feasible moment lies on one of the stated lower boundary segments. -/
theorem boundary_exists {d : ℕ} (i : Fin d) {t c : ℝ} (ht₁ : t ≤ 1)
    (hc : c ∈ Icc (1 / (d : ℝ)) 1) :
    ∃ (p q : ℝ) (attained : Prop), Boundary d t c p q attained := by
  have hd₀ := i.pos
  have hd : 0 < (d : ℝ) := by exact_mod_cast hd₀
  rcases lt_or_eq_of_le ht₁ with ht₁ | ht₁
  · rcases lt_or_ge (1 / (d : ℝ)) t with ht | ht
    · exact ⟨_, _, _, .high ht ht₁⟩
    rcases lt_or_eq_of_le hc.1 with hcu | hcu
    · rcases lt_or_eq_of_le ht with hlt | he
      · have hdt : (d : ℝ) * t < 1 := by
          simpa [mul_comm] using (lt_div_iff₀ hd).mp hlt
        rcases lt_or_ge (lowerEnergy d t (d - 1)) c with hlast | hlast
        · exact ⟨_, _, _, .lowFinal hdt ⟨hlast, hc.2⟩⟩
        have h : ∃ j : ℕ, c ≤ lowerEnergy d t j := ⟨d - 1, hlast⟩
        have hJ : Nat.find h ≤ d - 1 := Nat.find_min' h hlast
        have hJpos : 0 < Nat.find h := by
          by_contra! e
          have hbad := Nat.find_spec h
          rw [Nat.eq_zero_of_le_zero e] at hbad
          exact (not_le_of_gt hcu) (by simpa [lowerEnergy] using hbad)
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hJpos.ne'
        have hjd : j + 1 < d := by omega
        have hlo : lowerEnergy d t j < c :=
          lt_of_not_ge (Nat.find_min h (by omega : j < Nat.find h))
        have hhi := Nat.find_spec h
        rw [hj] at hhi
        exact ⟨_, _, _, .lowAdjacent j hdt hjd ⟨hlo, hhi⟩⟩
      · have hd' : 1 < d := by
          by_contra! h
          have : d = 1 := by omega
          norm_num [this] at hcu
          linarith only [hcu, hc.2]
        exact ⟨_, _, _, .mean he hd' ⟨hcu, hc.2⟩⟩
    · exact ⟨_, _, _, .uniform ht hcu.symm⟩
  · exact ⟨_, _, _, .terminal ht₁⟩

private def profileCount {d : ℕ} (strict : Bool) (t : ℝ) (y : Fin d → ℝ) : Finset (Fin d) :=
  if strict then strictCount t y else counted t y

private def probability {d : ℕ} (strict : Bool) (i : Fin d) (t : ℝ)
    (μ : Measure (Fin d → ℝ)) : ℝ :=
  if strict then strictTail μ i t else tail μ i t

private theorem threshold_support {d : ℕ} (strict : Bool) (i : Fin d) {t c a b : ℝ}
    (hp : ∀ y : Fin d → ℝ, simplex y →
      a + b * (energy y - c) ≤ ((profileCount strict t y).card : ℝ)) :
    a / (d : ℝ) ∈ lowerBounds (Values i (probability strict i t) c) ∧
    ∀ μ, SphereLaw μ → (d : ℝ) * (∫ x, (x i) ^ 4 ∂μ) = c →
      (d : ℝ) * probability strict i t μ = a →
      ∀ᵐ x ∂μ, a + b * (energy (squared x) - c) =
        ((profileCount strict t (squared x)).card : ℝ) := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  have hs (μ : Measure (Fin d → ℝ)) (h : SphereLaw μ)
      (hc : (d : ℝ) * (∫ x, (x i) ^ 4 ∂μ) = c) :
      a ≤ (d : ℝ) * probability strict i t μ ∧
        ((d : ℝ) * probability strict i t μ = a →
          ∀ᵐ x ∂μ, a + b * (energy (squared x) - c) =
            ((profileCount strict t (squared x)).card : ℝ)) := by
    have hi : Integrable (fun x => ((profileCount strict t (squared x)).card : ℝ)) μ ∧
        (∫ x, ((profileCount strict t (squared x)).card : ℝ) ∂μ) =
          (d : ℝ) * probability strict i t μ := by
      cases strict
      · exact integrate_threshold h i t false
      · exact integrate_threshold h i t true
    have hle := (sphere_simplex h).mono fun x hx => hp (squared x) hx
    obtain ⟨h₁, h₂⟩ :=
      support_integral h hc hi.1 (by simpa only [fourthSum_eq] using hle)
    rw [hi.2] at h₁ h₂
    exact ⟨h₁, fun he => by simpa only [fourthSum_eq] using h₂ he⟩
  refine ⟨?_, fun μ h hc he => (hs μ h hc).2 he⟩
  rintro p ⟨μ, h, hc, rfl⟩
  exact (div_le_iff₀ hd).mpr (by simpa only [mul_comm] using (hs μ h hc).1)

private theorem count_low_positive {d : ℕ} (strict : Bool) {t : ℝ} {y : Fin d → ℝ}
    (hy : simplex y) (ht : (d : ℝ) * t < 1) :
    1 ≤ (profileCount strict t y).card := by
  obtain ⟨i, hi⟩ : ∃ i, t < y i := by
    by_contra! h
    have hsum : ∑ i, y i ≤ ∑ _i : Fin d, t := Finset.sum_le_sum fun i _ => h i
    simp [hy.2] at hsum
    linarith
  exact Finset.card_pos.mpr ⟨i, by cases strict <;> simp [profileCount, counted, strictCount,
    hi, hi.le]⟩

private theorem closed_count_mean_positive {d : ℕ} (i : Fin d) {y : Fin d → ℝ} (hy : simplex y) :
    1 ≤ (counted (1 / (d : ℝ)) y).card := by
  obtain ⟨j, hj⟩ : ∃ j, 1 / (d : ℝ) ≤ y j := by
    by_contra! h
    have hsum : ∑ j, y j < ∑ _j : Fin d, 1 / (d : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨i⟩) fun j _ => h j
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
    simp [hy.2, hd] at hsum
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

private theorem low_support {d j : ℕ} (strict : Bool) {t : ℝ}
    (hdt : (d : ℝ) * t < 1) (hj : j + 1 < d) {y : Fin d → ℝ} (hy : simplex y) :
    let L := lowerEnergy d t j
    let Δ := lowerEnergy d t (j + 1) - L
    let a := (d : ℝ) - j - (energy y - L) / Δ
    a ≤ ((profileCount strict t y).card : ℝ) ∧
      (strict = false → (counted t y).card < d → a < ((counted t y).card : ℝ)) := by
  let p := profileCount strict t y
  have hp : p.card ≤ d := by simpa using Finset.card_le_univ p
  have hs (i : Fin d) (hi : i ∈ Finset.univ \ p) : y i ≤ t := by
    have hn := (Finset.mem_sdiff.mp hi).2
    cases strict
    · exact (lt_of_not_ge (by simpa [p, profileCount, counted] using hn)).le
    · exact le_of_not_gt (by simpa [p, profileCount, strictCount] using hn)
  have hcard : (Finset.univ \ p).card = d - p.card := by
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ p)]
  obtain ⟨_, hle, hlt⟩ := low_adjacent_support hy hdt hj _ hs
  rw [hcard, Nat.cast_sub hp, sub_sub_cancel] at hle hlt
  refine ⟨hle, fun hstr hc => ?_⟩
  subst strict
  obtain ⟨i, hi⟩ : (Finset.univ \ p).Nonempty :=
    Finset.card_pos.mp (by rw [hcard]; exact Nat.sub_pos_of_lt hc)
  have hn := (Finset.mem_sdiff.mp hi).2
  exact hlt ⟨i, hi, lt_of_not_ge (by simpa [p, profileCount, counted] using hn)⟩

private theorem count_support_integral {d : ℕ} (strict : Bool) (i : Fin d) {t c a : ℝ}
    (h : ∀ y : Fin d → ℝ, simplex y → a ≤ ((profileCount strict t y).card : ℝ)) :
    a / (d : ℝ) ∈ lowerBounds (Values i (probability strict i t) c) :=
  (threshold_support strict i (b := 0) (fun y hy => by simpa using h y hy)).1

private theorem least_of_witness {d : ℕ} {i : Fin d} {f : Measure (Fin d → ℝ) → ℝ}
    {c p : ℝ} (hw : OrbitWitness i f c p) (hl : p ∈ lowerBounds (Values i f c)) :
    IsLeast (Values i f c) p := ⟨orbit_mem hw, hl⟩

private theorem low_segment {d j : ℕ} (i : Fin d) {t c : ℝ} (ht : 0 < t)
    (hdt : (d : ℝ) * t < 1) (hj : j + 1 < d)
    (hc : c ∈ Ioc (lowerEnergy d t j) (lowerEnergy d t (j + 1))) :
    let A := (d : ℝ) - j - (c - lowerEnergy d t j) /
      (lowerEnergy d t (j + 1) - lowerEnergy d t j)
    let p := A / (d : ℝ)
    IsLeast (Values i (fun μ => strictTail μ i t) c) p ∧
      IsGLB (Values i (fun μ => tail μ i t) c) p ∧
      ¬ IsLeast (Values i (fun μ => tail μ i t) c) p := by
  let L := lowerEnergy d t j
  let Δ := lowerEnergy d t (j + 1) - L
  let A := (d : ℝ) - j - (c - L) / Δ
  let p := A / (d : ℝ)
  have hΔ := knot_spacing hj hdt
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  have hline (e : ℝ) : A + (-(1 / Δ)) * (e - c) = (d : ℝ) - j - (e - L) / Δ := by
    dsimp [A]
    ring
  have hl (strict : Bool) := threshold_support strict i (a := A) (c := c)
    (b := -(1 / Δ)) (t := t) (fun y hy => by rw [hline]; exact (low_support strict hdt hj hy).1)
  change IsLeast _ p ∧ IsGLB _ p ∧ ¬ IsLeast _ p
  refine ⟨least_of_witness (low_adjacent_strict_orbits i ht.le hdt hj ⟨hc.1.le, hc.2⟩)
    (hl true).1, glb_of_approx (hl false).1 ?_, ?_⟩
  · intro ε hε
    obtain ⟨q, hq, hlt⟩ := low_adjacent_closed_orbits i ht hdt hj hc hε
    exact ⟨q, orbit_mem hq, hlt⟩
  · rintro ⟨⟨μ, hμ, hm, hval⟩, _⟩
    change tail μ i t = p at hval
    have he : (d : ℝ) * tail μ i t = A := by
      rw [hval, show p = A / (d : ℝ) from rfl, mul_div_cancel₀ _ hd.ne']
    have hae : countFun t =ᵐ[μ] fun _ => (d : ℝ) := by
      filter_upwards [sphere_simplex hμ, (hl false).2 μ hμ hm he] with x hx heq
      rw [hline] at heq
      have hcard : (counted t (squared x)).card = d := by
        apply le_antisymm (by simpa using Finset.card_le_univ (counted t (squared x)))
        apply le_of_not_gt
        intro hlt
        exact ((low_support false hdt hj hx).2 rfl hlt).ne heq
      rw [countFun, hcard]
    let := hμ.probability
    have h := integral_countFun hμ i t
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul, he] at h
    have hlt : A < (d : ℝ) := by
      dsimp [A, L]
      linarith only [Nat.cast_nonneg (α := ℝ) j, div_pos (sub_pos.mpr hc.1) hΔ]
    exact hlt.ne h.symm

private theorem high_segment {d : ℕ} (i : Fin d) {t c : ℝ} (ht : 1 / (d : ℝ) < t)
    (ht₁ : t < 1) (hc : c ∈ Icc (1 / (d : ℝ)) 1) :
    let M := upperEnergy t (maxCount d t + 1)
    let p := max 0 ((c - M) / (1 - M)) / (d : ℝ)
    IsLeast (Values i (fun μ => strictTail μ i t) c) p ∧
      IsGLB (Values i (fun μ => tail μ i t) c) p ∧
      (IsLeast (Values i (fun μ => tail μ i t) c) p ↔ c < M ∨ c = 1) := by
  let M := upperEnergy t (maxCount d t + 1)
  let A := (c - M) / (1 - M)
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  have ht₀ : 0 < t := (by positivity : 0 < 1 / (d : ℝ)).trans ht
  obtain ⟨a, ha, hae, hac⟩ := packed_cap_profile (d := d) ht₀
    (by simpa [mul_comm] using (div_lt_iff₀ hd).mp ht)
  have hM₁ : M < 1 := by simpa only [M, hae] using cap_energy_lt_one ha hac ht₁
  have hden := sub_pos.mpr hM₁
  have hline (e : ℝ) : A + (1 / (1 - M)) * (e - c) = (e - M) / (1 - M) := by
    dsimp only [A]
    ring
  have hs (strict : Bool) (y : Fin d → ℝ) (hy : simplex y) :
      (energy y - M) / (1 - M) ≤ ((profileCount strict t y).card : ℝ) ∧
      (strict = false → (counted t y).card = 0 → (energy y - M) / (1 - M) < 0) := by
    have hn {k : ℕ} (hk : 0 < k) : (energy y - M) / (1 - M) ≤ (k : ℝ) := by
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact ((div_le_iff₀ hden).mpr (by linarith [(energy_range hy).2])).trans hk'
    have hclosed (h : (counted t y).card = 0) : (energy y - M) / (1 - M) < 0 := by
      have hcap (j : Fin d) : y j < t := by
        apply lt_of_not_ge
        intro hj
        have hj' : j ∈ counted t y := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        exact (Finset.card_ne_zero_of_mem hj') h
      have he := (capped_energy hy ht₀ ht₁.le (fun j => (hcap j).le)).2 hcap
      exact div_neg_of_neg_of_pos (sub_neg.mpr he) hden
    refine ⟨?_, fun h h0 => hclosed h0⟩
    by_cases hk : 0 < (profileCount strict t y).card
    · exact hn hk
    have hz := Nat.eq_zero_of_not_pos hk
    rw [hz, Nat.cast_zero]
    cases strict
    · exact (hclosed hz).le
    · have hcap (j : Fin d) : y j ≤ t := by
        apply le_of_not_gt
        intro hj
        have hj' : j ∈ strictCount t y := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        exact (Finset.card_ne_zero_of_mem hj') hz
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (capped_energy hy ht₀ ht₁.le hcap).1) hden.le
  have hl (strict : Bool) := threshold_support strict i (a := A) (c := c)
    (b := 1 / (1 - M)) (t := t) (fun y hy => by rw [hline]; exact (hs strict y hy).1)
  have hzero (strict : Bool) := count_support_integral strict i (t := t) (c := c) (a := 0)
    (fun _ _ => Nat.cast_nonneg _)
  dsimp only
  change IsLeast _ (max 0 A / (d : ℝ)) ∧ IsGLB _ (max 0 A / (d : ℝ)) ∧
    (IsLeast _ (max 0 A / (d : ℝ)) ↔ c < M ∨ c = 1)
  rcases lt_or_ge c M with hlt | hge
  · have hmax : max 0 A = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) hden.le)
    rw [hmax, zero_div]
    have h₀ (s : Bool) : (0 : ℝ) ∈ lowerBounds (Values i (probability s i t) c) := by
      rw [← zero_div (d : ℝ)]
      exact hzero s
    have hc' := least_of_witness (high_zero_closed_orbits i ht hc.1 hlt) (h₀ false)
    have hstrict := high_strict_orbits i ht ht₁ hc
    change OrbitWitness i (fun μ => strictTail μ i t) c (max 0 A / (d : ℝ)) at hstrict
    rw [hmax, zero_div] at hstrict
    exact ⟨least_of_witness hstrict (h₀ true),
      hc'.isGLB, iff_of_true hc' (Or.inl hlt)⟩
  · have hmax : max 0 A = A := max_eq_right (div_nonneg (sub_nonneg.mpr hge) hden.le)
    rw [hmax]
    refine ⟨least_of_witness (hmax ▸ high_strict_orbits i ht ht₁ hc) (hl true).1,
      glb_of_approx (hl false).1 ?_, ?_⟩
    · intro ε hε
      obtain ⟨q, hq, hlt⟩ := high_final_closed_orbits i ht ht₁ ⟨hge, hc.2⟩ hε
      exact ⟨q, orbit_mem hq, hlt⟩
    · constructor
      · rintro ⟨⟨μ, hμ, hm, hval⟩, _⟩
        right
        by_contra! hc₁
        change tail μ i t = A / (d : ℝ) at hval
        have he : (d : ℝ) * tail μ i t = A := by
          rw [hval, mul_div_cancel₀ _ hd.ne']
        have hpos : ∀ᵐ x ∂μ, (1 : ℝ) ≤ countFun t x := by
          filter_upwards [sphere_simplex hμ, (hl false).2 μ hμ hm he] with x hx heq
          rw [hline] at heq
          have hnot : (counted t (squared x)).card ≠ 0 := by
            intro hz
            have hs' := (hs false (squared x) hx).2 rfl hz
            change _ = ((counted t (squared x)).card : ℝ) at heq
            rw [hz, Nat.cast_zero] at heq
            exact hs'.ne heq
          change (1 : ℝ) ≤ ((counted t (squared x)).card : ℝ)
          exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hnot)
        let := hμ.probability
        have hh := integral_mono_ae (integrable_const 1) (integrable_countFun hμ t) hpos
        rw [integral_const, probReal_univ, one_smul, integral_countFun hμ i, he] at hh
        have hc₁' := lt_of_le_of_ne hc.2 hc₁
        have hlt : A < 1 := (div_lt_iff₀ hden).mpr (by linarith only [hc₁'])
        exact (not_lt_of_ge hh) hlt
      · rintro (hlt | rfl)
        · exact (not_lt_of_ge hge hlt).elim
        · have hA : A = 1 := div_self hden.ne'
          have hbound := (hl false).1
          rw [hA] at hbound ⊢
          exact least_of_witness (axis_closed_orbit i ht₀ ht₁.le) hbound

private theorem strict_mean_support {d : ℕ} (i : Fin d) {c : ℝ} (hd : 1 < d) :
    let u := 1 / (d : ℝ)
    (((c - u) / (1 - u)) / (d : ℝ)) ∈
      lowerBounds (Values i (fun μ => strictTail μ i u) c) := by
  let u := 1 / (d : ℝ)
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hu : u < 1 := (div_lt_iff₀ (by positivity)).mpr (by simpa using hd')
  have hden := sub_pos.mpr hu
  refine (threshold_support true i (t := u) (a := (c - u) / (1 - u)) (b := 1 / (1 - u))
    (fun y hy => ?_)).1
  have hr : (c - u) / (1 - u) + (1 / (1 - u)) * (energy y - c) = (energy y - u) / (1 - u) := by ring
  rw [hr]
  change _ ≤ ((strictCount u y).card : ℝ)
  by_cases hk : (strictCount u y).card = 0
  · have hcap (j : Fin d) : y j ≤ u := by
      apply le_of_not_gt
      intro hj
      exact (Finset.card_ne_zero_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩ : j ∈ strictCount u y)) hk
    have hsum : energy y ≤ u := calc
      _ ≤ ∑ j, u * y j := Finset.sum_le_sum fun j _ => by
        simpa [pow_two] using mul_le_mul_of_nonneg_right (hcap j) (hy.1 j)
      _ = u := by rw [← Finset.mul_sum, hy.2, mul_one]
    rw [hk, Nat.cast_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsum) hden.le
  · have hk' : (1 : ℝ) ≤ (strictCount u y).card := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    exact ((div_le_iff₀ hden).mpr (by linarith [(energy_range hy).2])).trans hk'

/-- At every feasible fourth moment the strict lower probability is a least value,
the closed lower probability is a greatest lower bound, and the stated condition
is equivalent to its attainment. -/
theorem sharp_lower_tails {d : ℕ} (i : Fin d) {t c p q : ℝ} {attained : Prop}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hc : c ∈ Icc (1 / (d : ℝ)) 1)
    (h : Boundary d t c p q attained) :
    IsLeast (Values i (fun μ => strictTail μ i t) c) p ∧
    IsGLB (Values i (fun μ => tail μ i t) c) q ∧
    (IsLeast (Values i (fun μ => tail μ i t) c) q ↔ attained) := by
  cases h with
  | uniform hu he =>
    subst c
    have hs := least_of_witness (uniform_strict_orbit i t) (by
      rintro _ ⟨μ, hμ, hm, rfl⟩
      exact (uniform_counts hμ i hu hm).1.ge)
    have hC := least_of_witness (uniform_closed_orbit i hu) (by
      rintro _ ⟨μ, hμ, hm, rfl⟩
      exact (uniform_counts hμ i hu hm).2.ge)
    exact ⟨hs, hC.isGLB, iff_of_true hC trivial⟩
  | lowAdjacent j hdt hj hjc =>
    obtain ⟨hs, hC, hn⟩ := low_segment i ht hdt hj hjc
    exact ⟨hs, hC, iff_false_intro hn⟩
  | lowFinal hdt hlast =>
    have hlow (s : Bool) := count_support_integral s i (t := t) (c := c) (a := 1)
      (fun _ hy => by exact_mod_cast count_low_positive s hy hdt)
    have hs := least_of_witness (low_final_strict_orbits i ht.le hdt ⟨hlast.1.le, hlast.2⟩)
      (hlow true)
    have hC := least_of_witness (low_final_closed_orbits i ht ht₁ hdt.le (Or.inl hdt) hlast)
      (hlow false)
    exact ⟨hs, hC.isGLB, iff_of_true hC trivial⟩
  | mean he hd hcu =>
    subst t
    have hs := least_of_witness (mean_strict_orbits i hd hc) (strict_mean_support i hd)
    have hC := least_of_witness (mean_closed_orbits i hd hcu)
      (count_support_integral false i (fun _ hy => by
        change (1 : ℝ) ≤ ((counted _ _).card : ℝ)
        exact_mod_cast (closed_count_mean_positive i hy)))
    exact ⟨hs, hC.isGLB, iff_of_true hC trivial⟩
  | high hu ht₁ => exact high_segment i hu ht₁ hc
  | terminal he =>
    subst t
    have hzero (s : Bool) : (0 : ℝ) ∈ lowerBounds (Values i (probability s i 1) c) := by
      simpa only [zero_div] using count_support_integral s i (a := 0) (fun _ _ => Nat.cast_nonneg _)
    obtain ⟨hs, hC⟩ := terminal_orbits i hc
    refine ⟨least_of_witness hs (hzero true), ?_⟩
    by_cases hc₁ : c < 1
    · rw [ite_eq_left hc₁]
      have h := least_of_witness (hC hc₁) (hzero false)
      exact ⟨h.isGLB, iff_of_true h trivial⟩
    · rw [ite_eq_right hc₁]
      have hec := le_antisymm hc.2 (le_of_not_gt hc₁)
      subst c
      have h := least_of_witness (axis_closed_orbit i ht le_rfl) (by
        rintro _ ⟨μ, hμ, hm, rfl⟩
        exact (closed_count_at_axis hμ i ht le_rfl hm).ge)
      exact ⟨h.isGLB, iff_of_true h trivial⟩

end

end D5.S3.Topology.Measures.SphericalFourthLowerTailExtrema
