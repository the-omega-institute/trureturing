/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterTransitionSign
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterTransitionSign
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Deriv]
   utility: none
   digest: A strict scalar sign test for the weighted outer sampling threshold. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
import Mathlib.Analysis.Convex.Deriv

/-! The outer partial derivative at the attained inner slice is strictly
increasing in transformed depth. Its unique zero recovers the physical cap. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterTransitionSign

private theorem inner_cost_lower {α β γ a b : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (ha : a ∈ Ioo 0 b) (hb : b ≤ 1) :
    3 * β / (4 * a ^ 2 * (b - a)) ≤ transformedCost α β γ (a, b) := by
  have hbpos := ha.1.trans ha.2
  have hgap := sub_pos.mpr ha.2
  have ha₂ : 0 < 2 - a := by linarith [ha.2]
  have hb₂ : 0 < 2 - b := by linarith
  have hab₂ : 0 < 2 - a - b := by linarith [ha.2]
  have hden : 0 < a ^ 2 * (2 - a) * (b - a) * (2 - a - b) := by
    have := ha.1
    positivity
  have hnum : 0 ≤ (1 - a) ^ 2 + (1 - a) * (1 - b) + (1 - b) ^ 2 - (1 - a) - (1 - b) + 3 := by
    have ham : 0 ≤ 1 - a := by linarith [ha.2]
    have hbm : 0 ≤ 1 - b := by linarith
    nlinarith only [sq_nonneg ((1 - a) - 1 / 2), sq_nonneg ((1 - b) - 1 / 2), mul_nonneg ham hbm]
  have hdenle : a ^ 2 * (2 - a) * (b - a) * (2 - a - b) ≤ 4 * a ^ 2 * (b - a) := by
    have hprod : (2 - a) * (2 - a - b) ≤ (2 : ℝ) * 2 :=
      mul_le_mul (by linarith [ha.1]) (by linarith [ha.1, hbpos]) hab₂.le (by norm_num)
    calc
      _ = (2 - a) * (2 - a - b) * (a ^ 2 * (b - a)) := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hprod (mul_nonneg (sq_nonneg a) hgap.le)
        linarith only [h]
  have hβterm : 3 * β / (4 * a ^ 2 * (b - a)) ≤
      β * (((1 - b) ^ 2 + 3) / (a ^ 2 * (2 - a) * (b - a) * (2 - a - b))) := by
    rw [mul_comm 3 β, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hβ.le
    exact div_le_div₀ (by positivity) (by nlinarith [sq_nonneg (1 - b)]) hden hdenle
  exact hβterm.trans (by
    change β * (((1 - b) ^ 2 + 3) / (a ^ 2 * (2 - a) * (b - a) * (2 - a - b))) ≤
      α * ((((1 - b) ^ 2 + 3) / (2 * a ^ 2 * b * (2 - a - b))) +
        (((1 - a) ^ 2 + (1 - a) * (1 - b) + (1 - b) ^ 2 - (1 - a) - (1 - b) + 3) /
          (2 * a * b ^ 2 * (2 - a - b)))) + _ + _
    have ha₀ := ha.1
    have hleft : 0 ≤ α * ((((1 - b) ^ 2 + 3) / (2 * a ^ 2 * b * (2 - a - b))) +
        (((1 - a) ^ 2 + (1 - a) * (1 - b) + (1 - b) ^ 2 - (1 - a) - (1 - b) + 3) /
          (2 * a * b ^ 2 * (2 - a - b)))) := by positivity
    have hright : 0 ≤ γ * (((1 - a) ^ 2 + 3) / (b ^ 2 * (2 - b) * (b - a) * (2 - a - b))) := by
      positivity
    change _ ≤ _ + _ + γ * (((1 - a) ^ 2 + 3) / (b ^ 2 * (2 - b) * (b - a) * (2 - a - b)))
    linarith only [hleft, hright])

private theorem cost_differentiable {α β γ a b : ℝ} (ha : a ∈ Ioo 0 b) (hb : b ≤ 1) :
    DifferentiableAt ℝ (transformedCost α β γ) (a, b) := by
  have ha0 := ha.1
  have hb0 := ha.1.trans ha.2
  have hab := sub_pos.mpr ha.2
  have ha₂ : 0 < 2 - a := by linarith [ha.2]
  have hb₂ : 0 < 2 - b := by linarith
  have hab₂ : 0 < 2 - a - b := by linarith [ha.2]
  unfold transformedCost
  fun_prop (disch := positivity)

private theorem inner_slice_attains {α β γ b : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hb : b ∈ Ioc 0 1) :
    ∃ a ∈ Ioo 0 b, IsMinOn (fun x => transformedCost α β γ (x, b)) (Ioo 0 b) a := by
  let F := fun x => transformedCost α β γ (x, b)
  let K := 3 * β / 4
  let M := F (b / 2) + 1
  have hmid : b / 2 ∈ Ioo 0 b := ⟨by linarith [hb.1], by linarith [hb.1]⟩
  have hK : 0 < K := by dsimp [K]; positivity
  have hM : 0 < M := by
    have lower := inner_cost_lower hα hβ hγ hmid hb.2
    have := hmid.1
    have := sub_pos.mpr hmid.2
    have hpos : 0 < 3 * β / (4 * (b / 2) ^ 2 * (b - b / 2)) := by positivity
    change 0 < F (b / 2) + 1
    linarith [hpos.trans_le lower]
  let e := min (b / 4) (K / M)
  have he : 0 < e := lt_min (by linarith [hb.1]) (div_pos hK hM)
  have he₁ : e ≤ b / 4 := min_le_left ..
  have heM : e * M ≤ K := (le_div_iff₀ hM).mp (min_le_right ..)
  have hmid' : b / 2 ∈ Icc e (b - e) := ⟨by linarith [hb.1], by linarith [hb.1]⟩
  have hinc : Icc e (b - e) ⊆ Ioo 0 b := fun x hx =>
    ⟨he.trans_le hx.1, hx.2.trans_lt (by linarith)⟩
  have hcont : ContinuousOn F (Icc e (b - e)) := by
    intro x hx
    have hc := (cost_differentiable (α := α) (β := β) (γ := γ) (hinc hx) hb.2).continuousAt
    have hp : ContinuousAt (fun y : ℝ => (y, b)) x := by fun_prop
    exact (hc.comp (f := fun y : ℝ => (y, b)) hp).continuousWithinAt
  obtain ⟨a, ha, hm⟩ := isCompact_Icc.exists_isMinOn ⟨_, hmid'⟩ hcont
  refine ⟨a, hinc ha, fun x hx => ?_⟩
  by_cases h : x ∈ Icc e (b - e)
  · exact hm h
  have hxone : x ≤ 1 := hx.2.le.trans hb.2
  have hgap := sub_pos.mpr hx.2
  have hgOne : b - x ≤ 1 := by linarith [hx.1, hb.2]
  have hxa : x ^ 2 ≤ x := by
    nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr hxone)]
  have hxSq : x ^ 2 ≤ 1 := hxa.trans hxone
  have hdx : x ^ 2 * (b - x) ≤ x :=
    (mul_le_of_le_one_right (sq_nonneg x) hgOne).trans hxa
  have hdg : x ^ 2 * (b - x) ≤ b - x :=
    mul_le_of_le_one_left hgap.le hxSq
  have hd : x ^ 2 * (b - x) < e := by
    rcases lt_or_ge x e with hx' | hx'
    · exact hdx.trans_lt hx'
    · have hg : b - e < x := lt_of_not_ge (fun hxx => h ⟨hx', hxx⟩)
      exact hdg.trans_lt (by linarith)
  have hxpos := hx.1
  have hdpos : 0 < x ^ 2 * (b - x) := by positivity
  have hMx : M < K / (x ^ 2 * (b - x)) := (lt_div_iff₀ hdpos).mpr (by
    have hmul := mul_lt_mul_of_pos_right hd hM
    linarith only [hmul, heM])
  have hbound := inner_cost_lower hα hβ hγ hx hb.2
  have heq : K / (x ^ 2 * (b - x)) = 3 * β / (4 * x ^ 2 * (b - x)) := by
    dsimp [K]
    field_simp [hxpos.ne', hgap.ne']
  have hmidM : F (b / 2) < M := by dsimp [M]; linarith
  exact (hm hmid').trans ((hmidM.trans (hMx.trans_le (heq.symm ▸ hbound))).le)

private theorem inner_slice_unique {α β γ b : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hb : b ∈ Ioc 0 1) :
    ∃! a, a ∈ Ioo 0 b ∧ IsMinOn (fun x => transformedCost α β γ (x, b)) (Ioo 0 b) a := by
  let F := fun x => transformedCost α β γ (x, b)
  have hconv : StrictConvexOn ℝ (Ioo 0 b) F := by
    refine ⟨convex_Ioo .., ?_⟩
    intro a ha x hx hne θ η hθ hη hsum
    have ha' : (a, b) ∈ depthTriangle 1 := ⟨ha.1, ha.2, hb.2⟩
    have hx' : (x, b) ∈ depthTriangle 1 := ⟨hx.1, hx.2, hb.2⟩
    have hne' : (a, b) ≠ (x, b) := fun h => hne (congrArg Prod.fst h)
    have hh := (transformedCost_strictConvex hα hβ hγ).2 ha' hx' hne' hθ hη hsum
    have he : θ * b + η * b = b := by rw [← add_mul, hsum, one_mul]
    simpa only [F, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, he] using hh
  obtain ⟨a, ha, hm⟩ := inner_slice_attains hα hβ hγ hb
  exact ⟨a, ⟨ha, hm⟩, fun x hx => hconv.eq_of_isMinOn hx.2 hm hx.1 ha⟩

private theorem partial_first_zero {α β γ a b : ℝ} (ha : a ∈ Ioo 0 b) (hb : b ≤ 1)
    (hm : IsMinOn (fun x => transformedCost α β γ (x, b)) (Ioo 0 b) a) :
    fderiv ℝ (transformedCost α β γ) (a, b) ((1, 0) : ℝ × ℝ) = 0 := by
  have hslice : HasDerivAt (fun x => (x, b)) ((1, 0) : ℝ × ℝ) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
  have h := (cost_differentiable (α := α) (β := β) (γ := γ) ha hb).hasFDerivAt
  have he := (h.comp_hasDerivAt_of_eq a hslice rfl).deriv
  have hz := (hm.isLocalMin (Ioo_mem_nhds ha.1 ha.2)).deriv_eq_zero
  exact he.symm.trans hz

private theorem outer_partial_strict {α β γ a₁ b₁ a₂ b₂ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hb₁ : b₁ ∈ Ioo 0 1) (hb₂ : b₂ ∈ Ioo 0 1) (hb : b₁ < b₂)
    (ha₁ : a₁ ∈ Ioo 0 b₁) (ha₂ : a₂ ∈ Ioo 0 b₂)
    (hm₁ : IsMinOn (fun x => transformedCost α β γ (x, b₁)) (Ioo 0 b₁) a₁)
    (hm₂ : IsMinOn (fun x => transformedCost α β γ (x, b₂)) (Ioo 0 b₂) a₂) :
    fderiv ℝ (transformedCost α β γ) (a₁, b₁) ((0, 1) : ℝ × ℝ) <
      fderiv ℝ (transformedCost α β γ) (a₂, b₂) ((0, 1) : ℝ × ℝ) := by
  let F := transformedCost α β γ
  let z := fun r : ℝ => (a₁ + (a₂ - a₁) * r, b₁ + (b₂ - b₁) * r)
  let g := F ∘ z
  let d : ℝ × ℝ := (a₂ - a₁, b₂ - b₁)
  have hz0 : z 0 = (a₁, b₁) := by simp [z]
  have hz1 : z 1 = (a₂, b₂) := by simp [z]
  have hconst : StrictConvexOn ℝ (depthTriangle 1) F := transformedCost_strictConvex hα hβ hγ
  have hzMem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : z r ∈ depthTriangle 1 := by
    have h := hconst.1 (show (a₁, b₁) ∈ depthTriangle 1 from ⟨ha₁.1, ha₁.2, hb₁.2.le⟩)
      (show (a₂, b₂) ∈ depthTriangle 1 from ⟨ha₂.1, ha₂.2, hb₂.2.le⟩)
      (sub_nonneg.mpr hr.2) hr.1 (by ring : 1 - r + r = 1)
    have he : (1 - r) • ((a₁, b₁) : ℝ × ℝ) + r • ((a₂, b₂) : ℝ × ℝ) = z r := by
      apply Prod.ext <;> simp [z] <;> ring
    rwa [he] at h
  have hinj : Function.Injective z := by
    intro x y he
    have h := congrArg Prod.snd he
    change b₁ + (b₂ - b₁) * x = b₁ + (b₂ - b₁) * y at h
    exact mul_left_cancel₀ (sub_ne_zero.mpr hb.ne') (by linarith only [h])
  have hgConv : StrictConvexOn ℝ (Icc (0 : ℝ) 1) g := by
    refine ⟨convex_Icc .., ?_⟩
    intro x hx y hy hxy θ η hθ hη hsum
    have h := hconst.2 (hzMem hx) (hzMem hy) (hinj.ne hxy) hθ hη hsum
    have he : θ • z x + η • z y = z (θ • x + η • y) := by
      apply Prod.ext
      · change θ * (a₁ + (a₂ - a₁) * x) + η * (a₁ + (a₂ - a₁) * y) =
          a₁ + (a₂ - a₁) * (θ * x + η * y)
        linear_combination a₁ * hsum
      · change θ * (b₁ + (b₂ - b₁) * x) + η * (b₁ + (b₂ - b₁) * y) =
          b₁ + (b₂ - b₁) * (θ * x + η * y)
        linear_combination b₁ * hsum
    simpa only [he, g, Function.comp_apply] using h
  have hgD {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g (fderiv ℝ F (z r) d) r := by
    have hzDeriv : HasDerivAt z d r := by
      dsimp [z, d]
      simpa using (((hasDerivAt_id r).const_mul (a₂ - a₁)).const_add a₁).prodMk
        (((hasDerivAt_id r).const_mul (b₂ - b₁)).const_add b₁)
    obtain ⟨h₁, h₂, h₃⟩ := hzMem hr
    exact (cost_differentiable (α := α) (β := β) (γ := γ)
      ⟨h₁, h₂⟩ h₃).hasFDerivAt.comp_hasDerivAt r hzDeriv
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hm := hgConv.strictMonoOn_deriv (fun _ hr => (hgD hr).differentiableAt) h0 h1 zero_lt_one
  rw [(hgD h0).deriv, (hgD h1).deriv, hz0, hz1] at hm
  have hd : d = (a₂ - a₁) • ((1, 0) : ℝ × ℝ) + (b₂ - b₁) • ((0, 1) : ℝ × ℝ) := by
    apply Prod.ext <;> simp [d]
  have hL := partial_first_zero ha₁ hb₁.2.le hm₁
  have hR := partial_first_zero ha₂ hb₂.2.le hm₂
  change fderiv ℝ F (a₁, b₁) ((1, 0) : ℝ × ℝ) = 0 at hL
  change fderiv ℝ F (a₂, b₂) ((1, 0) : ℝ × ℝ) = 0 at hR
  rw [hd, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hL, hR] at hm
  simp only [smul_eq_mul, mul_zero, zero_add] at hm
  exact lt_of_mul_lt_mul_left hm (sub_nonneg.mpr hb.le)

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
  (weighted_outer_endpoint_criterion weightedCost)

private noncomputable def depthCoordinate (u : ℝ) : ℝ := 1 - Real.sqrt (1 - u)

private theorem physical_image_legal {a b : ℝ} (h : (a, b) ∈ depthTriangle 1) :
    (physicalDepth a, physicalDepth b) ∈ legalRatios := by
  obtain ⟨ha, hab, hb⟩ := h
  have hdiff : physicalDepth b - physicalDepth a = (b - a) * (2 - a - b) := by
    unfold physicalDepth
    ring
  refine ⟨mul_pos ha (by linarith), ?_, ?_⟩
  · exact sub_pos.mp (hdiff ▸ mul_pos (sub_pos.mpr hab) (by linarith))
  · unfold physicalDepth
    nlinarith only [sq_nonneg (1 - b)]

private theorem depth_coordinates_legal {z : ℝ × ℝ} (hz : z ∈ legalRatios) :
    (depthCoordinate z.1, depthCoordinate z.2) ∈ depthTriangle 1 := by
  have h1 : z.1 ≤ 1 := hz.2.1.le.trans hz.2.2
  have hA : Real.sqrt (1 - z.1) < 1 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by linarith [hz.1])
  have hAB := Real.sqrt_lt_sqrt (sub_nonneg.mpr hz.2.2) (sub_lt_sub_left hz.2.1 (1 : ℝ))
  exact ⟨sub_pos.mpr hA, sub_lt_sub_left hAB _, sub_le_self _ (Real.sqrt_nonneg _)⟩

private theorem physical_of_depth {r : ℝ} (hr : r ≤ 1) :
    physicalDepth (depthCoordinate r) = r := by
  unfold physicalDepth depthCoordinate
  nlinarith only [Real.sq_sqrt (sub_nonneg.mpr hr)]

/-- The sign of the outer partial at each attained inner slice locates the cap. -/
theorem weighted_outer_transition_sign {α : ℝ} :
    let readCost := fun input : ℝ × (ℝ × (ℝ × ℝ)) =>
      transformedCost α input.1 input.2.1 input.2.2
    ∀ {β γ : ℝ}, 0 ≤ γ → γ < α → 0 < β →
    let F := fun z => readCost (β, γ, z)
    ∃ X : ℝ → ℝ, ∃ bStar : ℝ,
      (∀ b ∈ Ioo 0 1, ∃! a, a ∈ Ioo 0 b ∧ IsMinOn (fun x => F (x, b)) (Ioo 0 b) a) ∧
      (∀ b ∈ Ioo 0 1, X b ∈ Ioo 0 b ∧ IsMinOn (fun a => F (a,b)) (Ioo 0 b) (X b)) ∧
      let G := fun b => fderiv ℝ F (X b,b) ((0,1) : ℝ × ℝ)
      bStar ∈ Ioo 0 1 ∧ G bStar = 0 ∧ StrictMonoOn G (Ioo 0 1) ∧
      ∀ t ∈ Ioc 0 1, ∀ z ∈ legalRatios,
        IsMinOn (fun z : ℝ × ℝ => weightedCost α β γ t z.1 z.2) legalRatios z →
        t * z.2 = min t (physicalDepth bStar) := by
  intro readCost β γ hγ hγα hβ
  dsimp only [readCost]
  let F := transformedCost α β γ
  have hα := hγ.trans hγα.le
  have hX (b : ℝ) : ∃ a, b ∈ Ioo 0 1 →
      a ∈ Ioo 0 b ∧ IsMinOn (fun x => F (x, b)) (Ioo 0 b) a := by
    by_cases hb : b ∈ Ioo 0 1
    · obtain ⟨a, ha, _⟩ := inner_slice_unique hα hβ hγ ⟨hb.1, hb.2.le⟩
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hb h).elim⟩
  choose X hX using hX
  obtain ⟨p, hp, _, hCap⟩ := weighted_outer_unique_transition hα hβ hγ
  have hp1 : p.1 ≤ 1 := hp.1.2.1.le.trans hp.1.2.2
  have hp2 : p.2 < 1 :=
    (weighted_outer_endpoint_criterion hα hβ hγ).2.2 hγα p hp
  let a := depthCoordinate p.1
  let b := depthCoordinate p.2
  have hz : (a, b) ∈ depthTriangle 1 := depth_coordinates_legal hp.1
  have hb : b ∈ Ioo 0 1 := ⟨hz.1.trans hz.2.1, sub_lt_self 1 (Real.sqrt_pos.2 (sub_pos.mpr hp2))⟩
  have hf (z : ℝ × ℝ) (hz : z ∈ depthTriangle 1) :
      weightedCost α β γ 1 (physicalDepth z.1) (physicalDepth z.2) = F z := by
    have hp' := (physical_image_legal hz).2.2
    simpa only [one_pow, one_mul, div_one] using
      weightedCost_eq_transformed hα hβ.le hγ (show (1 : ℝ) ∈ Ioc 0 1 by norm_num)
        hz.1 hz.2.1 hz.2.2 hp'
  have hmin : IsMinOn F (depthTriangle 1) (a, b) := by
    intro z hz'
    have h := hp.2 (physical_image_legal hz')
    have hl := hf (a,b) hz
    change weightedCost α β γ 1 (physicalDepth a) (physicalDepth b) = F (a,b) at hl
    rw [physical_of_depth hp1, physical_of_depth hp.1.2.2] at hl
    change weightedCost α β γ 1 p.1 p.2 ≤
      weightedCost α β γ 1 (physicalDepth z.1) (physicalDepth z.2) at h
    rw [hl, hf z hz'] at h
    exact h
  have ha : a ∈ Ioo 0 b := ⟨hz.1, hz.2.1⟩
  have hslice : IsMinOn (fun a => F (a, b)) (Ioo 0 b) a :=
    fun x hx => hmin (show (x,b) ∈ depthTriangle 1 from ⟨hx.1, hx.2, hb.2.le⟩)
  obtain ⟨x, hx, huniq⟩ := inner_slice_unique hα hβ hγ ⟨hb.1, hb.2.le⟩
  have he : X b = a := (huniq _ (hX _ hb)).trans (huniq _ ⟨ha, hslice⟩).symm
  have houter : IsMinOn (fun y => F (a,y)) (Ioo a 1) b :=
    fun y hy => hmin (show (a,y) ∈ depthTriangle 1 from ⟨ha.1, hy.1, hy.2.le⟩)
  have hD : HasDerivAt (fun y : ℝ => (a,y)) ((0,1) : ℝ × ℝ) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
  have hg := (cost_differentiable (α := α) (β := β) (γ := γ) ha hb.2.le).hasFDerivAt
  have hgD := (hg.comp_hasDerivAt_of_eq b hD rfl).deriv
  have hzero := (houter.isLocalMin (Ioo_mem_nhds ha.2 hb.2)).deriv_eq_zero
  refine ⟨X, b, fun y hy => inner_slice_unique hα hβ hγ ⟨hy.1, hy.2.le⟩,
    hX, hb, ?_, ?_, ?_⟩
  · rw [he]
    exact hgD.symm.trans hzero
  · intro b₁ hb₁ b₂ hb₂ hlt
    exact outer_partial_strict hα hβ hγ hb₁ hb₂ hlt
      (hX _ hb₁).1 (hX _ hb₂).1 (hX _ hb₁).2 (hX _ hb₂).2
  · intro t ht z hz' hm
    have h := hCap t ht z ⟨hz', hm⟩
    change t * z.2 = min t (physicalDepth (depthCoordinate p.2))
    rwa [physical_of_depth hp.1.2.2]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterTransitionSign
