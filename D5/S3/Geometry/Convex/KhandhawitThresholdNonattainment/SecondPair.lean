/- GID: D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/SecondPair
   generality: G
   mirror-B: D5/B/S3/Geometry/Convex/KhandhawitThresholdNonattainment/SecondPair
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The normalized hull and supporting contacts forced by threshold area equality are incompatible. -/

import D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment.HeightHull
import D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment.AreaContact

namespace D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment

noncomputable section

namespace SecondPair

open Set
open scoped BigOperators

private abbrev Plane := ℝ × ℝ

private def form (α β : ℝ) : Plane →ₗ[ℝ] ℝ :=
  α • LinearMap.fst ℝ ℝ ℝ + β • LinearMap.snd ℝ ℝ ℝ

@[simp] private theorem form_apply (α β : ℝ) (p : Plane) :
    form α β p = α * p.1 + β * p.2 := rfl

private def box (r t a b : ℝ) : Set Plane :=
  {p | r ≤ p.1 ∧ p.1 ≤ r + a ∧ t ≤ p.2 ∧ p.2 ≤ t + b}

/-- An attained maximum of projected differences, i.e. the directional width. -/
private def HasWidth (K : Set Plane) (f : Plane → ℝ) (w : ℝ) : Prop :=
  IsGreatest {v | ∃ p ∈ K, ∃ p' ∈ K, v = f p - f p'} w

/-- Proper lower supporting line with two distinct hull points on it. -/
private def ExposesEdge (K : Set Plane) (α β m : ℝ) : Prop :=
  (α ≠ 0 ∨ β ≠ 0) ∧
  (∀ p ∈ K, m ≤ form α β p) ∧
  (∃ p ∈ K, m < form α β p) ∧
  ∃ p ∈ K, ∃ p' ∈ K, p ≠ p' ∧ form α β p = m ∧ form α β p' = m

private theorem hull_ge {S : Set Plane} {f : Plane →ₗ[ℝ] ℝ} {m : ℝ}
    (h : ∀ p ∈ S, m ≤ f p) {p : Plane} (hp : p ∈ convexHull ℝ S) : m ≤ f p :=
  (convexHull_min (t := {v | m ≤ f v}) h (convex_halfSpace_ge f.isLinear m)) hp

/-- If the minimum on the generators is unique, so is the minimum on the hull. -/
private theorem eq_of_hull_min {S : Set Plane} {f : Plane →ₗ[ℝ] ℝ} {m : ℝ}
    {p v : Plane} (hp : p ∈ convexHull ℝ S) (hmin : f p = m)
    (hge : ∀ y ∈ S, m ≤ f y) (heq : ∀ y ∈ S, f y = m → y = v) : p = v := by
  classical
  obtain ⟨ι, _, w, pts, hw, hsum, hpts, hpSum⟩ :=
    mem_convexHull_iff_exists_fintype.mp hp
  have hmoment : ∑ i, w i * f (pts i) = m := by
    simpa only [map_sum, LinearMap.map_smul, smul_eq_mul, hmin] using congrArg f hpSum
  have hgap : ∑ i, w i * (f (pts i) - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmoment, hsum, one_mul,
      sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (hge _ (hpts i))))).1 hgap
  calc
    p = ∑ i, w i • pts i := hpSum.symm
    _ = ∑ i, w i • v := by
      apply Finset.sum_congr rfl
      intro i hi
      rcases mul_eq_zero.mp (hzero i hi) with h | h
      · simp [h]
      · rw [heq _ (hpts i) (sub_eq_zero.mp h)]
    _ = v := by rw [← Finset.sum_smul, hsum, one_smul]

private theorem lowerLeft_contact {K : Set Plane} {r t a b α β m : ℝ}
    (hR : box r t a b ⊆ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (he : ExposesEdge K α β m)
    (hc : ∃ p ∈ box r t a b, form α β p = m) : form α β (r, t) = m := by
  obtain ⟨p, hp, hpEq⟩ := hc
  have hcorner : (r, t) ∈ box r t a b :=
    ⟨le_rfl, le_add_of_nonneg_right ha, le_rfl, le_add_of_nonneg_right hb⟩
  apply le_antisymm _ (he.2.1 _ (hR hcorner))
  calc
    form α β (r, t) ≤ form α β p := by
      simp only [form_apply]
      exact add_le_add (mul_le_mul_of_nonneg_left hp.1 hα)
        (mul_le_mul_of_nonneg_left hp.2.2.1 hβ)
    _ = m := hpEq

/-- Conditional on the normalized consequences of both area equality clauses. -/
private theorem normalized_contradiction (a θ φ : ℝ) (T₁ : Plane) (r t : ℝ) (K : Set Plane)
    (ha₀ : 15 / 32 < a) (ha₁ : a < 1 / 2)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 12)
    (hθφ : θ < φ) (hφ₁ : φ < Real.pi / 6) (htan : 1 / 2 < Real.tan φ)
    (hbalance : 2 * Real.cos (Real.pi / 6 - θ) - 2 * (1 - a) * Real.cos θ =
      Real.sqrt 3 * a)
    (hcross : 2 * Real.sin φ = Real.cos (Real.pi / 6 - (φ - θ))) :
    let δ := φ - θ
    let s := Real.sin φ
    let c := Real.cos φ
    let D := Real.sin δ
    let C := Real.cos δ
    let k := Real.sqrt 3
    let b := (1 - a) / 2
    let L₁ : Plane := (0, 0)
    let L₂ : Plane := (c, -s)
    let T₂ : Plane := (T₁.1 + C / 2, T₁.2 - D / 2)
    let T₃ : Plane := (T₁.1 + (C + k * D) / 4, T₁.2 + (k * C - D) / 4)
    K = convexHull ℝ {L₁, L₂, T₁, T₃} →
    convexHull ℝ {T₁, T₂, T₃} ⊆ K →
    box r t a b ⊆ K →
    HasWidth K Prod.fst c ∧ HasWidth K Prod.snd s →
    (∀ α β m, ExposesEdge K α β m → ∃ p ∈ box r t a b, form α β p = m) →
    False := by
  intro δ s c D C k b L₁ L₂ T₂ T₃ hK hT hR hwidth hcontact
  have hπ := Real.pi_pos
  have hδ₀ : 0 < δ := by dsimp [δ]; linarith
  have hδφ : δ < φ := by dsimp [δ]; linarith
  have hk₀ : 0 ≤ k := Real.sqrt_nonneg _
  have hkSq : k ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hkLo : 5 / 3 < k :=
    (sq_lt_sq₀ (show (0 : ℝ) ≤ 5 / 3 by norm_num) hk₀).mp (by rw [hkSq]; norm_num)
  have hkHi : k < 7 / 4 :=
    (sq_lt_sq₀ hk₀ (show (0 : ℝ) ≤ 7 / 4 by norm_num)).mp (by rw [hkSq]; norm_num)
  have hcLo : k / 2 < c := by
    change Real.sqrt 3 / 2 < Real.cos φ
    rw [← Real.cos_pi_div_six]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hφ₁
  have hCLo : k / 2 < C := by
    change Real.sqrt 3 / 2 < Real.cos δ
    rw [← Real.cos_pi_div_six]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hδ₀.le (by linarith) (hδφ.trans hφ₁)
  have hc : 0 < c := by linarith
  have hC : 0 < C := by linarith
  have hD : 0 < D := Real.sin_pos_of_pos_of_lt_pi hδ₀ (by linarith)
  have hDs : D < s :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hδφ
  have hs : 0 < s := hD.trans hDs
  have hspan : (k * C + D) / 4 = s := by
    rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six] at hcross
    change 2 * s = (k / 2) * C + (1 / 2) * D at hcross
    linear_combination -hcross / 2

  have hverts : {L₁, L₂, T₁, T₃} ⊆ K := by
    rw [hK]
    exact subset_convexHull ℝ _
  have hL₁ : L₁ ∈ K := hverts (by simp)
  have hL₂ : L₂ ∈ K := hverts (by simp)
  have hT₂ : T₂ ∈ K := hT (subset_convexHull ℝ _ (by simp))
  have hT₃ : T₃ ∈ K := hverts (by simp)
  have hstrip (p : Plane) (hp : p ∈ K) : -s ≤ p.2 ∧ p.2 ≤ 0 := by
    have hlo : L₁.2 - p.2 ≤ s := hwidth.2.2 ⟨L₁, hL₁, p, hp, rfl⟩
    have hhi : p.2 - L₂.2 ≤ s := hwidth.2.2 ⟨p, hp, L₂, hL₂, rfl⟩
    change 0 - p.2 ≤ s at hlo
    change p.2 - (-s) ≤ s at hhi
    constructor <;> linarith
  have hrel : T₃.2 - T₂.2 = s := by
    change (T₁.2 + (k * C - D) / 4) - (T₁.2 - D / 2) = s
    linarith
  have hv₂ : T₂.2 = -s := by linarith [(hstrip _ hT₂).1, (hstrip _ hT₃).2]
  have hv₃ : T₃.2 = 0 := by linarith
  have hv₁ : -s < T₁.2 := by
    have hv₂' : T₁.2 - D / 2 = -s := hv₂
    linarith only [hv₂', hD]
  have hpin : T₂ = L₂ := by
    have hp : T₂ ∈ convexHull ℝ {L₁, L₂, T₁, T₃} := by simpa only [← hK] using hT₂
    apply eq_of_hull_min (f := LinearMap.snd ℝ ℝ ℝ) (m := -s) hp hv₂
    · intro p hp
      exact (hstrip p (hverts hp)).1
    · intro p hp hpEq
      change p.2 = -s at hpEq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · change (0 : ℝ) = -s at hpEq
        linarith
      · rfl
      · linarith
      · linarith

  let x := c - C / 2
  let d := s - D / 2
  let z := x + (C + k * D) / 4
  let q := Real.sin θ
  have hq : 0 < q := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith)
  have hx : 0 < x := by
    change 0 < c - C / 2
    linarith [show C ≤ 1 from Real.cos_le_one δ]
  have hd : 0 < d := by
    change 0 < s - D / 2
    linarith
  have hz : 0 < z := by
    change 0 < x + (C + k * D) / 4
    linarith [mul_nonneg hk₀ hD.le]
  have hT₁' : T₁ = (x, -d) := by
    have hu := congrArg Prod.fst hpin
    have hv := congrArg Prod.snd hpin
    change T₁.1 + C / 2 = c at hu
    change T₁.2 - D / 2 = -s at hv
    exact Prod.ext (show T₁.1 = c - C / 2 by linarith)
      (show T₁.2 = -(s - D / 2) by linarith)
  have hT₃' : T₃ = (z, 0) := by
    refine Prod.ext ?_ hv₃
    change T₁.1 + (C + k * D) / 4 = x + (C + k * D) / 4
    rw [show T₁.1 = x from congrArg Prod.fst hT₁']
  have hsub : s * C - c * D = q := by
    change Real.sin φ * Real.cos δ - Real.cos φ * Real.sin δ = Real.sin θ
    rw [← Real.sin_sub, show φ - δ = θ by dsimp [δ]; ring]
  have hF₁ : d * c - x * s = q / 2 := by
    dsimp only [d, x]
    linear_combination hsub / 2
  have hdet : d * C - x * D = q := by
    dsimp only [d, x]
    linear_combination hsub

  have h01 : L₁ ≠ T₁ := by
    intro h
    have hv := congrArg Prod.snd (h.trans hT₁')
    change (0 : ℝ) = -d at hv
    linarith
  have h03 : L₁ ≠ T₃ := by
    intro h
    have hu := congrArg Prod.fst (h.trans hT₃')
    change (0 : ℝ) = z at hu
    linarith
  have h12 : T₁ ≠ L₂ := by
    intro h
    have hv := congrArg Prod.snd h
    change T₁.2 = -s at hv
    linarith
  have htop : ExposesEdge K 0 (-1) 0 := by
    refine ⟨Or.inr (by norm_num), ?_, ⟨L₂, hL₂, ?_⟩, L₁, hL₁, T₃, hT₃, h03, ?_, ?_⟩
    · intro p hp
      simp only [form_apply, zero_mul, zero_add, neg_one_mul]
      linarith [(hstrip p hp).2]
    · change 0 < 0 * c + (-1) * (-s)
      simpa using hs
    · change 0 * 0 + (-1) * 0 = (0 : ℝ)
      ring
    · simp [hv₃]
  have hL₂F₁ : form d x L₂ = q / 2 := by
    change d * c + x * (-s) = q / 2
    linear_combination hF₁
  have hT₁F₁ : form d x T₁ = 0 := by
    rw [hT₁']
    change d * x + x * (-d) = 0
    ring
  have hL₂F₂ : form D C L₂ = -q := by
    change D * c + C * (-s) = -q
    linear_combination -hsub
  have hT₁F₂ : form D C T₁ = -q := by
    rw [hT₁']
    change D * x + C * (-d) = -q
    linear_combination -hdet
  have hleft : ExposesEdge K d x 0 := by
    refine ⟨Or.inl hd.ne', ?_, ⟨L₂, hL₂, ?_⟩,
      L₁, hL₁, T₁, hverts (by simp), h01, ?_, hT₁F₁⟩
    · rw [hK]
      intro p hp
      refine hull_ge (f := form d x) (m := 0) ?_ hp
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · change 0 ≤ d * 0 + x * 0
        simp
      · rw [hL₂F₁]
        linarith
      · exact hT₁F₁.ge
      · rw [hT₃']
        simpa using mul_nonneg hd.le hz.le
    · rw [hL₂F₁]
      linarith only [hq]
    · change d * 0 + x * 0 = 0
      ring
  have hlower : ExposesEdge K D C (-q) := by
    refine ⟨Or.inl hD.ne', ?_, ⟨L₁, hL₁, ?_⟩,
      T₁, hverts (by simp), L₂, hL₂, h12, hT₁F₂, hL₂F₂⟩
    · rw [hK]
      intro p hp
      refine hull_ge (f := form D C) (m := -q) ?_ hp
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · change -q ≤ D * 0 + C * 0
        simpa using neg_nonpos.mpr hq.le
      · exact hL₂F₂.ge
      · exact hT₁F₂.ge
      · rw [hT₃']
        simpa using le_trans (neg_nonpos.mpr hq.le) (mul_nonneg hD.le hz.le)
    · change -q < D * 0 + C * 0
      simpa using neg_neg_of_pos hq

  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have htr : t + b = 0 := by
    obtain ⟨p, hp, he⟩ := hcontact 0 (-1) 0 htop
    have htHi := (hstrip (r, t + b) (hR
      ⟨le_rfl, le_add_of_nonneg_right ha, le_add_of_nonneg_right hb, le_rfl⟩)).2
    have hpHi := hp.2.2.2
    simp only [form_apply, zero_mul, zero_add, neg_one_mul] at he
    exact le_antisymm htHi (by linarith)
  have hcorner₁ := lowerLeft_contact hR ha hb hd.le hx.le hleft (hcontact d x 0 hleft)
  have hcorner₂ := lowerLeft_contact hR ha hb hD.le hC.le hlower (hcontact D C (-q) hlower)
  change d * r + x * t = 0 at hcorner₁
  change D * r + C * t = -q at hcorner₂
  have hprod : q * (t + d) = 0 := by
    linear_combination d * hcorner₂ - D * hcorner₁ - t * hdet
  have ht : t + d = 0 := (mul_eq_zero.mp hprod).resolve_left hq.ne'
  have hbd : b = d := by linarith only [htr, ht]

  -- Exact inequalities from (37), tan φ > 1/2, and sine subtraction.
  have hcoef : 0 ≤ k - 2 * (1 - a) := by linarith only [hkLo, ha₀]
  have hbal : q + (k - 2 * (1 - a)) * Real.cos θ = k * a := by
    rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six] at hbalance
    change 2 * ((k / 2) * Real.cos θ + (1 / 2) * q) -
      2 * (1 - a) * Real.cos θ = k * a at hbalance
    linear_combination hbalance
  have hqLower : (2 - k) * (1 - a) ≤ q := by
    nlinarith only [hbal, mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hcoef]
  have hqBound : 1 / 8 < q := by
    have h₁ := mul_lt_mul_of_pos_right (show (1 : ℝ) / 4 < 2 - k by linarith)
      (show 0 < 1 - a by linarith)
    have h₂ := mul_lt_mul_of_pos_left (show (1 : ℝ) / 2 < 1 - a by linarith)
      (show (0 : ℝ) < 1 / 4 by norm_num)
    linarith only [hqLower, h₁, h₂]
  have hcTan : c < 2 * s := by
    rw [Real.tan_eq_sin_div_cos] at htan
    change (1 : ℝ) / 2 < s / c at htan
    linarith [(lt_div_iff₀ hc).mp htan]
  have hsBound : 4 / 9 < s := by
    have hcircle : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    by_contra! hs'
    have hc' : c ≤ 8 / 9 := by linarith
    have hsSq := (sq_le_sq₀ hs.le (by norm_num)).2 hs'
    have hcSq := (sq_le_sq₀ hc.le (by norm_num)).2 hc'
    nlinarith only [hsSq, hcSq, hcircle]
  have hDle : D ≤ s - c * q := by
    change Real.sin (φ - θ) ≤ s - c * Real.sin θ
    rw [Real.sin_sub]
    change s * Real.cos θ - c * q ≤ s - c * q
    linarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hs.le]
  have hcBound : 5 / 6 < c := by linarith only [hkLo, hcLo]
  have hcq : (5 : ℝ) / 48 < c * q := by
    have h₁ := mul_lt_mul_of_pos_right hcBound hq
    have h₂ := mul_lt_mul_of_pos_left hqBound (show (0 : ℝ) < 5 / 6 by norm_num)
    linarith only [h₁, h₂]
  have hbBound : b < 17 / 64 := by dsimp [b]; linarith
  have hdBound : 79 / 288 < d := by
    change 79 / 288 < s - D / 2
    linarith only [hsBound, hcq, hDle]
  linarith only [hbd, hbBound, hdBound]

end SecondPair

namespace ConditionalAreaSecondPair

open Set

private theorem box_eq (r t a b : ℝ) :
    AreaContact.box r t a b = SecondPair.box r t a b := by
  ext p
  change ((r ≤ p.1 ∧ p.1 ≤ r + a) ∧ (t ≤ p.2 ∧ p.2 ≤ t + b)) ↔
    (r ≤ p.1 ∧ p.1 ≤ r + a ∧ t ≤ p.2 ∧ p.2 ≤ t + b)
  simp only [and_assoc]

private theorem form_eq (α β : ℝ) (p : SecondPair.Plane) :
    SecondPair.form α β p = AreaContact.form α β p := rfl

private theorem normalized_contradiction_of_area_eq
    (a θ φ : ℝ) (T₁ : SecondPair.Plane) (r t : ℝ) (K : Set SecondPair.Plane)
    (ha₀ : 15 / 32 < a) (ha₁ : a < 1 / 2)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 12)
    (hθφ : θ < φ) (hφ₁ : φ < Real.pi / 6) (htan : 1 / 2 < Real.tan φ)
    (hbalance : 2 * Real.cos (Real.pi / 6 - θ) - 2 * (1 - a) * Real.cos θ =
      Real.sqrt 3 * a)
    (hcross : 2 * Real.sin φ = Real.cos (Real.pi / 6 - (φ - θ))) :
    let δ := φ - θ
    let s := Real.sin φ
    let c := Real.cos φ
    let D := Real.sin δ
    let C := Real.cos δ
    let k := Real.sqrt 3
    let b := (1 - a) / 2
    let L₁ : SecondPair.Plane := (0, 0)
    let L₂ : SecondPair.Plane := (c, -s)
    let T₂ : SecondPair.Plane := (T₁.1 + C / 2, T₁.2 - D / 2)
    let T₃ : SecondPair.Plane := (T₁.1 + (C + k * D) / 4, T₁.2 + (k * C - D) / 4)
    K = convexHull ℝ {L₁, L₂, T₁, T₃} →
    IsCompact K →
    Convex ℝ K →
    convexHull ℝ {T₁, T₂, T₃} ⊆ K →
    SecondPair.box r t a b ⊆ K →
    AreaContact.area K = (a * s + b * c) / 2 →
    False := by
  intro δ s c D C k b L₁ L₂ T₂ T₃ hHull hCompact hConvex hTriangle hRectangle hArea
  have hL₁ : L₁ ∈ K := by
    rw [hHull]
    exact subset_convexHull ℝ _ (by simp)
  have hL₂ : L₂ ∈ K := by
    rw [hHull]
    exact subset_convexHull ℝ _ (by simp)
  have ha : 0 < a := by linarith only [ha₀]
  have hb : 0 < b := by
    dsimp [b]
    linarith only [ha₁]
  have hAreaBox : AreaContact.box r t a b ⊆ K := by
    simpa only [box_eq] using hRectangle
  obtain ⟨hWidths, hContacts⟩ :=
    AreaContact.segment_widths_and_contacts_of_area_eq
      (r := r) (t := t) (a := a) (b := b) (c := c) (s := s)
      hCompact hConvex ha hb hAreaBox hL₁ hL₂ hArea
  refine SecondPair.normalized_contradiction a θ φ T₁ r t K ha₀ ha₁
    hθ₀ hθ₁ hθφ hφ₁ htan hbalance hcross hHull hTriangle hRectangle ?_ ?_
  · simpa only [AreaContact.HasWidth, SecondPair.HasWidth] using hWidths
  · intro α β m hEdge
    have hAreaEdge : AreaContact.ExposesEdge K α β m := by
      simpa only [AreaContact.ExposesEdge, SecondPair.ExposesEdge, form_eq] using hEdge
    simpa only [box_eq, form_eq] using hContacts α β m hAreaEdge

open MeasureTheory HeightHull

/-- The normalized contradiction consumes the height equality that determines the hull. -/
theorem integrated_height_hull_contradiction
    (a θ φ : ℝ) (T₁ : SecondPair.Plane) (r t : ℝ) (K : Set SecondPair.Plane)
    (ha₀ : 15 / 32 < a) (ha₁ : a < 1 / 2)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 12)
    (hθφ : θ < φ) (hφ₁ : φ < Real.pi / 6) (htan : 1 / 2 < Real.tan φ)
    (hbalance : 2 * Real.cos (Real.pi / 6 - θ) - 2 * (1 - a) * Real.cos θ =
      Real.sqrt 3 * a)
    (hcross : 2 * Real.sin φ = Real.cos (Real.pi / 6 - (φ - θ)))
    (hK : IsCompact K) (hConvex : Convex ℝ K)
    (hL₁ : (0, 0) ∈ K) (hL₂ : (Real.cos φ, -Real.sin φ) ∈ K)
    (hT : convexHull ℝ {T₁,
      (T₁.1 + Real.cos (φ - θ) / 2, T₁.2 - Real.sin (φ - θ) / 2),
      (T₁.1 + (Real.cos (φ - θ) + Real.sqrt 3 * Real.sin (φ - θ)) / 4,
        T₁.2 + (Real.sqrt 3 * Real.cos (φ - θ) - Real.sin (φ - θ)) / 4)} ⊆ K)
    (hR : SecondPair.box r t a ((1-a)/2) ⊆ K)
    (hArea : AreaContact.area K = (a * Real.sin φ + ((1-a)/2) * Real.cos φ) / 2)
    (hScalar : a * Real.sin φ + ((1-a)/2) * Real.cos φ =
      Real.cos (Real.pi / 6 - θ) / 2) : False := by
  have hHull : K = convexHull ℝ {(0,0), (Real.cos φ, -Real.sin φ), T₁,
      (T₁.1 + (Real.cos (φ - θ) + Real.sqrt 3 * Real.sin (φ - θ)) / 4,
        T₁.2 + (Real.sqrt 3 * Real.cos (φ - θ) - Real.sin (φ - θ)) / 4)} := by
    have h := HeightHull.normalized_height_hull_eq a θ φ T₁ r t K ha₀ ha₁
      hθ₀ hθ₁ hK hConvex
    apply h
    · exact hL₁
    · exact hL₂
    · simpa only [SecondPair.form_apply] using hT
    · simpa only [HeightHull.area, AreaContact.area, SecondPair.box, Prod.fst, Prod.snd] using hR
    · simpa only [HeightHull.area, AreaContact.area] using hArea
    · exact hScalar
  exact normalized_contradiction_of_area_eq a θ φ T₁ r t K ha₀ ha₁ hθ₀ hθ₁ hθφ hφ₁ htan
    hbalance hcross hHull hK hConvex hT hR hArea

end ConditionalAreaSecondPair

end

end D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment
