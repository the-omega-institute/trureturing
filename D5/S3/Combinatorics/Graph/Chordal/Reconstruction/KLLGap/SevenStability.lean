/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenStability
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Near extremality transfers to an exact equiangular frame fit with explicit loss. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenAssignment
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenBudget
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenProjectedMean

/-! # Dimension-seven trace stability -/

namespace KLLChordalGap

open Matrix Finset
open scoped BigOperators

private theorem dot_symm7 (x y : Fin 7 → ℝ) : dot x y = dot y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

private theorem dot_neg7 (x y : Fin 7 → ℝ) : dot (-x) y = -dot x y := by
  simp only [dot, Pi.neg_apply, neg_mul, sum_neg_distrib]

private theorem dot_smul7 (r : ℝ) (x y : Fin 7 → ℝ) : dot x (r • y) = r * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem dot_frameMean7 {I : Type*} [Fintype I]
    (p : I → ℝ) (x : I → Fin 7 → ℝ) (y : Fin 7 → ℝ) :
    dot (frameMean p x) y = ∑ i, p i * dot (x i) y := by
  unfold dot frameMean
  simp_rw [sum_mul]
  rw [sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem normalize_pair_sum {I : Type*} [Fintype I]
    (ν : I → ℝ) (f : I → I → ℝ) (σ : ℝ) :
    (∑ i, ∑ j, (ν i/σ)*(ν j/σ)*f i j) =
      (∑ i, ∑ j, ν i*ν j*f i j)/σ^2 := by
  simp only [sum_div]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [div_mul_div_comm, pow_two, div_mul_eq_mul_div]

private theorem assigned_expected_dist {I : Type*} [Fintype I]
    (u x : I → Fin 7 → ℝ) (τ : I → ℝ) (j : I → Option (Fin 28))
    (Z : Fin 28 → Fin 7 → ℝ) (hτ : ∀ i, 0 ≤ τ i) (ht : ∑ i, τ i = 1)
    (hu : ∀ i, dot (u i) (u i) = 1) (hx : ∀ i, x i = u i ∨ x i = -u i)
    (hM : ∑ i ∈ univ.filter (fun i => j i = none), τ i ≤ 1/10900)
    (b : ℝ) (hb : 0 ≤ b)
    (hD : (∑ a, ∑ i, (if j i = some a then τ i else 0) *
      dot (x i - Z a) (x i - Z a)) ≤ ((12/25000 : ℝ)*b)^2) :
    ∃ q : I → Fin 7 → ℝ, (∀ i, q i = 0 ∨ ∃ a, q i = Z a ∨ q i = -Z a) ∧
      (∑ i, τ i * Real.sqrt (dot (u i-q i) (u i-q i))) ≤ (12/25000 : ℝ)*b + 1/10900 := by
  classical
  let q (i : I) : Fin 7 → ℝ :=
    (j i).elim 0 (fun a => if x i = u i then Z a else -Z a)
  have hq (i : I) : q i = 0 ∨ ∃ a, q i = Z a ∨ q i = -Z a := by
    unfold q
    cases j i with
    | none => exact Or.inl rfl
    | some a =>
      apply Or.inr
      use a
      change (if x i = u i then Z a else -Z a) = Z a ∨ _
      split <;> simp
  let T (i : I) : ℝ := (j i).elim 0 (fun a => Real.sqrt (dot (x i-Z a) (x i-Z a)))
  have hT (i : I) : 0 ≤ T i := by unfold T; cases j i <;> simp
  have hD' : (∑ i, τ i * (T i)^2) ≤ ((12/25000 : ℝ)*b)^2 := by
    have he (i : I) :
        τ i * (T i)^2 = ∑ a, (if j i = some a then τ i else 0) *
          dot (x i-Z a) (x i-Z a) := by
      unfold T
      cases hi : j i with
      | none => simp
      | some a =>
        simp only [Option.elim_some, Option.some.injEq, ite_mul, zero_mul,
          sum_ite_eq, mem_univ, if_true]
        rw [Real.sq_sqrt (show 0 ≤ dot (x i-Z a) (x i-Z a) from
          sum_nonneg fun k _ => mul_self_nonneg _)]
    simp only [he]
    rw [sum_comm]
    exact hD
  have hcs := sum_mul_sq_le_sq_mul_sq univ
    (fun i => Real.sqrt (τ i)) (fun i => Real.sqrt (τ i) * T i)
  have he (i : I) : Real.sqrt (τ i) * (Real.sqrt (τ i) * T i) = τ i * T i := by
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hτ i)]
  simp only [he, mul_pow, Real.sq_sqrt (hτ _), ht, one_mul] at hcs
  have hE : (∑ i, τ i * T i) ≤ (12/25000 : ℝ)*b := by
    apply (sq_le_sq₀ (sum_nonneg fun i _ => mul_nonneg (hτ i) (hT i)) (by positivity)).mp
    exact hcs.trans hD'
  refine ⟨q, hq, ?_⟩
  have hl (i : I) :
      Real.sqrt (dot (u i-q i) (u i-q i)) = T i + if j i = none then 1 else 0 := by
    unfold T q
    cases hi : j i with
    | none => simp [hu]
    | some a =>
      simp only [Option.elim_some, Option.some_ne_none, if_false, add_zero]
      split_ifs with hh
      · rw [hh]
      · have hneg := (hx i).resolve_left hh
        rw [hneg, show -u i - Z a = -(u i - -Z a) by abel]
        simp only [dot, Pi.neg_apply, neg_mul_neg]
  simp only [hl, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, ← sum_filter]
  exact add_le_add hE hM

/-- A near-extremal dimension-seven trace is bounded by the explicit gap after
transfer from the exact frame norm. -/
theorem seven_trace_gap_of_frame_fit {I V : Type*} [Fintype I]
    {G : SimpleGraph V} (g : V → V → Fin 7 → ℝ)
    (s t : I → V) (he : ∀ i, G.Adj (s i) (t i))
    (hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (u : I → Fin 7 → ℝ) (ν μ radial : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hμ₁ : ∑ i, μ i ≤ 1)
    (hr : ∀ i, 0 ≤ radial i) (hν' : ∀ i, ν i = μ i * radial i)
    (hr₂ : ∑ i, μ i * (radial i)^2 = 7)
    (hu : ∀ i, dot (u i) (u i) = 1)
    (h0 : (∑ i, ν i)^2 ≤ 7)
    (h2 : (∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) ≤ 1)
    (hnear : kllBound 7 - 1 / (4800 : ℝ)^2 ≤
      ∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|)
    (hparseval : ∀ x, (∑ i, μ i * (radial i)^2 * (dot (u i) x)^2) = dot x x)
    (hbal : ∀ a : V → Fin 7 → ℝ,
      (∑ i, ν i * dot (u i) (a (s i) - a (t i))) = 0)
    (hcurl : ∀ i x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      μ i * |radial i * dot (u i) (g x y + g y z - g x z)| ≤ μ i)
    (hfit : ∀ (v : Fin 28 → Fin 7 → ℝ),
      (∀ a, dot (v a) (v a) = 1) →
      (∀ a b, a ≠ b → |dot (v a) (v b)| = 1/3) →
      (∀ a b, (∑ i, v i a * v i b) = if a = b then 4 else 0) →
      ∀ f : V → V → Fin 7 → ℝ,
      (∀ x y, G.Adj x y → f y x = -f x y) →
      (∀ j x y z, G.Adj x y → G.Adj y z → G.Adj x z →
        |dot (v j) (f x y + f y z - f x z)| ≤ 1) →
      ∃ a : V → Fin 7 → ℝ, ∀ j x y, G.Adj x y →
        |dot (v j) (f x y + a x - a y)| ≤ (5/2 : ℝ) * (1 - 1/300)) :
    (∑ i, ν i * dot (u i) (g (s i) (t i))) ≤ 5/2 - 1/(4800 : ℝ)^2 := by
  classical
  let σ : ℝ := ∑ i, ν i
  let τ (i : I) := ν i / σ
  let Q (i k : I) := kllQ 7 |dot (u i) (u k)|
  let E : ℝ := ∑ i, ∑ k, ν i * ν k * Q i k
  let H : ℝ := ∑ i, ∑ k, ν i * ν k * H4 7 (dot (u i) (u k))
  have hν (i : I) : 0 ≤ ν i := hν' i ▸ mul_nonneg (hμ i) (hr i)
  obtain ⟨hσ₂, hE, hH, hbgt⟩ := seven_loss_budget u ν hν hu h0 h2 hnear
  change 699/100 ≤ σ^2 at hσ₂
  change (2/11 : ℝ)*(7-σ^2) + E + (27/32 : ℝ)*H ≤ _ at hbgt
  have hσ : 0 < σ := by
    have h : 0 ≤ σ := sum_nonneg fun i _ => hν i
    by_contra! hh
    have hz := le_antisymm hh h
    rw [hz] at hσ₂
    norm_num at hσ₂
  have htn (i : I) : 0 ≤ τ i := div_nonneg (hν i) hσ.le
  have ht₁ : ∑ i, τ i = 1 := by simp only [τ, ← sum_div, σ, div_self hσ.ne']
  have hsμ : ∑ i, μ i * radial i = σ := by simp only [σ, hν']
  have hS : σ^2 ≤ 7 := h0
  have hHn : (∑ i, ∑ j, τ i * τ j * H4 7 (dot (u i) (u j))) ≤ 1/135800000 := by
    rw [normalize_pair_sum]
    change H / σ^2 ≤ _
    apply (div_le_iff₀ (sq_pos_of_pos hσ)).mpr
    linarith only [hbgt, hS, hσ₂, hE]
  have hd (v : Fin 7 → ℝ) (hv : dot v v = 1) :
      |(∑ i, τ i * (dot (u i) v)^2)-1/7| ≤ 93/1000000 := by
    have ht (i : I) : 0 ≤ (dot (u i) v)^2 ∧ (dot (u i) v)^2 ≤ 1 := by
      refine ⟨sq_nonneg _, ?_⟩
      simpa only [sq_abs, one_pow] using
        (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (dot_abs_le_one _ _ (hu i) hv)
    have hp := hparseval v
    rw [hv] at hp
    have hh := normalized_directional_moment_bound μ radial (fun i => (dot (u i) v)^2)
      hμ hμ₁ ht hσ (by norm_num : (0:ℝ) < 7) hsμ hr₂ hp (sub_nonneg.mpr hS)
    simp only [← hν'] at hh
    apply hh.trans
    apply (div_le_iff₀ (by positivity : 0 < 2*σ)).mpr
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith only [hbgt, hE, hH, hσ₂]
  obtain ⟨a, P, hP, hP2, hPdiag, hPoff, hPg, hPq⟩ :=
    exists_seven_rounded_anchors u ν hν hu h0 h2 hnear
  have hP2' : P*P = (4 : ℝ) • P := by
    convert hP2 using 1
    ext i j
    simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  obtain ⟨v, hvP, hvframe⟩ := exists_seven_frame_of_gram hP hP2' hPdiag
  have hv (a : Fin 28) : dot (v a) (v a) = 1 := (hvP a a).trans (hPdiag a)
  have hvo (a b : Fin 28) (hab : a ≠ b) : |dot (v a) (v b)| = 1/3 := by
    rw [hvP, hPoff a b hab]
  have hloc (k : Fin 28) :
      |(∑ i, τ i * loc7 |dot (u (a k)) (u i)|)-1/28| ≤ 115/1000000 := by
    simp_rw [dot_symm7 (u (a k))]
    exact seven_directional_localizer u τ (u (a k)) ht₁ hu (hu _) hHn (hd _ (hu _))
  obtain ⟨j, x, hj, hxu, hxx, hwlo, hwhi, hmiss, hwgram, hwvar⟩ :=
    exists_seven_cluster_assignment u τ (fun k => u (a k)) hu htn (fun k => hu (a k))
      P hPdiag hPoff hPg hloc hPq
  let w (k : Fin 28) (i : I) := if j i = some k then τ i else 0
  let Y (k : Fin 28) := frameMean (fun i => w k i / (∑ l, w k l)) x
  have hw (k : Fin 28) (i : I) : 0 ≤ w k i := by unfold w; split <;> simp [htn]
  have hwtotal (i : I) : (∑ k, w k i) ≤ τ i := by
    unfold w
    cases hj' : j i with
    | none => simpa using htn i
    | some k => simp
  have hQ (i k : I) : 0 ≤ Q i k :=
    kllQ_nonneg 7 (abs_nonneg _) (dot_abs_le_one _ _ (hu i) (hu k))
  obtain ⟨ar, b, hab, harm, hang⟩ :=
    seven_split_loss hS hE (by linarith only [hbgt, hH])
  have hpars : 0 ≤ ar ∧ ar ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 := by
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  have hEn : (∑ i, ∑ k, τ i * τ k * Q i k) ≤ b^2 / ((699/100 : ℝ)*4800^2) := by
    rw [normalize_pair_sum]
    change E / σ^2 ≤ _
    calc
      _ ≤ (b^2 / (4800 : ℝ)^2) / σ^2 :=
        div_le_div_of_nonneg_right hang (sq_nonneg _)
      _ ≤ _ := by
        rw [div_div]
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        nlinarith only [hσ₂]
  obtain ⟨L, hsur, hcover, hY, hdist⟩ :=
    seven_projected_mean_bound x τ w hxx htn hw hwtotal hwlo hwhi v hv hvo hvframe Q hQ
      (by simpa only [hvP] using hwgram) hwvar hpars.2.2.1 hpars.2.2.2 hEn
  let Z (k : Fin 28) := L *ᵥ v k
  obtain ⟨q, hq, hdist'⟩ :=
    assigned_expected_dist u x τ j Z htn ht₁ hu hxu hmiss b hpars.2.2.1 hdist
  let g' (x y : V) : Fin 7 → ℝ := Real.sqrt 7 • g x y
  have hgrev (x y : V) (hxy : G.Adj x y) : g' y x = -g' x y := by
    simp only [g', hrev x y hxy, smul_neg]
  have hYcurl (k : Fin 28) (x₀ y₀ z₀ : V)
      (hxy : G.Adj x₀ y₀) (hyz : G.Adj y₀ z₀) (hxz : G.Adj x₀ z₀) :
      |dot (Y k) (g' x₀ y₀ + g' y₀ z₀ - g' x₀ z₀)| ≤ 1 + ar / 1000 := by
    let J := univ.filter fun i : I => j i = some k
    let W : ℝ := ∑ i, w k i
    let G₀ := g x₀ y₀ + g y₀ z₀ - g x₀ z₀
    have hW : 0 < W := lt_of_lt_of_le (by norm_num) (hwlo k)
    have hJW : (∑ i ∈ J, μ i * radial i / σ) = W := by
      simp only [sum_filter, J, W, w, τ, hν']
    have hcap := seven_radial_inflation μ radial hμ hμ₁ hr hr₂
      hpars.1 hpars.2.1 hσ hσ₂ hsμ hS harm J (hJW ▸ hwlo k)
    rw [hJW] at hcap
    change |dot (Y k) (g' x₀ y₀ + g' y₀ z₀ - g' x₀ z₀)| ≤ _
    rw [show g' x₀ y₀ + g' y₀ z₀ - g' x₀ z₀ = Real.sqrt 7 • G₀ by
      simp [g', G₀, smul_add, smul_sub], dot_smul7, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (le_trans (mul_le_mul_of_nonneg_left (show |dot (Y k) G₀| ≤
      (∑ i ∈ J, μ i)/(σ*W) from ?_) (Real.sqrt_nonneg _)))
    · rw [← mul_div_assoc, div_le_iff₀ (mul_pos hσ hW)]
      exact hcap
    · change |dot (frameMean (fun i => w k i/W) x) G₀| ≤ _
      rw [dot_frameMean7]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_div, sum_filter]
      apply sum_le_sum fun i _ => ?_
      by_cases hj' : j i = some k
      · simp only [w, hj', if_true, mem_filter, mem_univ, true_and, τ, hν']
        have hrow : μ i * |radial i * dot (x i) G₀| ≤ μ i := by
          rcases hxu i with hx' | hx'
          · rw [hx']
            exact hcurl i x₀ y₀ z₀ hxy hyz hxz
          · rw [hx', dot_neg7, mul_neg, abs_neg]
            exact hcurl i x₀ y₀ z₀ hxy hyz hxz
        rw [show μ i * radial i / σ / W * dot (x i) G₀ =
          (μ i/(σ*W)) * (radial i * dot (x i) G₀) by ring, abs_mul,
          abs_of_nonneg (div_nonneg (hμ i) (mul_nonneg hσ.le hW.le))]
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hrow (by positivity)
      · simp [w, hj', J]
  have hτbal (a : V → Fin 7 → ℝ) :
      (∑ i, τ i * dot (u i) (a (s i)-a (t i))) = 0 := by
    simp_rw [τ, div_mul_eq_mul_div, ← sum_div, hbal a, zero_div]
  obtain ⟨hden, hbound⟩ := seven_transfer_arithmetic hab
  have hbn := hpars.2.2.1
  have han := hpars.1
  have hex := trace_le_of_frame_fit g' s t he u q τ htn ht₁.le hτbal Z Y
    (7/4) ((12/25000 : ℝ)*b+1/10900) ((17/20000 : ℝ)*b) (1+ar/1000)
    ((5/2 : ℝ)*(1-1/300)) (by norm_num) (by positivity) (by positivity) (by positivity)
    (by norm_num) hden hcover hq hdist'
    (fun k => by
      have h := hY k
      change _ ≤ _ at h
      simpa only [show Z k-Y k = -(Y k-Z k) by abel, dot, Pi.neg_apply, neg_mul_neg] using h)
    hYcurl (frame_fit_mulVec L v hsur _ (hfit v hv hvo hvframe)) hgrev
  have hh := hex.trans hbound
  have hsqrt : σ ≤ Real.sqrt 7 := by
    apply (sq_le_sq₀ hσ.le (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
  have hfactor : (∑ i, ν i * dot (u i) (g (s i) (t i))) =
      (σ / Real.sqrt 7) * ∑ i, τ i * dot (u i) (g' (s i) (t i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    change ν i * dot (u i) (g (s i) (t i)) =
      (σ / Real.sqrt 7) * (τ i * dot (u i) (Real.sqrt 7 • g (s i) (t i)))
    rw [dot_smul7]
    unfold τ
    field_simp [hσ.ne', (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 7)).ne']
  rw [hfactor]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans
    ((mul_le_mul_of_nonneg_right ((div_le_one (Real.sqrt_pos.2 (by norm_num))).mpr hsqrt)
      (by norm_num)).trans_eq (one_mul _))

end KLLChordalGap
