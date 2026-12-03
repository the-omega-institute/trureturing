/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Deriv]
   utility: none
   digest: Prove uniqueness and the exact outer-depth transition for weighted three-reading sampling. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# The weighted outer-depth transition

Square-root depth coordinates make the weighted inverse cost jointly strictly convex
on the transformed design triangle.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

open Filter Metric Set
open scoped Topology
open AnchoredSamplingStability (triplePositiveFactor)
open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingWeightedOuter

private theorem log_add_sq_convex {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Icc 0 (Real.sqrt c)) (fun x => Real.log (c + x ^ 2)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc ..)
    (f' := fun x => 2 * x / (c + x ^ 2))
    (f'' := fun x => (2 * (c + x ^ 2) - (2 * x) * (2 * x)) / (c + x ^ 2) ^ 2)
    ?_ ?_ ?_ ?_
  · exact (continuousOn_const.add (continuous_pow 2).continuousOn).log
      (fun x _ => (add_pos_of_pos_of_nonneg hc (sq_nonneg x)).ne')
  · intro x _
    have hp : 0 < c + x ^ 2 := add_pos_of_pos_of_nonneg hc (sq_nonneg x)
    have hd : HasDerivAt (fun y : ℝ => c + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_add c
    exact (by simpa [div_eq_mul_inv, mul_comm] using hd.log hp.ne' :
      HasDerivAt (fun y : ℝ => Real.log (c + y ^ 2)) (2 * x / (c + x ^ 2)) x).hasDerivWithinAt
  · intro x _
    have hp : 0 < c + x ^ 2 := add_pos_of_pos_of_nonneg hc (sq_nonneg x)
    have hd : HasDerivAt (fun y : ℝ => c + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_add c
    change HasDerivWithinAt ((fun y : ℝ => 2 * y) / (fun y : ℝ => c + y ^ 2)) _ _ x
    simpa using (((hasDerivAt_id x).const_mul 2).div hd hp.ne').hasDerivWithinAt
  · intro x hx
    have hx' := interior_subset hx
    have hsq : x ^ 2 ≤ c := (Real.le_sqrt hx'.1 hc.le).mp hx'.2
    exact div_nonneg (by linarith) (sq_nonneg _)

private theorem log_add_sq_convex_comp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} {c : ℝ} (hc : 0 < c) (hf : ConvexOn ℝ s f)
    (hbound : ∀ x ∈ s, f x ∈ Icc 0 (Real.sqrt c)) :
    ConvexOn ℝ s (fun x => Real.log (c + f x ^ 2)) := by
  refine ⟨hf.1, fun x hx y hy θ η hθ hη hsum => ?_⟩
  have hmean := (convex_Icc (0 : ℝ) (Real.sqrt c)) (hbound x hx) (hbound y hy) hθ hη hsum
  have hpt := hbound _ (hf.1 hx hy hθ hη hsum)
  have hmonotone : MonotoneOn (fun a : ℝ => Real.log (c + a ^ 2)) (Icc 0 (Real.sqrt c)) := by
    intro a ha b _ hab
    exact Real.log_le_log (by positivity) (add_le_add_right (pow_le_pow_left₀ ha.1 hab 2) c)
  exact (hmonotone hpt hmean (hf.2 hx hy hθ hη hsum)).trans
    ((log_add_sq_convex hc).2 (hbound x hx) (hbound y hy) hθ hη hsum)

private def depthTriangle (w : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ w}

private theorem depthTriangle_convex (w : ℝ) : Convex ℝ (depthTriangle w) := by
  intro x hx y hy θ η hθ hη hsum
  change 0 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ w at hx
  change 0 < y.1 ∧ y.1 < y.2 ∧ y.2 ≤ w at hy
  change 0 < θ * x.1 + η * y.1 ∧
    θ * x.1 + η * y.1 < θ * x.2 + η * y.2 ∧ θ * x.2 + η * y.2 ≤ w
  rcases hθ.eq_or_lt with heq | hpos
  · have he : η = 1 := by linarith
    simpa [← heq, he] using hy
  · refine ⟨add_pos_of_pos_of_nonneg (mul_pos hpos hx.1) (mul_nonneg hη hy.1.le), ?_, ?_⟩
    · linarith [mul_lt_mul_of_pos_left hx.2.1 hpos, mul_le_mul_of_nonneg_left hy.2.1.le hη]
    · calc
        _ ≤ θ * w + η * w := add_le_add (mul_le_mul_of_nonneg_left hx.2.2 hθ)
          (mul_le_mul_of_nonneg_left hy.2.2 hη)
        _ = w := by rw [← add_mul, hsum, one_mul]

private def anchorDeviation (z : ℝ × ℝ) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (Real.sqrt 3 / 2 * (4 / 3 - (z.1 + z.2)), (z.2 - z.1) / 2)

private theorem anchorDeviation_norm_sq (z : ℝ × ℝ) :
    ‖anchorDeviation z‖ ^ 2 = 3 / 4 * (4 / 3 - (z.1 + z.2)) ^ 2 + (z.2 - z.1) ^ 2 / 4 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.sqrt 3 / 2 * (4 / 3 - (z.1 + z.2))‖ ^ 2 + ‖(z.2 - z.1) / 2‖ ^ 2 = _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  ring

private theorem log_anchor_numerator_convex :
    ConvexOn ℝ (depthTriangle 1) (fun z =>
      Real.log ((1 - z.1)^2 + (1 - z.1) * (1 - z.2) + (1 - z.2)^2 - (1 - z.1) - (1 - z.2) + 3)) := by
  have hn : ConvexOn ℝ (depthTriangle 1) (fun z => ‖anchorDeviation z‖) := by
    refine ⟨depthTriangle_convex 1, fun x _ y _ θ η hθ hη hsum => ?_⟩
    have ha : anchorDeviation (θ • x + η • y) = θ • anchorDeviation x + η • anchorDeviation y := by
      apply (WithLp.equiv 2 (ℝ × ℝ)).injective
      change (Real.sqrt 3 / 2 * (4 / 3 - (θ * x.1 + η * y.1 + (θ * x.2 + η * y.2))),
        (θ * x.2 + η * y.2 - (θ * x.1 + η * y.1)) / 2) =
        θ • (Real.sqrt 3 / 2 * (4 / 3 - (x.1 + x.2)), (x.2 - x.1) / 2) +
        η • (Real.sqrt 3 / 2 * (4 / 3 - (y.1 + y.2)), (y.2 - y.1) / 2)
      apply Prod.ext
      · change _ = θ * (Real.sqrt 3 / 2 * _) + η * (Real.sqrt 3 / 2 * _)
        rw [show η = 1 - θ by linarith]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring
    change ‖anchorDeviation (θ • x + η • y)‖ ≤ θ * ‖anchorDeviation x‖ + η * ‖anchorDeviation y‖
    rw [ha]
    exact (norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_of_nonneg hθ,
      Real.norm_of_nonneg hη])
  have hb (z : ℝ × ℝ) (hz : z ∈ depthTriangle 1) : ‖anchorDeviation z‖ ∈ Icc 0 (Real.sqrt (8 / 3)) := by
    change 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1 at hz
    refine ⟨norm_nonneg _, (Real.le_sqrt (norm_nonneg _) (by norm_num)).2 ?_⟩
    rw [anchorDeviation_norm_sq]
    have hsum : |4 / 3 - (z.1 + z.2)| ≤ (4 / 3 : ℝ) := abs_le.2 ⟨by linarith [hz.2.1, hz.2.2],
      by linarith [hz.1, hz.2.1]⟩
    have hgap : |z.2 - z.1| ≤ 1 := abs_le.2 ⟨by linarith [hz.2.1], by linarith [hz.1, hz.2.2]⟩
    have hs := pow_le_pow_left₀ (abs_nonneg _) hsum 2
    have hg := pow_le_pow_left₀ (abs_nonneg _) hgap 2
    rw [sq_abs] at hs hg
    linarith
  refine (log_add_sq_convex_comp (by norm_num) hn hb).congr fun z _ => ?_
  dsimp only
  rw [anchorDeviation_norm_sq]
  congr 1
  ring

private def physicalDepth (a : ℝ) : ℝ := a * (2 - a)

private def depthCoordinate (u : ℝ) : ℝ := 1 - Real.sqrt (1 - u)

private theorem depthCoordinate_physicalDepth {a : ℝ} (ha : a ≤ 1) :
    depthCoordinate (physicalDepth a) = a := by
  unfold depthCoordinate physicalDepth
  rw [show 1 - a * (2 - a) = (1 - a) ^ 2 by ring, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ha)]
  ring

private theorem physicalDepth_depthCoordinate {u : ℝ} (hu : u ≤ 1) :
    physicalDepth (depthCoordinate u) = u := by
  unfold depthCoordinate physicalDepth
  nlinarith only [Real.sq_sqrt (sub_nonneg.mpr hu)]

private def transformedCost (α β γ : ℝ) (z : ℝ × ℝ) : ℝ :=
  let a := z.1
  let b := z.2
  let p := 1 - a
  let q := 1 - b
  α * ((q ^ 2 + 3) / (2 * a ^ 2 * b * (2 - a - b)) +
    (p ^ 2 + p * q + q ^ 2 - p - q + 3) / (2 * a * b ^ 2 * (2 - a - b))) +
  β * ((q ^ 2 + 3) / (a ^ 2 * (2 - a) * (b - a) * (2 - a - b))) +
  γ * ((p ^ 2 + 3) / (b ^ 2 * (2 - b) * (b - a) * (2 - a - b)))

private theorem weightedCost_eq_transformed {α β γ t a b : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (ht : t ∈ Ioc 0 1)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hbt : physicalDepth b ≤ t) :
    weightedCost α β γ t (physicalDepth a / t) (physicalDepth b / t) =
      t ^ 3 * transformedCost α β γ (a, b) := by
  have hth : 0 < 2 - a - b := by linarith
  have hb₀ := ha.trans hab
  have hap : 0 < physicalDepth a := mul_pos ha (by linarith)
  have hdiff : physicalDepth b - physicalDepth a = (b - a) * (2 - a - b) := by
    unfold physicalDepth
    ring
  have hpa : physicalDepth a < physicalDepth b := sub_pos.mp (by
    rw [hdiff]
    exact mul_pos (sub_pos.mpr hab) hth)
  have hqa : Real.sqrt (1 - physicalDepth a) = 1 - a := by
    have h := depthCoordinate_physicalDepth (hab.le.trans hb)
    unfold depthCoordinate at h
    linarith
  have hqb : Real.sqrt (1 - physicalDepth b) = 1 - b := by
    have h := depthCoordinate_physicalDepth hb
    unfold depthCoordinate at h
    linarith
  rw [weightedCost_eq_scalar hα hβ hγ ht (div_pos hap ht.1) (div_lt_div_of_pos_right hpa ht.1)
    ((div_le_one ht.1).2 hbt)]
  have hcancel (s : ℝ) : t * (physicalDepth s / t) = physicalDepth s := by
    field_simp [ht.1.ne']
  have hgap : physicalDepth b / t - physicalDepth a / t = (b - a) * (2 - a - b) / t := by
    rw [← sub_div, hdiff]
  change ((8 - 2 * (t * (physicalDepth b / t))) *
      ((α + β) * triplePositiveFactor t (physicalDepth a / t) - α * t / (4 * (physicalDepth a / t))) +
    (8 - 2 * (t * (physicalDepth a / t))) *
      ((γ - α) * triplePositiveFactor t (physicalDepth b / t) + α * t / (4 * (physicalDepth b / t)))) /
    (physicalDepth b / t - physicalDepth a / t) = _
  unfold triplePositiveFactor transformedCost
  rw [hgap]
  simp only [hcancel]
  rw [hqa, hqb]
  unfold physicalDepth
  field_simp [ht.1.ne', ha.ne', hb₀.ne', (sub_pos.mpr hab).ne', hth.ne',
    show 2 - a ≠ 0 by linarith, show 2 - b ≠ 0 by linarith] <;> ring

private theorem log_quad_affine_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (f : E →ᵃ[ℝ] ℝ)
    (hf : ∀ x ∈ s, f x ∈ Icc 0 1) :
    ConvexOn ℝ s (fun x => Real.log (f x ^ 2 + 3)) := by
  have hid : ConvexOn ℝ (univ : Set ℝ) id := convexOn_id convex_univ
  have hc : ConvexOn ℝ s f := (hid.comp_affineMap f).subset (fun _ _ => mem_univ _) hs
  have hb (x : E) (hx : x ∈ s) : f x ∈ Icc 0 (Real.sqrt 3) :=
    ⟨(hf x hx).1, (hf x hx).2.trans ((Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num))⟩
  exact (log_add_sq_convex_comp (by norm_num) hc hb).congr fun x _ => by
    dsimp only
    rw [add_comm]

private theorem neglog_affine_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (f : E →ᵃ[ℝ] ℝ) (hf : ∀ x ∈ s, 0 < f x) :
    ConvexOn ℝ s (fun x => -Real.log (f x)) :=
  ((strictConcaveOn_log_Ioi.concaveOn.neg.comp_affineMap f).subset hf hs)

private theorem neglog_pair_strict {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (f g : E →ᵃ[ℝ] ℝ)
    (hf : ∀ x ∈ s, 0 < f x) (hg : ∀ x ∈ s, 0 < g x)
    (hinj : Function.Injective (fun x => (f x, g x))) :
    StrictConvexOn ℝ s (fun x => -Real.log (f x) + -Real.log (g x)) := by
  refine ⟨hs, fun x hx y hy hxy θ η hθ hη hsum => ?_⟩
  have hstrict (l : E →ᵃ[ℝ] ℝ) (hl : ∀ x ∈ s, 0 < l x) (hne : l x ≠ l y) :
      -Real.log (l (θ • x + η • y)) < θ * (-Real.log (l x)) + η * (-Real.log (l y)) := by
    rw [Convex.combo_affine_apply hsum]
    exact strictConcaveOn_log_Ioi.neg.2 (hl x hx) (hl y hy) hne hθ hη hsum
  have hle (l : E →ᵃ[ℝ] ℝ) (hl : ∀ x ∈ s, 0 < l x) :
      -Real.log (l (θ • x + η • y)) ≤ θ * (-Real.log (l x)) + η * (-Real.log (l y)) :=
    (neglog_affine_convex hs l hl).2 hx hy hθ.le hη.le hsum
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, mul_add, mul_add, add_add_add_comm]
  rcases eq_or_ne (f x) (f y) with he | hne
  · exact add_lt_add_of_le_of_lt (hle f hf) (hstrict g hg fun h => hxy (hinj (Prod.ext he h)))
  · exact add_lt_add_of_lt_of_le (hstrict f hf hne) (hle g hg)

private theorem log_div_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} (hf : ∀ x ∈ s, 0 < f x)
    (hc : ConvexOn ℝ s (fun x => Real.log (f x)))
    (l : E →ᵃ[ℝ] ℝ) (hl : ∀ x ∈ s, 0 < l x) :
    ConvexOn ℝ s (fun x => Real.log (f x / l x)) := by
  refine (hc.add (neglog_affine_convex hc.1 l hl)).congr fun x hx => ?_
  simp [Real.log_div (hf x hx).ne' (hl x hx).ne', sub_eq_add_neg]

private theorem convex_of_log {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} (hf : ∀ x ∈ s, 0 < f x)
    (hc : ConvexOn ℝ s (fun x => Real.log (f x))) : ConvexOn ℝ s f := by
  refine ⟨hc.1, fun x hx y hy θ η hθ hη hsum => ?_⟩
  have hb := hc.1 hx hy hθ hη hsum
  calc
    f (θ • x + η • y) = Real.exp (Real.log (f (θ • x + η • y))) := (Real.exp_log (hf _ hb)).symm
    _ ≤ Real.exp (θ • Real.log (f x) + η • Real.log (f y)) := Real.exp_le_exp.mpr
      (hc.2 hx hy hθ hη hsum)
    _ ≤ θ • f x + η • f y := by
      simpa [Real.exp_log (hf x hx), Real.exp_log (hf y hy)] using
        (convexOn_exp.2 (mem_univ (Real.log (f x))) (mem_univ (Real.log (f y))) hθ hη hsum)

private theorem strictConvex_of_log {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} (hf : ∀ x ∈ s, 0 < f x)
    (hc : StrictConvexOn ℝ s (fun x => Real.log (f x))) : StrictConvexOn ℝ s f := by
  refine ⟨hc.1, fun x hx y hy hxy θ η hθ hη hsum => ?_⟩
  have hb := hc.1 hx hy hθ.le hη.le hsum
  calc
    f (θ • x + η • y) = Real.exp (Real.log (f (θ • x + η • y))) := (Real.exp_log (hf _ hb)).symm
    _ < Real.exp (θ • Real.log (f x) + η • Real.log (f y)) := Real.exp_lt_exp.mpr
      (hc.2 hx hy hxy hθ hη hsum)
    _ ≤ θ • f x + η • f y := by
      simpa [Real.exp_log (hf x hx), Real.exp_log (hf y hy)] using
        (convexOn_exp.2 (mem_univ (Real.log (f x))) (mem_univ (Real.log (f y))) hθ.le hη.le hsum)

private def divideByAffines {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (factors : List (E →ᵃ[ℝ] ℝ)) (x : E) : ℝ :=
  f x / (factors.map (fun l => l x)).prod

private theorem divideByAffines_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} {factors : List (E →ᵃ[ℝ] ℝ)} {x : E}
    (hf : 0 < f x) (hl : ∀ l ∈ factors, 0 < l x) : 0 < divideByAffines f factors x := by
  apply div_pos hf
  exact List.prod_pos (by simpa using hl)

private theorem log_divideByAffines_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} (hf : ∀ x ∈ s, 0 < f x)
    (hc : ConvexOn ℝ s (fun x => Real.log (f x))) (factors : List (E →ᵃ[ℝ] ℝ))
    (hl : ∀ l ∈ factors, ∀ x ∈ s, 0 < l x) :
    ConvexOn ℝ s (fun x => Real.log (divideByAffines f factors x)) := by
  induction factors with
  | nil => simpa [divideByAffines] using hc
  | cons l factors ih =>
    have hrest : ∀ g ∈ factors, ∀ x ∈ s, 0 < g x := fun g hg => hl g (List.mem_cons_of_mem _ hg)
    have hpos (x : E) (hx : x ∈ s) : 0 < divideByAffines f factors x :=
      divideByAffines_pos (hf x hx) (fun g hg => hrest g hg x hx)
    refine (log_div_affine hpos (ih hrest) l (hl l (by simp))).congr fun x _ => ?_
    simp only [divideByAffines, List.map_cons, List.prod_cons, div_div]
    rw [mul_comm]

private theorem transformedCost_strictConvex {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) : StrictConvexOn ℝ (depthTriangle 1) (transformedCost α β γ) := by
  let a : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.fst
  let b : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.snd
  let c (k : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ k
  let gap := b - a
  let edge := c 2 - a - b
  let F (z : ℝ × ℝ) := (1 - z.2) ^ 2 + 3
  let G (z : ℝ × ℝ) := (1 - z.1) ^ 2 + 3
  let H (z : ℝ × ℝ) :=
    (1 - z.1)^2 + (1 - z.1) * (1 - z.2) + (1 - z.2)^2 - (1 - z.1) - (1 - z.2) + 3
  let S := depthTriangle 1
  have hS := depthTriangle_convex 1
  have hcoords (x : ℝ × ℝ) (hx : x ∈ S) : 0 < a x ∧ a x < b x ∧ b x ≤ 1 := hx
  have ha (x) (hx : x ∈ S) : 0 < a x := (hcoords x hx).1
  have hb (x) (hx : x ∈ S) : 0 < b x := (ha x hx).trans (hcoords x hx).2.1
  have h2a (x) (hx : x ∈ S) : 0 < (c 2 - a) x := by
    change 0 < 2 - a x
    obtain ⟨_, _, _⟩ := hcoords x hx
    linarith
  have h2b (x) (hx : x ∈ S) : 0 < (c 2 - b) x := by
    change 0 < 2 - b x
    linarith [(hcoords x hx).2.2]
  have hgap (x) (hx : x ∈ S) : 0 < gap x := sub_pos.mpr (hcoords x hx).2.1
  have hedge (x) (hx : x ∈ S) : 0 < edge x := by
    change 0 < 2 - a x - b x
    obtain ⟨_, _, _⟩ := hcoords x hx
    linarith
  have hF (x : ℝ × ℝ) (_ : x ∈ S) : 0 < F x := by dsimp [F]; positivity
  have hG (x : ℝ × ℝ) (_ : x ∈ S) : 0 < G x := by dsimp [G]; positivity
  have hH (x : ℝ × ℝ) (_ : x ∈ S) : 0 < H x := by
    dsimp [H]
    nlinarith [sq_nonneg (4 / 3 - (x.1 + x.2)), sq_nonneg (x.2 - x.1)]
  have hLogF : ConvexOn ℝ S (fun x => Real.log (F x)) := by
    apply log_quad_affine_convex hS (c 1 - b)
    intro x hx
    change 0 ≤ 1 - b x ∧ 1 - b x ≤ 1
    exact ⟨sub_nonneg.mpr (hcoords x hx).2.2, by linarith [hb x hx]⟩
  have hLogG : ConvexOn ℝ S (fun x => Real.log (G x)) := by
    apply log_quad_affine_convex hS (c 1 - a)
    intro x hx
    change 0 ≤ 1 - a x ∧ 1 - a x ≤ 1
    obtain ⟨_, _, _⟩ := hcoords x hx
    constructor <;> linarith
  have hLogH : ConvexOn ℝ S (fun x => Real.log (H x)) := log_anchor_numerator_convex
  let A := [c 2, a, a, b, edge]
  let B := [c 2, a, b, b, edge]
  let C := [a, c 2 - a, edge]
  let D := [b, b, c 2 - b, gap, edge]
  have hA : ∀ l ∈ A, ∀ x ∈ S, 0 < l x := by
    simp only [A, List.mem_cons, List.mem_nil_iff, or_false]
    rintro l (rfl | rfl | rfl | rfl | rfl)
    exacts [fun _ _ => by norm_num [c], ha, ha, hb, hedge]
  have hB : ∀ l ∈ B, ∀ x ∈ S, 0 < l x := by
    simp only [B, List.mem_cons, List.mem_nil_iff, or_false]
    rintro l (rfl | rfl | rfl | rfl | rfl)
    exacts [fun _ _ => by norm_num [c], ha, hb, hb, hedge]
  have hC : ∀ l ∈ C, ∀ x ∈ S, 0 < l x := by
    simp only [C, List.mem_cons, List.mem_nil_iff, or_false]
    rintro l (rfl | rfl | rfl)
    exacts [ha, h2a, hedge]
  have hD : ∀ l ∈ D, ∀ x ∈ S, 0 < l x := by
    simp only [D, List.mem_cons, List.mem_nil_iff, or_false]
    rintro l (rfl | rfl | rfl | rfl | rfl)
    exacts [hb, hb, h2b, hgap, hedge]
  have hconv {f : (ℝ × ℝ) → ℝ} (hf : ∀ x ∈ S, 0 < f x)
      (hl : ConvexOn ℝ S (fun x => Real.log (f x))) (L : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ))
      (hp : ∀ l ∈ L, ∀ x ∈ S, 0 < l x) : ConvexOn ℝ S (divideByAffines f L) :=
    convex_of_log (fun x hx => divideByAffines_pos (hf x hx) (fun l h => hp l h x hx))
      (log_divideByAffines_convex hf hl L hp)
  let mid (x : ℝ × ℝ) := divideByAffines F C x / (a x * gap x)
  have hCpos (x) (hx : x ∈ S) : 0 < divideByAffines F C x :=
    divideByAffines_pos (hF x hx) (fun l h => hC l h x hx)
  have hmid : StrictConvexOn ℝ S mid := by
    apply strictConvex_of_log (fun x hx => div_pos (hCpos x hx) (mul_pos (ha x hx) (hgap x hx)))
    have hinj : Function.Injective (fun x => (a x, gap x)) := by
      intro x y h
      change (a x, gap x) = (a y, gap y) at h
      have h1 := congrArg (fun z : ℝ × ℝ => z.1) h
      have h2 := congrArg (fun z : ℝ × ℝ => z.2) h
      change x.1 = y.1 at h1
      change x.2 - x.1 = y.2 - y.1 at h2
      exact Prod.ext h1 (by linarith)
    have hs := (neglog_pair_strict hS a gap ha hgap hinj).add_convexOn
      (log_divideByAffines_convex hF hLogF C hC)
    refine hs.congr fun x hx => ?_
    dsimp only [Pi.add_apply, mid]
    rw [Real.log_div (hCpos x hx).ne' (mul_pos (ha x hx) (hgap x hx)).ne',
      Real.log_mul (ha x hx).ne' (hgap x hx).ne']
    ring
  have hanchor := ((hconv hF hLogF A hA).add (hconv hH hLogH B hB)).smul hα
  have hout := (hconv hG hLogG D hD).smul hγ
  have hmidβ : StrictConvexOn ℝ S (fun x => β * mid x) := by
    refine ⟨hS, fun x hx y hy hxy θ η hθ hη hsum => ?_⟩
    have h := mul_lt_mul_of_pos_left (hmid.2 hx hy hxy hθ hη hsum) hβ
    simpa only [smul_eq_mul, mul_add, mul_left_comm β] using h
  refine ((hmidβ.add_convexOn hanchor).add_convexOn hout).congr fun x _ => ?_
  dsimp [transformedCost, mid, divideByAffines, A, B, C, D, F, G, H, a, b, c, gap, edge]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, AffineMap.coe_fst,
    AffineMap.coe_snd, AffineMap.coe_const, Function.const_apply, AffineMap.coe_sub, Pi.sub_apply, div_div,
    mul_one, pow_two, mul_assoc, mul_left_comm, mul_comm, smul_eq_mul]
  ring

private theorem depthTriangle_mono {v w : ℝ} (h : v ≤ w) : depthTriangle v ⊆ depthTriangle w :=
  fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans h⟩

private theorem depthTriangle_min_second {f : (ℝ × ℝ) → ℝ} {w : ℝ}
    (hf : StrictConvexOn ℝ (depthTriangle 1) f) (hw : w ≤ 1) {p z : ℝ × ℝ}
    (hp : p ∈ depthTriangle 1) (hmp : IsMinOn f (depthTriangle 1) p)
    (hz : z ∈ depthTriangle w) (hmz : IsMinOn f (depthTriangle w) z) :
    z.2 = min w p.2 := by
  rcases le_or_gt p.2 w with hpw | hwp
  · have hp' : p ∈ depthTriangle w := ⟨hp.1, hp.2.1, hpw⟩
    have hf' := hf.subset (depthTriangle_mono hw) (depthTriangle_convex w)
    rw [hf'.eq_of_isMinOn hmz (fun _ hx => hmp (depthTriangle_mono hw hx)) hz hp', min_eq_right hpw]
  · rw [min_eq_left hwp.le]
    rcases hz.2.2.lt_or_eq with hzlt | hze
    · let θ := (w - z.2) / (p.2 - z.2)
      have hd : 0 < p.2 - z.2 := sub_pos.mpr (hzlt.trans hwp)
      have hθ : 0 < θ := div_pos (sub_pos.mpr hzlt) hd
      have hθ₁ : θ < 1 := (div_lt_one hd).2 (by linarith)
      have hpos : 0 < 1 - θ := sub_pos.mpr hθ₁
      have hsum : 1 - θ + θ = 1 := sub_add_cancel _ _
      have hzne : z ≠ p := fun h => hzlt.not_ge (by simpa [← congrArg Prod.snd h] using hwp.le)
      let r := (1 - θ) • z + θ • p
      have hr := hf.1 (depthTriangle_mono hw hz) hp hpos.le hθ.le hsum
      have hr₂ : r.2 = w := by
        change (1 - θ) * z.2 + θ * p.2 = w
        have he : θ * (p.2 - z.2) = w - z.2 := div_mul_cancel₀ _ hd.ne'
        linarith [he]
      have hrt : r ∈ depthTriangle w := ⟨hr.1, hr.2.1, hr₂.le⟩
      have hlt : f r < (1 - θ) * f z + θ * f p :=
        hf.2 (depthTriangle_mono hw hz) hp hzne hpos hθ hsum
      have hle := mul_le_mul_of_nonneg_left (hmp (depthTriangle_mono hw hz)) hθ.le
      have hmin : f z ≤ f r := hmz hrt
      have hsum' : (1 - θ) * f z + θ * f z = f z := by ring
      exact False.elim (not_lt_of_ge hmin (by linarith only [hlt, hle, hsum']))
    · exact hze

private theorem depthCoordinate_strictMono : StrictMonoOn depthCoordinate (Iic 1) := by
  intro x _ y hy hxy
  have h := Real.sqrt_lt_sqrt (sub_nonneg.mpr hy) (sub_lt_sub_left hxy 1)
  unfold depthCoordinate
  linarith

private theorem physicalDepth_strictMono : StrictMonoOn physicalDepth (Iic 1) := by
  intro x _ y hy hxy
  change y ≤ 1 at hy
  unfold physicalDepth
  nlinarith only [mul_pos (sub_pos.mpr hxy) (show 0 < 2 - x - y by linarith)]

private def transformRatios (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (depthCoordinate (t * z.1), depthCoordinate (t * z.2))

private def inverseRatios (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (physicalDepth z.1 / t, physicalDepth z.2 / t)

private theorem transformRatios_mem {t : ℝ} (ht : t ∈ Ioc 0 1) {z : ℝ × ℝ}
    (hz : z ∈ legalRatios) : transformRatios t z ∈ depthTriangle (depthCoordinate t) := by
  have hu : t * z.2 ≤ t := mul_le_of_le_one_right ht.1.le hz.2.2
  have hxy : t * z.1 < t * z.2 := mul_lt_mul_of_pos_left hz.2.1 ht.1
  have h₁ : 0 ≤ (1 : ℝ) := zero_le_one
  have hzero : depthCoordinate 0 = 0 := by norm_num [depthCoordinate]
  exact ⟨hzero ▸ depthCoordinate_strictMono h₁ (hxy.le.trans (hu.trans ht.2)) (mul_pos ht.1 hz.1),
    depthCoordinate_strictMono (hxy.le.trans (hu.trans ht.2)) (hu.trans ht.2) hxy,
    depthCoordinate_strictMono.monotoneOn (hu.trans ht.2) ht.2 hu⟩

private theorem inverseRatios_mem {t : ℝ} (ht : t ∈ Ioc 0 1) {z : ℝ × ℝ}
    (hz : z ∈ depthTriangle (depthCoordinate t)) : inverseRatios t z ∈ legalRatios := by
  have hcap : depthCoordinate t ≤ 1 := by unfold depthCoordinate; linarith [Real.sqrt_nonneg (1-t)]
  have hb : z.2 ≤ 1 := hz.2.2.trans hcap
  have hpt := physicalDepth_strictMono.monotoneOn hb hcap hz.2.2
  rw [physicalDepth_depthCoordinate ht.2] at hpt
  exact ⟨div_pos (mul_pos hz.1 (by linarith [hz.2.1])) ht.1,
    div_lt_div_of_pos_right (physicalDepth_strictMono (hz.2.1.le.trans hb) hb hz.2.1) ht.1,
    (div_le_one ht.1).2 hpt⟩

private theorem inverseRatios_transformRatios {t : ℝ} (ht : t ∈ Ioc 0 1) {z : ℝ × ℝ}
    (hz : z ∈ legalRatios) : inverseRatios t (transformRatios t z) = z := by
  have hu : t * z.2 ≤ t := mul_le_of_le_one_right ht.1.le hz.2.2
  have hv := (mul_le_mul_of_nonneg_left hz.2.1.le ht.1.le).trans (hu.trans ht.2)
  apply Prod.ext
  · change physicalDepth (depthCoordinate (t * z.1)) / t = z.1
    rw [physicalDepth_depthCoordinate hv, mul_div_cancel_left₀ _ ht.1.ne']
  · change physicalDepth (depthCoordinate (t * z.2)) / t = z.2
    rw [physicalDepth_depthCoordinate (hu.trans ht.2), mul_div_cancel_left₀ _ ht.1.ne']

private theorem weightedCost_inverseRatios {α β γ t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (ht : t ∈ Ioc 0 1) {z : ℝ × ℝ}
    (hz : z ∈ depthTriangle (depthCoordinate t)) :
    weightedCost α β γ t (inverseRatios t z).1 (inverseRatios t z).2 =
      t ^ 3 * transformedCost α β γ z := by
  have hcap : depthCoordinate t ≤ 1 := by unfold depthCoordinate; linarith [Real.sqrt_nonneg (1-t)]
  have hb : z.2 ≤ 1 := hz.2.2.trans hcap
  have hpt := physicalDepth_strictMono.monotoneOn hb hcap hz.2.2
  rw [physicalDepth_depthCoordinate ht.2] at hpt
  exact weightedCost_eq_transformed hα hβ hγ ht hz.1 hz.2.1 hb hpt

private theorem transformed_min_of_original {α β γ t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (ht : t ∈ Ioc 0 1) {z : ℝ × ℝ} (hz : z ∈ legalRatios)
    (hm : IsMinOn (fun z : ℝ × ℝ => weightedCost α β γ t z.1 z.2) legalRatios z) :
    IsMinOn (transformedCost α β γ) (depthTriangle (depthCoordinate t)) (transformRatios t z) := by
  intro p hp
  have h := hm (inverseRatios_mem ht hp)
  change weightedCost α β γ t z.1 z.2 ≤
    weightedCost α β γ t (inverseRatios t p).1 (inverseRatios t p).2 at h
  rw [weightedCost_inverseRatios hα hβ hγ ht hp, ← inverseRatios_transformRatios ht hz,
    weightedCost_inverseRatios hα hβ hγ ht (transformRatios_mem ht hz)] at h
  exact le_of_mul_le_mul_left h (pow_pos ht.1 3)

/-- The optimum is unique at each scale. Its physical outer depth is the smaller of the
available depth and the physical outer depth of the scale-one optimum. -/
theorem weighted_outer_unique_transition {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) :
    let cost := fun p : ℝ × (ℝ × ℝ) => weightedCost α β γ p.1 p.2.1 p.2.2
    let optimal (t : ℝ) (z : ℝ × ℝ) := z ∈ legalRatios ∧
      IsMinOn (fun p => cost (t, p)) legalRatios z
    ∃ z₁, optimal 1 z₁ ∧ (∀ t ∈ Ioc (0 : ℝ) 1, ∃! z, optimal t z) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z, optimal t z → t * z.2 = min t z₁.2 := by
  dsimp only
  have hc := transformedCost_strictConvex hα hβ hγ
  have hcap (t : ℝ) : depthCoordinate t ≤ 1 := sub_le_self _ (Real.sqrt_nonneg _)
  have hat := (weighted_outer_endpoint_criterion hα hβ hγ).1
  have h_one : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  obtain ⟨p, hp, hmp⟩ := hat 1 h_one
  refine ⟨p, ⟨hp, hmp⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨z, hz, hmz⟩ := hat t ht
    refine ⟨z, ⟨hz, hmz⟩, fun q hq => ?_⟩
    have hc' := hc.subset (depthTriangle_mono (hcap t)) (depthTriangle_convex _)
    have he := hc'.eq_of_isMinOn (transformed_min_of_original hα hβ.le hγ ht hq.1 hq.2)
      (transformed_min_of_original hα hβ.le hγ ht hz hmz)
      (transformRatios_mem ht hq.1) (transformRatios_mem ht hz)
    simpa only [inverseRatios_transformRatios ht hq.1, inverseRatios_transformRatios ht hz] using
      congrArg (inverseRatios t) he
  · intro t ht z hz
    have hone : depthCoordinate 1 = 1 := by norm_num [depthCoordinate]
    have hp' := transformRatios_mem h_one hp
    have hmp' := transformed_min_of_original hα hβ.le hγ h_one hp hmp
    rw [hone] at hp' hmp'
    have he := depthTriangle_min_second hc (hcap t) hp' hmp' (transformRatios_mem ht hz.1)
      (transformed_min_of_original hα hβ.le hγ ht hz.1 hz.2)
    change depthCoordinate (t * z.2) = min (depthCoordinate t) (depthCoordinate (1 * p.2)) at he
    rw [one_mul] at he
    have hz₁ : t * z.2 ≤ 1 := (mul_le_of_le_one_right ht.1.le hz.1.2.2).trans ht.2
    rcases le_total t p.2 with h | h
    · rw [min_eq_left h]
      rw [min_eq_left (depthCoordinate_strictMono.monotoneOn ht.2 hp.2.2 h)] at he
      simpa only [physicalDepth_depthCoordinate ht.2, physicalDepth_depthCoordinate hz₁] using
        congrArg physicalDepth he
    · rw [min_eq_right h]
      rw [min_eq_right (depthCoordinate_strictMono.monotoneOn hp.2.2 ht.2 h)] at he
      simpa only [physicalDepth_depthCoordinate hp.2.2, physicalDepth_depthCoordinate hz₁] using
        congrArg physicalDepth he

private theorem convex_min_inside_shell
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} (hf : ConvexOn ℝ s f)
    {z₀ z : E} (hz₀ : z₀ ∈ s) (hz : z ∈ s) (hmin : f z ≤ f z₀)
    {r : ℝ} (hr : 0 < r)
    (hsep : ∀ w ∈ s, dist w z₀ = r → f z₀ < f w) :
    dist z z₀ < r := by
  by_contra! hfar
  have hd : 0 < dist z z₀ := hr.trans_le hfar
  let t := r / dist z z₀
  have ht : 0 ≤ t := div_nonneg hr.le hd.le
  have ht₁ : t ≤ 1 := (div_le_one hd).mpr hfar
  have hleft : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hsum : 1 - t + t = 1 := sub_add_cancel ..
  let w := (1 - t) • z₀ + t • z
  have hw : w ∈ s := hf.1 hz₀ hz hleft ht hsum
  have hradial : w - z₀ = t • (z - z₀) := by
    dsimp only [w]
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hdist : dist w z₀ = r := by
    rw [dist_eq_norm, hradial, norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm]
    exact div_mul_cancel₀ r hd.ne'
  have hconv := hf.2 hz₀ hz hleft ht hsum
  have hweighted : (1 - t) * f z₀ + t * f z ≤ f z₀ := by
    calc
      _ ≤ (1 - t) * f z₀ + t * f z₀ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hmin ht)
      _ = _ := by ring
  exact (hsep w hw hdist).not_ge (hconv.trans hweighted)

private theorem tendsto_local_convex_min_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {s : Set E} {f g : E → ℝ} {z₀ : E} (hz₀ : z₀ ∈ s)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hstrict : ∀ z ∈ s, z ≠ z₀ → f z₀ < f z)
    {R : ℝ} (hR : 0 < R) (hclosed : IsClosed (s ∩ closedBall z₀ R))
    {l : Filter ℝ} (hlimit : Tendsto (fun δ : ℝ => δ) l (𝓝 0)) {z : ℝ → E}
    (hopt : ∀ᶠ δ in l,
      z δ ∈ s ∧ IsMinOn (fun w => f w - δ * g w) s (z δ) ∧
        ConvexOn ℝ s (fun w => f w - δ * g w)) :
    Tendsto z l (𝓝 z₀) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  let r := min R (ε / 2)
  have hr : 0 < r := lt_min hR (half_pos hε)
  have hrR : r ≤ R := min_le_left ..
  have hrε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  let K := sphere z₀ r ∩ (s ∩ closedBall z₀ R)
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right hclosed
  have hKs : K ⊆ s := fun _ hw => hw.2.1
  obtain ⟨m, hm, hmle⟩ := hK.exists_forall_le' (hf.mono hKs) (a := f z₀) (by
    intro w hw
    have hd : dist w z₀ = r := mem_sphere.mp hw.1
    exact hstrict w (hKs hw) (by
      rintro rfl
      exact hr.ne' (by simpa only [dist_self] using hd.symm)))
  have hcg : ContinuousOn (fun w => |g w - g z₀|) K :=
    ((hg.mono hKs).sub continuousOn_const).abs
  obtain ⟨C, hC⟩ := hK.bddAbove_image hcg
  let M := max C 0
  have hM₀ : 0 ≤ M := le_max_right _ _
  have hM (w : E) (hw : w ∈ K) : |g w - g z₀| ≤ M :=
    (hC (mem_image_of_mem _ hw)).trans (le_max_left _ _)
  have hgap : 0 < m - f z₀ := sub_pos.mpr hm
  have hMpos : 0 < M + 1 := by positivity
  have hδ := (Metric.tendsto_nhds.1 hlimit) ((m - f z₀) / (M + 1))
    (div_pos hgap hMpos)
  filter_upwards [hδ, hopt] with δ hδ ⟨hz, hmin, hconv⟩
  have habs : |δ| < (m - f z₀) / (M + 1) := by
    simpa only [Real.dist_eq, sub_zero] using hδ
  have hsep (w : E) (hw : w ∈ s) (hd : dist w z₀ = r) :
      f z₀ - δ * g z₀ < f w - δ * g w := by
    have hwK : w ∈ K :=
      ⟨mem_sphere.mpr hd, hw, mem_closedBall.mpr (hd.le.trans hrR)⟩
    have hpert : δ * (g w - g z₀) ≤ |δ| * M := by
      calc
        δ * (g w - g z₀) ≤ |δ * (g w - g z₀)| := le_abs_self _
        _ = |δ| * |g w - g z₀| := abs_mul _ _
        _ ≤ |δ| * M := mul_le_mul_of_nonneg_left (hM w hwK) (abs_nonneg _)
    have hsmall := (lt_div_iff₀ hMpos).mp habs
    linarith [hmle w hwK, abs_nonneg δ]
  exact (convex_min_inside_shell hconv hz₀ hz (hmin hz₀) hr hsep).trans hrε

private theorem depthTriangle_locallyClosed {z : ℝ × ℝ} (hz : z ∈ depthTriangle 1) :
    ∃ R > 0, IsClosed (depthTriangle 1 ∩ closedBall z R) := by
  let R := min (z.1 / 2) ((z.2 - z.1) / 4)
  have hR : 0 < R := lt_min (half_pos hz.1) (by linarith [hz.2.1])
  refine ⟨R, hR, ?_⟩
  have hclosed : IsClosed ({w : ℝ × ℝ | w.2 ≤ 1} ∩ closedBall z R) :=
    (isClosed_le continuous_snd continuous_const).inter isClosed_closedBall
  convert hclosed using 1
  ext w
  constructor
  · intro hw
    exact ⟨hw.1.2.2, hw.2⟩
  · intro hw
    have hd := mem_closedBall.mp hw.2
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hd
    have h₁ := (abs_le.mp hd.1).1
    have h₂ := (abs_le.mp hd.1).2
    have h₃ := (abs_le.mp hd.2).1
    have hRa : R ≤ z.1 / 2 := min_le_left ..
    have hRab : R ≤ (z.2 - z.1) / 4 := min_le_right ..
    exact ⟨⟨by linarith [hz.1], by linarith [hz.2.1], hw.1⟩, hw.2⟩

private theorem transformedCost_continuousOn (α β γ : ℝ) :
    ContinuousOn (transformedCost α β γ) (depthTriangle 1) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have ha : 0 < z.1 := hz.1
  have hb : 0 < z.2 := ha.trans hz.2.1
  have hgap : 0 < z.2 - z.1 := sub_pos.mpr hz.2.1
  have hs : 0 < 2 - z.1 - z.2 := by linarith [hz.2.1, hz.2.2]
  have ha' : 0 < 2 - z.1 := by linarith [hz.2.1, hz.2.2]
  have hb' : 0 < 2 - z.2 := by linarith [hz.2.2]
  unfold transformedCost
  fun_prop (disch := positivity)

private theorem transformedCost_perturbation (α β δ : ℝ) :
    transformedCost α β (α - δ) =
      fun z => transformedCost α β α z - δ * transformedCost 0 0 1 z := by
  funext z
  unfold transformedCost
  ring

private theorem weighted_optimal_right_parameters {α : ℝ} (hα : 0 < α) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 α := by
  have hle : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Iio α :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hα)
  filter_upwards [self_mem_nhdsWithin, hle] with δ hδ hδ'
  exact ⟨hδ, hδ'.le⟩

private theorem weighted_optimizer_tendsto {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {opt : ℝ → ℝ × ℝ} (hopt : ∀ δ ∈ Icc (0 : ℝ) α,
      opt δ ∈ legalRatios ∧ IsMinOn
        (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ)) :
    Tendsto opt (𝓝[>] (0 : ℝ)) (𝓝 (opt 0)) := by
  have h₁ : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hcoord : depthCoordinate 1 = 1 := by norm_num [depthCoordinate]
  let z := fun δ => transformRatios 1 (opt δ)
  have hz {δ : ℝ} (hδ : δ ∈ Icc 0 α) : z δ ∈ depthTriangle 1 := by
    simpa only [z, hcoord] using transformRatios_mem h₁ (hopt δ hδ).1
  have hmin {δ : ℝ} (hδ : δ ∈ Icc 0 α) :
      IsMinOn (transformedCost α β (α - δ)) (depthTriangle 1) (z δ) := by
    simpa only [z, hcoord] using
      transformed_min_of_original hα.le hβ.le (sub_nonneg.mpr hδ.2)
        h₁ (hopt δ hδ).1 (hopt δ hδ).2
  have hzero : (0 : ℝ) ∈ Icc 0 α := ⟨le_rfl, hα.le⟩
  have hm₀ : IsMinOn (transformedCost α β α) (depthTriangle 1) (z 0) := by
    simpa only [sub_zero] using hmin hzero
  have hz₀ := hz hzero
  have hc := transformedCost_strictConvex hα.le hβ hα.le
  have hs : ∀ w ∈ depthTriangle 1, w ≠ z 0 →
      transformedCost α β α (z 0) < transformedCost α β α w := by
    intro w hw hne
    apply lt_of_le_of_ne (hm₀ hw)
    intro he
    have hmw : IsMinOn (transformedCost α β α) (depthTriangle 1) w :=
      fun p hp => he ▸ hm₀ hp
    exact hne (hc.eq_of_isMinOn hmw hm₀ hw hz₀)
  obtain ⟨R, hR, hclosed⟩ := depthTriangle_locallyClosed hz₀
  have hδ := weighted_optimal_right_parameters hα
  have ht : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 (z 0)) := by
    apply tendsto_local_convex_min_perturbation hz₀
      (transformedCost_continuousOn α β α) (transformedCost_continuousOn 0 0 1)
      hs hR hclosed (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [hδ] with δ hδ
    have hd : δ ∈ Icc 0 α := ⟨hδ.1.le, hδ.2⟩
    refine ⟨hz hd, ?_, ?_⟩
    · rw [← transformedCost_perturbation]
      exact hmin hd
    · rw [← transformedCost_perturbation]
      exact (transformedCost_strictConvex hα.le hβ (sub_nonneg.mpr hd.2)).convexOn
  have hi : Continuous (inverseRatios 1) := by
    unfold inverseRatios physicalDepth
    fun_prop
  have ht' := (hi.continuousAt (x := z 0)).tendsto.comp ht
  rw [show inverseRatios 1 (z 0) = opt 0 from
    inverseRatios_transformRatios h₁ (hopt 0 hzero).1] at ht'
  apply ht'.congr'
  filter_upwards [hδ] with δ hd
  exact inverseRatios_transformRatios h₁ (hopt δ ⟨hd.1.le, hd.2⟩).1

private theorem outer_root_stationarity {α δ A x q : ℝ}
    (hy : 1 - q ^ 2 ≠ 0) (hg : 1 - x - q ^ 2 ≠ 0)
    (hmin : IsLocalMin
      (fun s : ℝ => (A + α / (4 * (1 - s ^ 2)) -
        δ * ((1 + s) / (2 * (1 - s ^ 2) ^ 2))) / (1 - x - s ^ 2)) q) :
    q * (α * (1 - x - q ^ 2) / (2 * (1 - q ^ 2) ^ 2) +
      2 * (A + α / (4 * (1 - q ^ 2)))) =
    δ * ((1 + q) * (1 + 3 * q) * (1 - x - q ^ 2) / (2 * (1 - q ^ 2) ^ 3) +
      2 * q * ((1 + q) / (2 * (1 - q ^ 2) ^ 2))) := by
  have hs : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * q) q := by
    convert ((hasDerivAt_id q).pow 2).const_sub 1 using 1 <;> simp <;> ring
  have hgap : HasDerivAt (fun s : ℝ => 1 - x - s ^ 2) (-2 * q) q := by
    convert ((hasDerivAt_id q).pow 2).const_sub (1 - x) using 1 <;> simp <;> ring
  have hbase : HasDerivAt (fun s : ℝ => α / (4 * (1 - s ^ 2)))
      (q * α / (2 * (1 - q ^ 2) ^ 2)) q := by
    convert (hasDerivAt_const q α).fun_div (hs.const_mul 4)
      (mul_ne_zero (by norm_num) hy) using 1
    field_simp [hy] <;> ring
  have houter : HasDerivAt (fun s : ℝ => (1 + s) / (2 * (1 - s ^ 2) ^ 2))
      ((1 + q) * (1 + 3 * q) / (2 * (1 - q ^ 2) ^ 3)) q := by
    have hd : HasDerivAt (fun s : ℝ => 2 * (1 - s ^ 2) ^ 2)
        (-8 * q * (1 - q ^ 2)) q := by
      convert (hs.fun_pow 2).const_mul 2 using 1 <;> norm_num <;> ring
    convert ((hasDerivAt_id q).const_add 1).fun_div hd
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)) using 1
    all_goals simp only [id_eq]
    field_simp [hy] <;> ring
  have hfull := ((hbase.const_add A).sub (houter.const_mul δ)).div hgap hg
  change HasDerivAt (fun s : ℝ => (A + α / (4 * (1 - s ^ 2)) -
    δ * ((1 + s) / (2 * (1 - s ^ 2) ^ 2))) / (1 - x - s ^ 2)) _ q at hfull
  have hz := hmin.deriv_eq_zero
  rw [hfull.deriv] at hz
  have hnum := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ hg)
  simp only [Pi.sub_apply] at hnum
  linear_combination hnum

private def scaleOneInnerCost (α β x : ℝ) : ℝ :=
  (α + β) * triplePositiveFactor 1 x - α / (4 * x)

private theorem weightedCost_root_slice {α β δ x q : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : δ ≤ α)
    (hx : 0 < x) (hq : 0 ≤ q) (hgap : x < 1 - q ^ 2) :
    weightedCost α β (α - δ) 1 x (1 - q ^ 2) =
      (8 - 2 * x) * ((scaleOneInnerCost α β x + α / (4 * (1 - q ^ 2)) -
        δ * ((1 + q) / (2 * (1 - q ^ 2) ^ 2))) / (1 - x - q ^ 2)) -
        2 * scaleOneInnerCost α β x := by
  rw [weightedCost_eq_scalar hα hβ (sub_nonneg.mpr hδ) ⟨zero_lt_one, le_rfl⟩
    hx hgap (sub_le_self _ (sq_nonneg q))]
  change ((8 - 2 * (1 * (1 - q ^ 2))) *
      ((α + β) * triplePositiveFactor 1 x - α * 1 / (4 * x)) +
      (8 - 2 * (1 * x)) * ((α - δ - α) * triplePositiveFactor 1 (1 - q ^ 2) +
        α * 1 / (4 * (1 - q ^ 2)))) / (1 - q ^ 2 - x) = _
  have hP : triplePositiveFactor 1 (1 - q ^ 2) = (1 + q) / (2 * (1 - q ^ 2) ^ 2) := by
    unfold triplePositiveFactor
    rw [one_mul, sub_sub_cancel, Real.sqrt_sq_eq_abs, abs_of_nonneg hq]
  rw [hP]
  simp only [one_mul, mul_one, sub_sub_cancel_left]
  change ((8 - 2 * (1 - q ^ 2)) * scaleOneInnerCost α β x +
      (8 - 2 * x) * (-δ * ((1 + q) / (2 * (1 - q ^ 2) ^ 2)) +
        α / (4 * (1 - q ^ 2)))) / (1 - q ^ 2 - x) = _
  generalize scaleOneInnerCost α β x = A
  generalize ((1 + q) / (2 * (1 - q ^ 2) ^ 2)) = P
  generalize α / (4 * (1 - q ^ 2)) = C
  rw [show 1 - q ^ 2 - x = 1 - x - q ^ 2 by ring]
  have hg : 1 - x - q ^ 2 ≠ 0 := by linarith
  field_simp [hg]
  ring

private theorem weighted_outer_root_stationary {α β δ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 < β) (hδ : δ ∈ Ioc 0 α) {z : ℝ × ℝ}
    (hz : z ∈ legalRatios)
    (hm : IsMinOn (fun u : ℝ × ℝ => weightedCost α β (α - δ) 1 u.1 u.2) legalRatios z) :
    let x := z.1
    let q := Real.sqrt (1 - z.2)
    let A := scaleOneInnerCost α β x
    q * (α * (1 - x - q ^ 2) / (2 * (1 - q ^ 2) ^ 2) +
      2 * (A + α / (4 * (1 - q ^ 2)))) =
    δ * ((1 + q) * (1 + 3 * q) * (1 - x - q ^ 2) / (2 * (1 - q ^ 2) ^ 3) +
      2 * q * ((1 + q) / (2 * (1 - q ^ 2) ^ 2))) := by
  dsimp only
  let x := z.1
  let q := Real.sqrt (1 - z.2)
  let A := scaleOneInnerCost α β x
  have hy₁ : z.2 < 1 := (weighted_outer_endpoint_criterion hα hβ
    (sub_nonneg.mpr hδ.2)).2.2 (sub_lt_self _ hδ.1) z ⟨hz, hm⟩
  have hq : 0 < q := Real.sqrt_pos.2 (sub_pos.mpr hy₁)
  have hq_sq : 1 - q ^ 2 = z.2 := by
    nlinarith only [Real.sq_sqrt (sub_nonneg.mpr hz.2.2)]
  have hx : 0 < x := hz.1
  have hgap : x < 1 - q ^ 2 := hq_sq.symm ▸ hz.2.1
  have hevent : ∀ᶠ s : ℝ in 𝓝 q, 0 < s ∧ x < 1 - s ^ 2 := by
    have hc : ContinuousAt (fun s : ℝ => 1 - s ^ 2) q := by fun_prop
    filter_upwards [Ioi_mem_nhds hq, hc.preimage_mem_nhds (Ioi_mem_nhds hgap)] with s hs hu
    exact ⟨hs, hu⟩
  have hl : IsLocalMin
      (fun s : ℝ => (A + α / (4 * (1 - s ^ 2)) -
        δ * ((1 + s) / (2 * (1 - s ^ 2) ^ 2))) / (1 - x - s ^ 2)) q := by
    filter_upwards [hevent] with s hs
    have hle := hm (show (x, 1 - s ^ 2) ∈ legalRatios from
      ⟨hx, hs.2, sub_le_self _ (sq_nonneg s)⟩)
    change weightedCost α β (α - δ) 1 x z.2 ≤ weightedCost α β (α - δ) 1 x (1 - s ^ 2)
      at hle
    rw [← hq_sq, weightedCost_root_slice hα hβ.le hδ.2 hx hq.le hgap,
      weightedCost_root_slice hα hβ.le hδ.2 hx hs.1.le hs.2] at hle
    have hpos : 0 < 8 - 2 * x := by
      dsimp only [x]
      linarith [hz.2.1, hz.2.2]
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hle]
  exact outer_root_stationarity (by rw [hq_sq]; exact (hz.1.trans hz.2.1).ne')
    (by linarith) hl

private theorem scaleOneInnerCost_pos {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hx : 0 < x) (hx₁ : x < 1) : 0 < scaleOneInnerCost α β x := by
  have hnum : 0 < 2 * (1 + Real.sqrt (1 - x)) - x := by
    linarith [Real.sqrt_nonneg (1 - x)]
  have hP : 0 < triplePositiveFactor 1 x := by
    unfold triplePositiveFactor
    positivity
  have hsplit : scaleOneInnerCost α β x =
      α * ((2 * (1 + Real.sqrt (1 - x)) - x) / (4 * x ^ 2)) +
      β * triplePositiveFactor 1 x := by
    unfold scaleOneInnerCost triplePositiveFactor
    simp only [one_mul]
    field_simp [hx.ne']
    ring
  rw [hsplit]
  positivity

/-- The scale-one outer depth leaves the endpoint at quadratic order as its
tolerance decreases from the anchor tolerance. -/
theorem weighted_outer_quadratic_gap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (opt : ℝ → ℝ × ℝ) (hopt : ∀ δ ∈ Icc (0 : ℝ) α,
      opt δ ∈ legalRatios ∧ IsMinOn
        (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ)) :
    let x₀ := (opt 0).1
    let A₀ := (α + β) * triplePositiveFactor 1 x₀ - α / (4 * x₀)
    let C := (1 - x₀) / (4 * A₀ + α * (2 - x₀))
    0 < C ∧
      Tendsto (fun δ => Real.sqrt (1 - (opt δ).2) / δ) (𝓝[>] (0 : ℝ)) (𝓝 C) ∧
      Tendsto (fun δ => (1 - (opt δ).2) / δ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (C ^ 2)) := by
  dsimp only
  let x₀ := (opt 0).1
  let A₀ := scaleOneInnerCost α β x₀
  let C := (1 - x₀) / (4 * A₀ + α * (2 - x₀))
  change 0 < C ∧ _ ∧ _
  let x := fun δ : ℝ => (opt δ).1
  let q := fun δ : ℝ => Real.sqrt (1 - (opt δ).2)
  let D := fun p : ℝ × ℝ =>
    α * (1 - p.1 - p.2 ^ 2) / (2 * (1 - p.2 ^ 2) ^ 2) +
      2 * (scaleOneInnerCost α β p.1 + α / (4 * (1 - p.2 ^ 2)))
  let N := fun p : ℝ × ℝ =>
    (1 + p.2) * (1 + 3 * p.2) * (1 - p.1 - p.2 ^ 2) / (2 * (1 - p.2 ^ 2) ^ 3) +
      2 * p.2 * ((1 + p.2) / (2 * (1 - p.2 ^ 2) ^ 2))
  have h_one : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hzero : (0 : ℝ) ∈ Icc 0 α := ⟨le_rfl, hα.le⟩
  have hopt₀ := hopt 0 hzero
  rw [sub_zero] at hopt₀
  have hy₀ := (weighted_outer_endpoint_criterion hα.le hβ hα.le).2.1.mpr le_rfl
    1 h_one (opt 0) hopt₀
  have hx₀ : 0 < x₀ := hopt₀.1.1
  have hx₁ : x₀ < 1 := hopt₀.1.2.1.trans_le hopt₀.1.2.2
  have hApos : 0 < A₀ := scaleOneInnerCost_pos hα.le hβ hx₀ hx₁
  have hden : 0 < 4 * A₀ + α * (2 - x₀) :=
    add_pos (by positivity) (mul_pos hα (by linarith))
  have hC : 0 < C := div_pos (sub_pos.mpr hx₁) hden
  have hoptT := weighted_optimizer_tendsto hα hβ hopt
  have hxT : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 x₀) :=
    continuous_fst.continuousAt.tendsto.comp hoptT
  have hsndT : Tendsto (fun δ : ℝ => (opt δ).2) (𝓝[>] (0 : ℝ)) (𝓝 (opt 0).2) :=
    continuous_snd.continuousAt.tendsto.comp hoptT
  have hdepthT : Tendsto (fun δ : ℝ => 1 - (opt δ).2) (𝓝[>] (0 : ℝ))
      (𝓝 (1 - (opt 0).2)) := tendsto_const_nhds.sub hsndT
  have hqT : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [q, hy₀, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hdepthT
  have hpair := hxT.prodMk_nhds hqT
  have hDc : ContinuousAt D (x₀, 0) := by
    unfold D scaleOneInnerCost triplePositiveFactor
    fun_prop (disch := simp [hx₀.ne'])
  have hNc : ContinuousAt N (x₀, 0) := by
    unfold N
    fun_prop (disch := norm_num)
  have hD : Tendsto (fun δ => D (x δ, q δ)) (𝓝[>] (0 : ℝ)) (𝓝 (D (x₀, 0))) :=
    hDc.tendsto.comp hpair
  have hN : Tendsto (fun δ => N (x δ, q δ)) (𝓝[>] (0 : ℝ)) (𝓝 (N (x₀, 0))) :=
    hNc.tendsto.comp hpair
  have hD₀ : D (x₀, 0) = (4 * A₀ + α * (2 - x₀)) / 2 := by
    dsimp only [D, A₀]
    norm_num
    ring
  have hN₀ : N (x₀, 0) = (1 - x₀) / 2 := by norm_num [N]
  have hDpos : 0 < D (x₀, 0) := by
    rw [hD₀]
    exact half_pos hden
  have hDE : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < D (x δ, q δ) :=
    hD.eventually (Ioi_mem_nhds hDpos)
  have hδ := weighted_optimal_right_parameters hα
  have hND : N (x₀, 0) / D (x₀, 0) = C := by
    rw [hD₀, hN₀, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hratio : Tendsto (fun δ => q δ / δ) (𝓝[>] (0 : ℝ)) (𝓝 C) := by
    have h := hN.div hD hDpos.ne'
    rw [hND] at h
    apply h.congr'
    filter_upwards [hδ, hDE] with δ hδ hDE
    have hmin := hopt δ ⟨hδ.1.le, hδ.2⟩
    have he := weighted_outer_root_stationary hα.le hβ hδ hmin.1 hmin.2
    change q δ * D (x δ, q δ) = δ * N (x δ, q δ) at he
    apply (div_eq_div_iff hDE.ne' hδ.1.ne').2
    rw [mul_comm (N (x δ, q δ))]
    exact he.symm
  refine ⟨hC, hratio, ?_⟩
  apply (hratio.pow 2).congr'
  filter_upwards [hδ] with δ hδ
  have hbound := (hopt δ ⟨hδ.1.le, hδ.2⟩).1.2.2
  simp only [q, div_pow, Real.sq_sqrt (sub_nonneg.mpr hbound)]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
