/- GID: D5/S3/Geometry/AngularReadouts/ProjectiveCosineGates
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ProjectiveCosineGates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Linearly independent thresholded squared-cosine gates on projective directions. -/

import D5.S3.Geometry.AngularReadouts.SignedCosineRigidity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Projectivization.Basic

namespace D5.S3.Geometry.AngularReadouts.ProjectiveCosineGates

open Filter Set Polynomial Cardinal
open scoped RealInnerProductSpace BigOperators Topology LinearAlgebra.Projectivization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open SignedCosineRigidity (squaredCosine)

theorem cosine_smul_right (q k : E) (s : ℝ) (hs : s ≠ 0) :
    squaredCosine q (s • k) = squaredCosine q k := by
  rw [squaredCosine, squaredCosine, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs]
  rw [show ‖q‖ ^ 2 * (s ^ 2 * ‖k‖ ^ 2) = s ^ 2 * (‖q‖ ^ 2 * ‖k‖ ^ 2) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hs)

/-- A thresholded squared-cosine gate on nonzero queries, indexed by a projective direction. -/
noncomputable def gate (t : ℝ) (k : ℙ ℝ E) (q : {x : E // x ≠ 0}) : ℝ :=
  max 0 (squaredCosine (q : E) k.rep - t)

private noncomputable def unit (k : E) : E := ‖k‖⁻¹ • k

private theorem unit_norm {k : E} (hk : k ≠ 0) : ‖unit k‖ = 1 := by
  have hn := norm_pos_iff.mpr hk
  rw [unit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

private theorem gate_unit (t : ℝ) (k : ℙ ℝ E) (q : {x : E // x ≠ 0}) :
    gate t k q = max 0 (squaredCosine (q : E) (unit k.rep) - t) := by
  rw [unit, cosine_smul_right _ _ _ (inv_ne_zero (norm_ne_zero_iff.mpr k.rep_nonzero))]
  rfl

private theorem unit_smul_projective (k j : ℙ ℝ E) (s : ℝ)
    (h : unit k.rep = s • unit j.rep) : k = j := by
  have e : k.rep = (‖k.rep‖ * s * ‖j.rep‖⁻¹) • j.rep := by
    calc
      k.rep = ‖k.rep‖ • unit k.rep := by
        rw [unit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr k.rep_nonzero), one_smul]
      _ = _ := by rw [h, unit, smul_smul, smul_smul, mul_assoc]
  rw [← k.mk_rep, ← j.mk_rep]
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨_, e.symm⟩

private theorem inner_unit_right (a b : E) : ⟪a, unit b⟫ = ‖b‖⁻¹ * ⟪a, b⟫ := by
  rw [unit, real_inner_smul_right]

private theorem rank_pair_lt (dim : 3 ≤ Module.rank ℝ E) (a b : E) :
    Submodule.span ℝ ({a,b} : Set E) ≠ ⊤ := by
  intro eq
  have h := rank_span_le (R := ℝ) ({a,b} : Set E)
  rw [eq, rank_top] at h
  have bound : #({a,b} : Set E) ≤ 2 := by
    have p : #({a,b} : Set E) ≤ #({b} : Set E) + 1 := Cardinal.mk_insert_le
    rw [Cardinal.mk_singleton, one_add_one_eq_two] at p
    exact p
  exact (by norm_num : ¬ (3 : Cardinal) ≤ 2) (dim.trans (h.trans bound))

private theorem orthogonal_pair (dim : 3 ≤ Module.rank ℝ E) (a b : E) :
    ∃ z : E, ‖z‖ = 1 ∧ ⟪a, z⟫ = 0 ∧ ⟪b, z⟫ = 0 := by
  let K : Submodule ℝ E := Submodule.span ℝ ({a,b} : Set E)
  have hK : K ≠ ⊤ := rank_pair_lt dim a b
  obtain ⟨x, hx⟩ : ∃ x : E, x ∉ K := by
    by_contra! hall
    exact hK (Submodule.eq_top_iff'.mpr hall)
  let _ : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (by simp)
  obtain ⟨y, hy, z, hz, hsum⟩ := K.exists_add_mem_mem_orthogonal x
  have hn : z ≠ 0 := by
    intro e
    rw [e, add_zero] at hsum
    exact hx (hsum ▸ hy)
  refine ⟨unit z, unit_norm hn, ?_, ?_⟩
  · rw [inner_unit_right, hz a (Submodule.subset_span (by simp)), mul_zero]
  · rw [inner_unit_right, hz b (Submodule.subset_span (by simp)), mul_zero]

private theorem projection_not_zero {e y : E} (he : ‖e‖ = 1)
    (hne : ∀ s : ℝ, y ≠ s • e) :
    ∃ u : E, u ∈ (ℝ ∙ e)ᗮ ∧ ⟪y,u⟫ ≠ 0 := by
  let z := y - ⟪e,y⟫ • e
  have hz : ⟪e,z⟫ = 0 := by
    simp [z, inner_sub_right, real_inner_smul_right, he]
  have nz : z ≠ 0 := fun h => hne _ (sub_eq_zero.mp h)
  refine ⟨z, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz, ?_⟩
  have hEq : y = z + ⟪e,y⟫ • e := (sub_add_cancel _ _).symm
  calc
    ⟪y,z⟫ = ⟪z,z⟫ := by
      conv_lhs => rw [hEq]
      simp [inner_add_left, real_inner_smul_left, hz]
    _ ≠ 0 := by rwa [inner_self_ne_zero]


private theorem separating_unit {ι : Type*} [Finite ι] (dim : 3 ≤ Module.rank ℝ E)
    (e : E) (he : ‖e‖ = 1) (k : ι → E) (hk : ∀ i, ∀ s : ℝ, k i ≠ s • e) :
    ∃ u : E, ‖u‖ = 1 ∧ ⟪e,u⟫ = 0 ∧ ∀ i, ⟪k i,u⟫ ≠ 0 := by
  let f (i : ι) : Module.Dual ℝ E := innerₗ E (k i)
  obtain ⟨v, hv, avoid⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (ℝ ∙ e)ᗮ f (fun i => projection_not_zero he (hk i))
  by_cases h : v = 0
  · obtain ⟨z, hz, hez, _⟩ := orthogonal_pair dim e e
    refine ⟨z, hz, hez, fun i => ?_⟩
    exact (avoid i (by rw [h, map_zero])).elim
  refine ⟨unit v, unit_norm h, ?_, fun i => ?_⟩
  · rw [inner_unit_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv, mul_zero]
  · rw [inner_unit_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr h)) (avoid i)

private theorem special_circle {ι : Type*} [Finite ι] (dim : 3 ≤ Module.rank ℝ E)
    (e : E) (he : ‖e‖ = 1) (k : ι → E) (hk : ∀ i, ∀ s : ℝ, k i ≠ s • e) :
    ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪e,u⟫ = 0 ∧ ⟪e,v⟫ = 0 ∧ ⟪u,v⟫ = 0 ∧
      ∀ i, ⟪k i,u⟫ ≠ 0 := by
  obtain ⟨u, hu, heu, ha⟩ := separating_unit dim e he k hk
  obtain ⟨v, hv, hev, huv⟩ := orthogonal_pair dim e u
  exact ⟨u, v, hu, hv, heu, hev, huv, ha⟩

private noncomputable def circle (u v : E) (s : ℝ) : E :=
  (2 * s / (1 + s^2)) • u + ((1 - s^2) / (1 + s^2)) • v

private theorem circle_norm (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u,v⟫ = 0)
    (s : ℝ) : ‖circle u v s‖ ^ 2 = 1 := by
  have hd : 1 + s^2 ≠ 0 := by positivity
  rw [circle, norm_add_sq_real, norm_smul, norm_smul, hu, hv, real_inner_smul_left,
    real_inner_smul_right, huv, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs,
    sq_abs]
  field_simp
  ring

private theorem finite_bad (a b c t : ℝ) (hb : b ≠ 0) :
    {s : ℝ | (a + 2*s/(1+s^2)*b + (1-s^2)/(1+s^2)*c)^2 = t}.Finite := by
  let p : ℝ[X] := (C a * (1 + X^2) + 2*X*C b + (1-X^2)*C c)^2 - C t * (1 + X^2)^2
  have pe (s : ℝ) : p.eval s = (a * (1+s^2) + 2*s*b + (1-s^2)*c)^2 - t * (1+s^2)^2 := by
    simp [p]
  have nz : p ≠ 0 := by
    intro h
    have h₀ := pe 0
    have h₁ := pe 1
    have hm := pe (-1)
    rw [h, eval_zero] at h₀ h₁ hm
    norm_num at h₀ h₁ hm
    have ha : a = 0 := by
      apply (mul_eq_zero.mp (show a * b = 0 by nlinarith)).resolve_right hb
    have hc : c ^ 2 = b ^ 2 := by rw [ha] at h₀ h₁; nlinarith
    have h₂ := pe 2
    have h₃ := pe (-2)
    rw [h, eval_zero, ha] at h₂ h₃
    norm_num at h₂ h₃
    rw [ha] at h₁
    exact hb (sq_eq_zero_iff.mp (by nlinarith))
  apply (Polynomial.finite_setOfPred_isRoot nz).subset
  intro s hs
  change (a + 2*s/(1+s^2)*b + (1-s^2)/(1+s^2)*c)^2 = t at hs
  have hd : 1 + s^2 ≠ 0 := by positivity
  change p.eval s = 0
  rw [pe, ← hs]
  field_simp
  ring

private theorem boundary {ι : Type*} [Finite ι] (dim : 3 ≤ Module.rank ℝ E)
    (t : ℝ) (ht₁ : t < 1) (e : E) (he : ‖e‖ = 1)
    (k : ι → E) (hk : ∀ i, ∀ s : ℝ, k i ≠ s • e) :
    ∃ w : E, ‖w‖ ^ 2 = 1 ∧ ⟪e,w⟫ = 0 ∧
      ∀ i, ⟪k i, Real.sqrt t • e + Real.sqrt (1-t) • w⟫ ^ 2 ≠ t := by
  obtain ⟨u, v, hu, hv, heu, hev, huv, havoid⟩ := special_circle dim e he k hk
  let bad (i : ι) := {s : ℝ |
    (Real.sqrt t * ⟪k i,e⟫ + 2*s/(1+s^2)* (Real.sqrt (1-t)*⟪k i,u⟫) +
      (1-s^2)/(1+s^2)* (Real.sqrt (1-t)*⟪k i,v⟫))^2 = t}
  have hf (i : ι) : (bad i).Finite :=
    finite_bad _ _ _ _ (mul_ne_zero (Real.sqrt_pos.2 (sub_pos.mpr ht₁)).ne' (havoid i))
  obtain ⟨s, hs⟩ := (Set.finite_iUnion hf).exists_notMem
  refine ⟨circle u v s, circle_norm u v hu hv huv s, ?_, fun i hi => ?_⟩
  · simp [circle, inner_add_right, real_inner_smul_right, heu, hev]
  · apply hs (Set.mem_iUnion.mpr ⟨i, ?_⟩)
    change _ = t
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, circle, inner_add_right,
      real_inner_smul_right, real_inner_smul_right] at hi
    convert hi using 1
    ring

private theorem positivePart_nondiff
    (f : ℝ → ℝ) (d : ℝ) (hd : 0 < d) (hf : HasDerivAt f d 0)
    (he : f 0 = 0) (hneg : ∀ᶠ s in 𝓝[Set.Iio 0] (0 : ℝ), f s ≤ 0)
    (hpos : ∀ᶠ s in 𝓝[Set.Ioi 0] (0 : ℝ), 0 ≤ f s) :
    ¬ DifferentiableAt ℝ (fun s => max 0 (f s)) 0 := by
  intro h
  have dl : HasDerivWithinAt (fun s => max 0 (f s)) 0 (Set.Iio 0) 0 := by
    apply (hasDerivWithinAt_const _ _ _).congr_of_eventuallyEq
    · filter_upwards [hneg] with s hs using max_eq_left hs
    · simp [he]
  have dr : HasDerivWithinAt (fun s => max 0 (f s)) d (Set.Ioi 0) 0 := by
    apply hf.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [hpos] with s hs using max_eq_right hs
    · simp [he]
  have e₁ := (uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv _ h.hasDerivAt.hasDerivWithinAt dl
  have e₂ := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ h.hasDerivAt.hasDerivWithinAt dr
  exact hd.ne' (e₂.symm.trans e₁)

private theorem positivePart_differentiable (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f 0)
    (hn : f 0 ≠ 0) : DifferentiableAt ℝ (fun s => max 0 (f s)) 0 := by
  rcases lt_or_gt_of_ne hn with hn | hn
  · apply (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hf.continuousAt.eventually_lt continuousAt_const hn] with s hs
    exact max_eq_left hs.le
  · apply hf.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hn] with s hs
    exact max_eq_right hs.le

private noncomputable def excess (t : ℝ) (k q : E) : ℝ := ⟪k,q⟫ ^ 2 - t * ‖q‖ ^ 2

/-- Multiply the gate by query norm squared to obtain the clipped quadratic. -/
theorem gate_excess (t : ℝ) (k : ℙ ℝ E) (q : {x : E // x ≠ 0}) :
    ‖(q : E)‖ ^ 2 * gate t k q = max 0 (excess t (unit k.rep) q) := by
  rw [gate_unit, squaredCosine, unit_norm k.rep_nonzero, one_pow, mul_one, real_inner_comm]
  have hn : 0 < ‖(q : E)‖ ^ 2 := pow_pos (norm_pos_iff.mpr q.2) _
  rw [mul_max_of_nonneg _ _ hn.le, mul_zero, mul_sub, mul_comm _ (_ / _),
    div_mul_cancel₀ _ hn.ne']
  unfold excess
  rw [mul_comm (‖(q : E)‖ ^ 2) t]

private theorem along_diff (t : ℝ) (k q e : E) :
    DifferentiableAt ℝ (fun r : ℝ => excess t k (q + r • e)) 0 := by
  simp only [excess, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    inner_add_right, real_inner_smul_right]
  fun_prop

private theorem only_target_nondiff (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (q e : E)
    (hq : ‖q‖ ^ 2 = 1) (he : ‖e‖ = 1) (hqe : ⟪e,q⟫ = Real.sqrt t) :
    ¬ DifferentiableAt ℝ (fun r : ℝ => max 0 (excess t e (q+r • e))) 0 := by
  let d := 2 * Real.sqrt t * (1-t)
  have hd : 0 < d := by dsimp [d]; positivity
  let f (r : ℝ) := r * (d + (1-t) * r)
  have heq (r : ℝ) : excess t e (q + r • e) = f r := by
    rw [excess, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, one_pow, hqe, norm_add_sq_real, hq, norm_smul,
      he, Real.norm_eq_abs, real_inner_smul_right, real_inner_comm e q, hqe]
    simp only [mul_one, sq_abs]
    have hsq := Real.sq_sqrt ht.le
    dsimp [f, d]
    nlinarith
  simp_rw [heq]
  have hh : HasDerivAt (fun r : ℝ => d + (1-t) * r) (1-t) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (1-t)).const_add d)
  have hf : HasDerivAt f d 0 := by
    simpa [f, Pi.mul_def] using (hasDerivAt_id (0 : ℝ)).mul hh
  have hc : ContinuousAt (fun r : ℝ => d + (1-t) * r) 0 := hh.continuousAt
  have hpos : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < d + (1-t) * r :=
    continuousAt_const.eventually_lt hc (by simpa using hd)
  apply positivePart_nondiff f d hd hf (by simp [f])
  · filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hr hneg
    exact mul_nonpos_of_nonpos_of_nonneg hneg.le hr.le
  · filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hr hpos'
    exact mul_nonneg hpos'.le hr.le

private theorem finite_independent_of_distinct {ι : Type*} [Fintype ι]
    (dim : 3 ≤ Module.rank ℝ E) (t : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    (k : ι → ℙ ℝ E) (hk : Function.Injective k) :
    LinearIndependent ℝ (fun i => gate t (k i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let y (j : ι) := unit (k j).rep
  let e := y i
  have he : ‖e‖ = 1 := unit_norm (k i).rep_nonzero
  let rest := {j : ι // j ≠ i}
  have hne (j : rest) (s : ℝ) : y j ≠ s • e := by
    intro h
    exact j.2 (hk (unit_smul_projective (k j) (k i) s h))
  obtain ⟨w, hw, hew, ha⟩ := boundary dim t ht₁ e he (fun (j : rest) => y j) hne
  let q := Real.sqrt t • e + Real.sqrt (1-t) • w
  have hq : ‖q‖ ^ 2 = 1 := by
    dsimp only [q]
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Real.sq_sqrt ht.le, Real.sq_sqrt (sub_nonneg.mpr ht₁.le), he, hw,
      real_inner_smul_left, real_inner_smul_right, hew]
    ring
  have hqe : ⟪e,q⟫ = Real.sqrt t := by
    simp [q, inner_add_right, real_inner_smul_right, he, hew]
  have qne : q ≠ 0 := by
    intro er
    rw [er, norm_zero] at hq
    norm_num at hq
  let line (r : ℝ) := q + r • e
  let g (j : ι) (r : ℝ) := max 0 (excess t (y j) (line r))
  have od (j : ι) (hj : j ≠ i) : DifferentiableAt ℝ (g j) 0 := by
    apply positivePart_differentiable _ (along_diff t (y j) q e)
    have h := ha (⟨j, hj⟩ : rest)
    change ⟪y j, q⟫ ^ 2 ≠ t at h
    simpa [excess, line, hq, sub_ne_zero] using h
  have nd : ¬ DifferentiableAt ℝ (g i) 0 := only_target_nondiff t ht ht₁ q e hq he hqe
  have line_ne : ∀ᶠ r in 𝓝 (0 : ℝ), line r ≠ 0 := by
    have h : ContinuousAt line (0 : ℝ) := by unfold line; fun_prop
    have h0 : line 0 ≠ 0 := by simpa [line] using qne
    exact h.eventually_ne h0
  have total : (fun r : ℝ => ∑ j, c j * g j r) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    filter_upwards [line_ne] with r hr
    let a : {x : E // x ≠ 0} := ⟨line r, hr⟩
    have h := congrFun hc a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    have factor (j : ι) : c j * g j r = ‖line r‖ ^ 2 * (c j * gate t (k j) a) := by
      rw [← mul_assoc, mul_comm (‖line r‖ ^ 2) (c j), mul_assoc]
      rw [show ‖line r‖ ^ 2 = ‖(a : E)‖ ^ 2 from rfl, gate_excess]
    simp only [factor, ← Finset.mul_sum, h, mul_zero]
  have comb : DifferentiableAt ℝ (fun r : ℝ => ∑ j, c j * g j r) 0 :=
    (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq total
  have without : DifferentiableAt ℝ (fun r : ℝ => ∑ j ∈ Finset.univ.erase i, c j * g j r) 0 := by
    apply DifferentiableAt.fun_sum
    intro j hj
    exact (od j (Finset.mem_erase.mp hj).1).const_mul (c j)
  have scaled : DifferentiableAt ℝ (fun r => c i * g i r) 0 := by
    have f := comb.sub without
    convert f using 1
    ext r
    change c i * g i r = (∑ j, c j * g j r) - ∑ j ∈ Finset.univ.erase i, c j * g j r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  by_contra nz
  apply nd
  have scaled' := scaled.const_mul ((c i)⁻¹)
  simpa only [← mul_assoc, inv_mul_cancel₀ nz, one_mul] using scaled'

/-- In real dimension at least three, distinct projective directions give linearly independent
thresholded squared-cosine gates on the nonzero queries for every threshold strictly between
zero and one. -/
theorem linearIndependent_gate (dim : 3 ≤ Module.rank ℝ E) (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    LinearIndependent ℝ (gate (E := E) t) := by
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  exact finite_independent_of_distinct dim t ht ht₁ Subtype.val Subtype.val_injective

end D5.S3.Geometry.AngularReadouts.ProjectiveCosineGates
