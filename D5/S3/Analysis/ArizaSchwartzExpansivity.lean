/- GID: D5/S3/Analysis/ArizaSchwartzExpansivity
   generality: G
   mirror-B: D5/B/S3/Analysis/ArizaSchwartzExpansivity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: First derivative orbits of odd polynomial composition are unbounded. -/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Positive expansivity of odd polynomial composition on Schwartz space

The greatest real preimages under the compositional square give bounded monotone
backward trajectories. Uniform derivative bounds would force every value of a
Schwartz function to be attained at one of finitely many fixed points.
-/

set_option autoImplicit false

open Filter Function Polynomial Set
open scoped SchwartzMap Topology

namespace D5.S3.Analysis.ArizaSchwartzExpansivity

noncomputable section

private theorem eventually_abs_lt_abs_eval (P : ℝ[X]) (hP : 1 < P.natDegree) :
    ∃ R : ℝ, ∀ x : ℝ, R < |x| → |x| < |P.eval x| := by
  have hdegree : (X : ℝ[X]).degree < P.degree := by
    exact degree_lt_degree (by simpa using hP)
  have hgrowth (x : ℝ) (hx : 1 < |P.eval x / x|) : |x| < |P.eval x| := by
    have hne : x ≠ 0 := by
      rintro rfl
      norm_num at hx
    rw [abs_div, lt_div_iff₀ (abs_pos.mpr hne), one_mul] at hx
    exact hx
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    ((P.abs_div_tendsto_atTop_atTop_of_degree_gt X hdegree X_ne_zero).eventually_gt_atTop 1)
  obtain ⟨b, hb⟩ := eventually_atBot.mp
    ((P.abs_div_tendsto_atBot_atTop_of_degree_gt X hdegree X_ne_zero).eventually_gt_atTop 1)
  refine ⟨max |a| |b|, fun x hx => ?_⟩
  apply hgrowth
  simp only [eval_X] at ha hb
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx
    exact ha x ((le_abs_self a).trans ((le_max_left _ _).trans hx.le))
  · rw [abs_of_nonpos hx0] at hx
    exact hb x (by linarith [neg_abs_le b, le_max_right |a| |b|])

private theorem eval_hasTemperateGrowth (P : ℝ[X]) : P.eval.HasTemperateGrowth := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : (p + q).eval = p.eval + q.eval := funext fun _ => Polynomial.eval_add
    rw [he]
    exact hp.add hq
  | monomial n a =>
    have he : (monomial n a).eval = (fun _ : ℝ => a) * (fun x : ℝ => x) ^ n :=
      funext fun x => eval_monomial
    rw [he]
    exact (HasTemperateGrowth.const a).mul (HasTemperateGrowth.id'.pow n)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- The continuous linear composition operator with real polynomial symbol of degree greater
than one. The scalar field can be real or complex. -/
def polynomialCompCLM (P : ℝ[X]) (hP : 1 < P.natDegree) : 𝓢(ℝ, E) →L[𝕜] 𝓢(ℝ, E) :=
  SchwartzMap.compCLM 𝕜 (eval_hasTemperateGrowth P) (by
    obtain ⟨R, hR⟩ := eventually_abs_lt_abs_eval P hP
    refine ⟨1, max 1 R, fun x => ?_⟩
    rw [pow_one, Real.norm_eq_abs, Real.norm_eq_abs]
    have hC : 1 ≤ max 1 R := le_max_left _ _
    have hq : 0 ≤ |P.eval x| := abs_nonneg _
    by_cases hx : R < |x|
    · exact (hR x hx).le.trans (by nlinarith)
    · exact (le_of_not_gt hx).trans ((le_max_right _ _).trans (by nlinarith)))

private theorem polynomialCompCLM_iterate_apply (P : ℝ[X]) (hP : 1 < P.natDegree)
    (f : 𝓢(ℝ, E)) (n : ℕ) (x : ℝ) :
    ((polynomialCompCLM (𝕜 := 𝕜) P hP)^[n] f) x = f (P.eval^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    change ((polynomialCompCLM (𝕜 := 𝕜) P hP)^[n] f) (P.eval x) = _
    exact ih _

private theorem finite_eval_fiber (Q : ℝ[X]) (hQ : 1 < Q.natDegree) (y : ℝ) :
    {x : ℝ | Q.eval x = y}.Finite := by
  have hne : Q - C y ≠ 0 := by
    intro he
    have hc := congrArg natDegree (sub_eq_zero.mp he)
    simp at hc
    omega
  simpa only [IsRoot, eval_sub, eval_C, sub_eq_zero] using finite_setOfPred_isRoot hne

private theorem finite_eval_fixed (Q : ℝ[X]) (hQ : 1 < Q.natDegree) :
    {x : ℝ | Q.eval x = x}.Finite := by
  have hne : Q - X ≠ 0 := by
    intro he
    have hc := congrArg natDegree (sub_eq_zero.mp he)
    simp at hc
    omega
  simpa only [IsRoot, eval_sub, eval_X, sub_eq_zero] using finite_setOfPred_isRoot hne

private theorem greatestPreimage (q : ℝ → ℝ) (hq : Continuous q)
    (h_bot : Tendsto q atBot atBot) (h_top : Tendsto q atTop atTop)
    (h_finite : ∀ y, {x | q x = y}.Finite) :
    ∃ r : ℝ → ℝ, StrictMono r ∧ LeftInverse q r := by
  let r (y : ℝ) := sSup {x | q x = y}
  have hgreatest (y : ℝ) : IsGreatest {x | q x = y} (r y) := by
    have h_lower := (h_bot.eventually_le_atBot y).exists
    have h_upper := (h_top.eventually_ge_atTop y).exists
    have hne : {x | q x = y}.Nonempty :=
      mem_range_of_exists_le_of_exists_ge hq h_lower h_upper
    exact hne.isGreatest_csSup (h_finite y)
  have hright : LeftInverse q r := fun y => (hgreatest y).1
  refine ⟨r, fun y z hyz => ?_, hright⟩
  obtain ⟨b, hb, hzb⟩ := ((eventually_gt_atTop (r y)).and (h_top.eventually_gt_atTop z)).exists
  have hz : z ∈ Icc (q (r y)) (q b) := ⟨(hright y).trans_le hyz.le, hzb.le⟩
  obtain ⟨a, ha, haz⟩ := intermediate_value_Icc hb.le hq.continuousOn hz
  have hra : r y < a := ha.1.lt_of_ne fun he => hyz.ne ((hright y).symm.trans (he ▸ haz))
  exact hra.trans_le ((hgreatest z).2 haz)

private theorem inverseIterates_tendsto_fixed (q r : ℝ → ℝ) (hq : Continuous q)
    (hexpand : ∃ R : ℝ, ∀ x, R < |x| → |x| < |q x|)
    (hr : Monotone r) (hinv : LeftInverse q r) (y : ℝ) :
    ∃ t, q t = t ∧ Tendsto (fun n => r^[n] y) atTop (𝓝 t) := by
  obtain ⟨R₀, hR₀⟩ := hexpand
  let R := max R₀ |y|
  have horbit (n : ℕ) : |r^[n] y| ≤ R := by
    induction n with
    | zero => exact le_max_right _ _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      by_contra! h
      have hg := hR₀ _ ((le_max_left _ _).trans_lt h)
      rw [hinv] at hg
      exact ((h.trans hg).not_ge ih)
  have hlim : ∃ t, Tendsto (fun n => r^[n] y) atTop (𝓝 t) := by
    rcases le_total y (r y) with hy | hy
    · exact ⟨_, tendsto_atTop_ciSup (hr.monotone_iterate_of_le_map hy)
        ⟨R, forall_mem_range.mpr fun n => (le_abs_self _).trans (horbit n)⟩⟩
    · exact ⟨_, tendsto_atTop_ciInf (hr.antitone_iterate_of_map_le hy)
        ⟨-R, forall_mem_range.mpr fun n => (abs_le.mp (horbit n)).1⟩⟩
  obtain ⟨t, ht⟩ := hlim
  have hshift := (tendsto_add_atTop_iff_nat 1).mpr ht
  have hforward : Tendsto (fun n => q (r^[n + 1] y)) atTop (𝓝 (q t)) :=
    (hq.tendsto t).comp hshift
  simp only [Function.iterate_succ_apply', show ∀ x, q (r x) = x from hinv] at hforward
  exact ⟨t, tendsto_nhds_unique hforward ht, ht⟩

private theorem eval_tails (Q : ℝ[X]) (hodd : Odd Q.natDegree) (hQ : 1 < Q.natDegree)
    (hpos : 0 < Q.leadingCoeff) :
    Tendsto Q.eval atBot atBot ∧ Tendsto Q.eval atTop atTop := by
  have hdeg : 0 < Q.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  refine ⟨?_, Q.tendsto_atTop_of_leadingCoeff_nonneg hdeg hpos.le⟩
  have h : Tendsto (Q.comp (-X)).eval atTop atBot :=
    (Q.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos
      (by simpa only [degree_comp_neg_X] using hdeg)
      (by rw [comp_neg_X_leadingCoeff_eq, hodd.neg_one_pow]; linarith)
  simpa only [Function.comp_def, eval_comp, eval_neg, eval_X, neg_neg] using
    h.comp tendsto_neg_atBot_atTop

private theorem derivative_unbounded_of_inverse_orbits
    (Q : ℝ[X]) (hQ : 1 < Q.natDegree)
    (h_bot : Tendsto Q.eval atBot atBot) (h_top : Tendsto Q.eval atTop atTop)
    (f : 𝓢(ℝ, E)) (hf : f ≠ 0) (B : ℝ) :
    ∃ n : ℕ, ∃ x : ℝ, B < ‖deriv (f ∘ Q.eval^[n]) x‖ := by
  by_contra! hbound
  obtain ⟨r, hr, hinv⟩ :=
    greatestPreimage Q.eval Q.continuous h_bot h_top (finite_eval_fiber Q hQ)
  let g (n : ℕ) : 𝓢(ℝ, E) := (polynomialCompCLM (𝕜 := ℝ) Q hQ)^[n] f
  have happly (n : ℕ) : (g n : ℝ → E) = f ∘ Q.eval^[n] :=
    funext (polynomialCompCLM_iterate_apply (𝕜 := ℝ) Q hQ f n)
  have himage : range (f : ℝ → E) ⊆ f '' {t | Q.eval t = t} := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨t, ht, hlim⟩ := inverseIterates_tendsto_fixed Q.eval r Q.continuous
      (eventually_abs_lt_abs_eval Q hQ) hr.monotone hinv y
    refine ⟨t, ht, ?_⟩
    have hfix (n : ℕ) : Q.eval^[n] t = t := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply, ht, ih]
    have hdiff (n : ℕ) : ‖f y - f t‖ ≤ B * ‖r^[n] y - t‖ := by
      have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (f := g n) (fun x _ => (g n).differentiableAt)
        (fun x _ => by rw [happly n]; exact hbound n x)
        (mem_univ t) (mem_univ (r^[n] y))
      rw [happly n, Function.comp_apply, Function.comp_apply, hfix n, hinv.iterate n y] at h
      exact h
    have hzero : Tendsto (fun n : ℕ => B * ‖r^[n] y - t‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := B)).mul
        (hlim.sub (tendsto_const_nhds (x := t))).norm
    have hle : ‖f y - f t‖ ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hzero hdiff
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm
  have hfinite := ((finite_eval_fixed Q hQ).image (f : ℝ → E)).subset himage
  have hsingleton := (isPreconnected_range f.continuous).isDiscrete_iff_subsingleton.mp
    hfinite.isDiscrete
  have hconst (x : ℝ) : f x = f 0 := hsingleton (mem_range_self _) (mem_range_self _)
  have hdecay : Tendsto (f : ℝ → E) atTop (𝓝 0) :=
    f.tendsto_cocompact.mono_left atTop_le_cocompact
  have hfun : (f : ℝ → E) = fun _ => f 0 := funext hconst
  rw [hfun] at hdecay
  have h0 : f 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hdecay
  exact hf (SchwartzMap.ext fun x => (hconst x).trans h0)

/-- The weighted Schwartz norm from Ariza's equation (2.1). The outer supremum is a
maximum over the derivative orders from zero through `m`. -/
def arizaNorm (m : ℕ) (f : 𝓢(ℝ, E)) : ℝ :=
  ⨆ j : Fin (m + 1), ⨆ x : ℝ, (1 + |x|) ^ m * ‖iteratedDeriv j.val f x‖

private theorem weightedDeriv_le_arizaNorm (m : ℕ) (f : 𝓢(ℝ, E))
    (j : Fin (m + 1)) (x : ℝ) :
    (1 + |x|) ^ m * ‖iteratedDeriv j.val f x‖ ≤ arizaNorm m f := by
  have hbound :
      ∃ C : ℝ, ∀ (i : Fin (m + 1)) (t : ℝ),
        (1 + |t|) ^ m * ‖iteratedDeriv i.val f t‖ ≤ C := by
    refine ⟨2 ^ m * ((Finset.Iic (m, m)).sup
      (fun a => SchwartzMap.seminorm ℝ a.1 a.2)) f, fun i t => ?_⟩
    simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, m))
        le_rfl (Nat.le_of_lt_succ i.isLt) f t)
  obtain ⟨C, hC⟩ := hbound
  unfold arizaNorm
  refine (le_ciSup (f := fun t : ℝ => (1 + |t|) ^ m * ‖iteratedDeriv j.val f t‖)
    ⟨C, forall_mem_range.mpr (hC j)⟩ x).trans ?_
  exact le_ciSup (f := fun i : Fin (m + 1) =>
    ⨆ t : ℝ, (1 + |t|) ^ m * ‖iteratedDeriv i.val f t‖) (Finite.bddAbove_range _) j

/-- Ariza's question in §6(1). Every nonzero Schwartz function has an unbounded
positive orbit in the norm of index one, already witnessed by its unweighted
first derivatives. -/
theorem oddPolynomial_positiveExpansivity (P : ℝ[X]) (hodd : Odd P.natDegree)
    (hdeg : 3 ≤ P.natDegree) :
    let T := polynomialCompCLM (𝕜 := 𝕜) (E := E) P (by omega)
    (∀ (f : 𝓢(ℝ, E)) (n : ℕ) (x : ℝ), (T^[n] f) x = f (P.eval^[n] x)) ∧
    ∀ (f : 𝓢(ℝ, E)), f ≠ 0 → ∀ B : ℝ, ∃ (n : ℕ) (x : ℝ),
      B < ‖deriv (T^[n] f : ℝ → E) x‖ ∧
      ‖deriv (T^[n] f : ℝ → E) x‖ ≤ arizaNorm 1 (T^[n] f) := by
  dsimp only
  refine ⟨polynomialCompCLM_iterate_apply P (by omega), fun f hf B => ?_⟩
  let Q := P.comp P
  have hP : 1 < P.natDegree := by omega
  have hdegree : 1 < Q.natDegree := by
    rw [show Q.natDegree = P.natDegree * P.natDegree from natDegree_comp]
    have h := Nat.mul_le_mul hdeg hdeg
    omega
  have hQodd : Odd Q.natDegree := by
    simpa only [Q, natDegree_comp] using hodd.mul hodd
  have hlead : 0 < Q.leadingCoeff := by
    rw [show Q.leadingCoeff = P.leadingCoeff * P.leadingCoeff ^ P.natDegree from
      leadingCoeff_comp (by omega), ← pow_succ']
    exact (hodd.add_odd odd_one).pow_pos
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega)))
  obtain ⟨hbot, htop⟩ := eval_tails Q hQodd hdegree hlead
  obtain ⟨n, x, hx⟩ := derivative_unbounded_of_inverse_orbits Q hdegree hbot htop f hf B
  let g := (polynomialCompCLM (𝕜 := 𝕜) P hP)^[2 * n] f
  have hiter : P.eval^[2 * n] = Q.eval^[n] := by
    rw [Function.iterate_mul]
    congr 1
    funext t
    simp [Q, eval_comp, Function.iterate_succ_apply]
  have hfun : (g : ℝ → E) = f ∘ Q.eval^[n] := by
    funext t
    exact (polynomialCompCLM_iterate_apply (𝕜 := 𝕜) P hP f (2 * n) t).trans
      (congrArg (fun k : ℝ → ℝ => f (k t)) hiter)
  refine ⟨2 * n, x, ?_, ?_⟩
  · exact hfun ▸ hx
  · have hweighted : (1 + |x|) * ‖deriv (g : ℝ → E) x‖ ≤ arizaNorm 1 g := by
      simpa only [pow_one, iteratedDeriv_one] using weightedDeriv_le_arizaNorm 1 g ⟨1, by decide⟩ x
    exact (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg x))).trans
      hweighted

end

end D5.S3.Analysis.ArizaSchwartzExpansivity
