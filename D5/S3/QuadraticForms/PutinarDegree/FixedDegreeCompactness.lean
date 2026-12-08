/- GID: D5/S3/QuadraticForms/PutinarDegree/FixedDegreeCompactness
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/PutinarDegree/FixedDegreeCompactness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every fixed full weighted degree cap excludes sufficiently small positive shifts. -/

import D5.S3.QuadraticForms.PutinarDegree.ZeroShift
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace D5.S3.QuadraticForms.PutinarDegree.FixedDegreeCompactness

open D5.S3.QuadraticForms.PutinarDegree.ZeroShift

noncomputable section

open Filter MvPolynomial
open scoped Topology

/-- The nodes are the fractions `i / (2 * (d + 1))` for `0 ≤ i ≤ d`. -/
private def interiorNode (d : ℕ) (i : Fin (d + 1)) : ℝ :=
  (i.val : ℝ) / (2 * ((d : ℝ) + 1))

private theorem node_denominator_pos (d : ℕ) : 0 < 2 * ((d : ℝ) + 1) := by
  positivity

private theorem interior_node_strict_mono (d : ℕ) : StrictMono (interiorNode d) := by
  intro i j hij
  have hval : i.val < j.val := hij
  unfold interiorNode
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hval) (node_denominator_pos d)

/-- The common set of nodes along each coordinate. -/
private def interiorNodes (d : ℕ) : Finset ℝ :=
  Finset.univ.map ⟨interiorNode d, (interior_node_strict_mono d).injective⟩

private theorem card_interior_nodes (d : ℕ) : (interiorNodes d).card = d + 1 := by
  simp [interiorNodes]

private theorem interior_nodes_subset (d : ℕ) :
    (interiorNodes d : Set ℝ) ⊆ Set.Ico 0 (1 / 2) := by
  intro x hx
  change x ∈ interiorNodes d at hx
  unfold interiorNodes at hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
  change 0 ≤ interiorNode d i ∧ interiorNode d i < (1 / 2 : ℝ)
  have hi : (i.val : ℝ) < (d : ℝ) + 1 := by
    exact_mod_cast i.isLt
  unfold interiorNode
  refine ⟨div_nonneg (Nat.cast_nonneg _) (node_denominator_pos d).le, ?_⟩
  apply (div_lt_iff₀ (node_denominator_pos d)).mpr
  linarith

/-- The Cartesian square of the interior nodes. -/
private def gridPoints (d : ℕ) : Finset (Fin 2 → ℝ) :=
  Fintype.piFinset fun _ => interiorNodes d

private abbrev Grid (d : ℕ) := {a : Fin 2 → ℝ // a ∈ gridPoints d}

private theorem grid_coordinate_mem {d : ℕ} (a : Grid d) (i : Fin 2) :
    a.val i ∈ Set.Ico (0 : ℝ) (1 / 2) := by
  have ha : a.val ∈ Fintype.piFinset (fun _ : Fin 2 => interiorNodes d) := a.property
  exact interior_nodes_subset d (Fintype.mem_piFinset.mp ha i)

/-- Evaluate a polynomial of total degree at most `k` at all points of the degree-`d` grid. -/
private def gridEvaluation (k d : ℕ) : restrictTotalDegree (Fin 2) ℝ k →ₗ[ℝ] (Grid d → ℝ) :=
  LinearMap.pi fun a =>
    (aeval a.val).toLinearMap.comp (restrictTotalDegree (Fin 2) ℝ k).subtype

@[simp]
private theorem grid_evaluation_apply {k d : ℕ} (p : restrictTotalDegree (Fin 2) ℝ k) (a : Grid d) :
    gridEvaluation k d p a = eval a.val (p : MvPolynomial (Fin 2) ℝ) := by
  simp [gridEvaluation, LinearMap.comp_apply]

/-- Agreement on the grid determines every coefficient for any degree cap `k ≤ d`. -/
private theorem grid_evaluation_injective {k d : ℕ} (hkd : k ≤ d) :
    Function.Injective (gridEvaluation k d) := by
  classical
  refine (injective_iff_map_eq_zero (gridEvaluation k d)).mpr ?_
  intro p hp
  apply Subtype.ext
  change (p : MvPolynomial (Fin 2) ℝ) = 0
  by_contra hne
  have hzero : ∀ a ∈ gridPoints d, eval a (p : MvPolynomial (Fin 2) ℝ) = 0 := by
    intro a ha
    simpa only [grid_evaluation_apply, Pi.zero_apply] using congrFun hp (⟨a, ha⟩ : Grid d)
  have hbound :
      (((gridPoints d).filter (fun a => eval a (p : MvPolynomial (Fin 2) ℝ) = 0)).card : ℚ≥0) /
          ((interiorNodes d).card : ℚ≥0) ^ 2 ≤
        ((p : MvPolynomial (Fin 2) ℝ).totalDegree : ℚ≥0) / ((interiorNodes d).card : ℚ≥0) := by
    unfold gridPoints
    simpa only [Nat.cast_pow] using schwartz_zippel_totalDegree hne (interiorNodes d)
  rw [Finset.filter_true_of_mem hzero, gridPoints, Fintype.card_piFinset_const,
    Nat.cast_pow] at hbound
  have hpos : (0 : ℚ≥0) < ((interiorNodes d).card : ℚ≥0) := by
    rw [card_interior_nodes]
    exact_mod_cast Nat.succ_pos d
  rw [div_self (pow_ne_zero 2 (ne_of_gt hpos))] at hbound
  have hdegree : (p : MvPolynomial (Fin 2) ℝ).totalDegree ≤ k :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) k (p : MvPolynomial (Fin 2) ℝ)).mp p.property
  have hlt : (p : MvPolynomial (Fin 2) ℝ).totalDegree < (interiorNodes d).card := by
    rw [card_interior_nodes]
    exact Nat.lt_succ_of_le (hdegree.trans hkd)
  have hlt' :
      ((p : MvPolynomial (Fin 2) ℝ).totalDegree : ℚ≥0) < ((interiorNodes d).card : ℚ≥0) := by
    exact_mod_cast hlt
  exact (not_lt_of_ge hbound) ((div_lt_one hpos).mpr hlt')

/-- Reconstruct a degree-capped polynomial from its grid values by a linear map. -/
private def gridReconstruction {k d : ℕ} :
    (Grid d → ℝ) →ₗ[ℝ] MvPolynomial.restrictTotalDegree (Fin 2) ℝ k :=
  (gridEvaluation k d).leftInverse

private theorem grid_reconstruction_grid_evaluation {k d : ℕ} (hkd : k ≤ d)
    (p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ k) :
    gridReconstruction (gridEvaluation k d p) = p :=
  LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot_of_injective (grid_evaluation_injective hkd)) p

/-- All three grid value vectors can be made to converge along one subsequence. -/
private theorem exists_grid_subsequence {d : ℕ} (values : ℕ → Fin 3 × Grid d → ℝ)
    (hvalues : ∀ n a, values n a ∈ Set.Icc (0 : ℝ) 3) :
    ∃ (limit : Fin 3 × Grid d → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (values ∘ φ) atTop (𝓝 limit) := by
  let box : Set (Fin 3 × Grid d → ℝ) := Set.Icc 0 (fun _ => 3)
  have hcompact : IsCompact box := isCompact_Icc
  have hmem (n : ℕ) : values n ∈ box := by
    exact ⟨fun a => (hvalues n a).1, fun a => (hvalues n a).2⟩
  obtain ⟨limit, -, φ, hφ, hlim⟩ := hcompact.tendsto_subseq hmem
  exact ⟨limit, φ, hφ, hlim⟩

/-- Convergent grid values determine a limit with the same degree cap.
Evaluation converges everywhere to that of the reconstructed polynomial. -/
private theorem exists_polynomial_limit_of_grid_tendsto {k d : ℕ} (hkd : k ≤ d)
    {p : ℕ → MvPolynomial (Fin 2) ℝ} (hp : ∀ n, (p n).totalDegree ≤ k)
    {v : Grid d → ℝ}
    (hv : Tendsto (fun n a => MvPolynomial.eval a.val (p n)) atTop (𝓝 v)) :
    ∃ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ k ∧
      ∀ a : Fin 2 → ℝ, Tendsto (fun n => MvPolynomial.eval a (p n)) atTop
        (𝓝 (MvPolynomial.eval a q)) := by
  let capped (n : ℕ) : MvPolynomial.restrictTotalDegree (Fin 2) ℝ k :=
    ⟨p n, (MvPolynomial.mem_restrictTotalDegree (Fin 2) k (p n)).mpr (hp n)⟩
  let q := gridReconstruction (k := k) v
  have hgrid : Tendsto (fun n a => gridEvaluation k d (capped n) a) atTop (𝓝 v) := by
    simpa only [grid_evaluation_apply, capped] using hv
  refine ⟨q.val, (MvPolynomial.mem_restrictTotalDegree (Fin 2) k q.val).mp q.property, ?_⟩
  intro a
  let L : MvPolynomial.restrictTotalDegree (Fin 2) ℝ k →ₗ[ℝ] ℝ :=
    (MvPolynomial.aeval a).toLinearMap.comp (MvPolynomial.restrictTotalDegree (Fin 2) ℝ k).subtype
  have hc : Continuous (L.comp (gridReconstruction (k := k) (d := d))) :=
    LinearMap.continuous_of_finiteDimensional _
  change Tendsto (fun n => L (capped n)) atTop (𝓝 (L q))
  refine Tendsto.congr ?_ ((hc.tendsto v).comp hgrid)
  intro n
  simp only [Function.comp_apply, LinearMap.comp_apply, grid_reconstruction_grid_evaluation hkd]

private theorem total_degree_generator (i : Fin 2) : (generator i).totalDegree = 2 := by
  have hpow : (-(X i ^ 2) : SquarePoly).totalDegree = 2 := by
    rw [totalDegree_neg, totalDegree_X_pow]
  have hlt : (1 : SquarePoly).totalDegree < (-(X i ^ 2) : SquarePoly).totalDegree := by
    rw [totalDegree_one, hpow]
    decide
  rw [generator, sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt hlt, hpow]

/-- A nonzero coefficient has exactly two fewer degrees available than its weighted product. -/
private theorem weighted_total_degree_le_iff (p : SquarePoly) (i : Fin 2) (d : ℕ) :
    (p * generator i).totalDegree ≤ d ↔ p = 0 ∨ 2 ≤ d ∧ p.totalDegree ≤ d - 2 := by
  by_cases hp : p = 0
  · subst p
    simp
  have hg : generator i ≠ 0 := by
    intro h
    have hdegree := total_degree_generator i
    rw [h, totalDegree_zero] at hdegree
    exact (by decide : (0 : ℕ) ≠ 2) hdegree
  rw [totalDegree_mul_of_isDomain hp hg, total_degree_generator]
  simp only [hp, false_or]
  omega

private theorem eval_generator_bounds {d : ℕ} (a : Grid d) (i : Fin 2) :
    (3 / 4 : ℝ) ≤ eval a.val (generator i) ∧ eval a.val (generator i) ≤ 1 := by
  have ha := grid_coordinate_mem a i
  have hsq := pow_le_pow_left₀ ha.1 ha.2.le 2
  rw [ZeroShift.eval_generator]
  constructor
  · calc
      (3 / 4 : ℝ) = 1 - (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ 1 - a.val i ^ 2 := sub_le_sub_left hsq 1
  · exact sub_le_self _ (sq_nonneg _)

private theorem grid_eval_bounds {d : ℕ} (a : Grid d) {δ : ℝ} (hδ : δ ≤ 1)
    {s₀ sₓ sᵧ : SquarePoly} (h₀ : GloballyNonnegative s₀) (hₓ : GloballyNonnegative sₓ)
    (hᵧ : GloballyNonnegative sᵧ)
    (heq : squareShift δ = s₀ + sₓ * generator 0 + sᵧ * generator 1) :
    eval a.val s₀ ∈ Set.Icc (0 : ℝ) 3 ∧
      eval a.val sₓ ∈ Set.Icc (0 : ℝ) 3 ∧ eval a.val sᵧ ∈ Set.Icc (0 : ℝ) 3 := by
  have gx := eval_generator_bounds a 0
  have gy := eval_generator_bounds a 1
  have gx_nonneg : 0 ≤ eval a.val (generator 0) := by linarith [gx.1]
  have gy_nonneg : 0 ≤ eval a.val (generator 1) := by linarith [gy.1]
  have hprod := (mul_le_of_le_one_left gy_nonneg gx.2).trans gy.2
  have hweighted_x := mul_nonneg (hₓ a.val) gx_nonneg
  have hweighted_y := mul_nonneg (hᵧ a.val) gy_nonneg
  have hx_scaled := mul_le_mul_of_nonneg_left gx.1 (hₓ a.val)
  have hy_scaled := mul_le_mul_of_nonneg_left gy.1 (hᵧ a.val)
  have hid := congrArg (fun p : SquarePoly => eval a.val p) heq
  simp only [squareShift, map_add, map_mul, eval_C] at hid
  have hsum :
      eval a.val s₀ + eval a.val sₓ * eval a.val (generator 0) +
        eval a.val sᵧ * eval a.val (generator 1) ≤ 2 := by
    rw [← hid]
    linarith
  refine ⟨⟨h₀ a.val, ?_⟩, ⟨hₓ a.val, ?_⟩, ⟨hᵧ a.val, ?_⟩⟩
  · linarith
  · linarith [h₀ a.val]
  · linarith [h₀ a.val]

private theorem exists_weighted_limit_of_grid_tendsto {d : ℕ} (i : Fin 2)
    {s : ℕ → SquarePoly} (hs : ∀ n, (s n * generator i).totalDegree ≤ d)
    {v : Grid d → ℝ} (hv : Tendsto (fun n a => eval a.val (s n)) atTop (𝓝 v)) :
    ∃ q : SquarePoly, (q * generator i).totalDegree ≤ d ∧
      ∀ a, Tendsto (fun n => eval a (s n)) atTop (𝓝 (eval a q)) := by
  by_cases hd : 2 ≤ d
  · have hs_cap (n : ℕ) : (s n).totalDegree ≤ d - 2 := by
      rcases (weighted_total_degree_le_iff (s n) i d).mp (hs n) with hzero | hcap
      · simp [hzero]
      · exact hcap.2
    obtain ⟨q, hq, heval⟩ :=
      exists_polynomial_limit_of_grid_tendsto (Nat.sub_le d 2) hs_cap hv
    exact ⟨q, (weighted_total_degree_le_iff q i d).mpr (.inr ⟨hd, hq⟩), heval⟩
  · have hs_zero (n : ℕ) : s n = 0 :=
      ((weighted_total_degree_le_iff (s n) i d).mp (hs n)).resolve_right
        (fun hcap => hd hcap.1)
    refine ⟨0, by simp, ?_⟩
    intro a
    simpa only [hs_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => eval a (0 : SquarePoly))
        atTop (𝓝 (eval a (0 : SquarePoly))))

private theorem globally_nonnegative_of_eval_tendsto {s : ℕ → SquarePoly} {q : SquarePoly}
    (hs : ∀ n, GloballyNonnegative (s n))
    (hlim : ∀ a, Tendsto (fun n => eval a (s n)) atTop (𝓝 (eval a q))) :
    GloballyNonnegative q := by
  intro a
  exact ge_of_tendsto' (hlim a) (fun n => hs n a)

private theorem square_shift_zero_eq_of_eval_tendsto {δ : ℕ → ℝ}
    {s₀ sₓ sᵧ : ℕ → SquarePoly} {q₀ qₓ qᵧ : SquarePoly}
    (hδ : Tendsto δ atTop (𝓝 0))
    (heq : ∀ n, squareShift (δ n) = s₀ n + sₓ n * generator 0 + sᵧ n * generator 1)
    (h₀ : ∀ a, Tendsto (fun n => eval a (s₀ n)) atTop (𝓝 (eval a q₀)))
    (hₓ : ∀ a, Tendsto (fun n => eval a (sₓ n)) atTop (𝓝 (eval a qₓ)))
    (hᵧ : ∀ a, Tendsto (fun n => eval a (sᵧ n)) atTop (𝓝 (eval a qᵧ))) :
    squareShift 0 = q₀ + qₓ * generator 0 + qᵧ * generator 1 := by
  apply MvPolynomial.funext
  intro a
  have hleft :
      Tendsto (fun n => eval a (squareShift (δ n))) atTop (𝓝 (eval a (squareShift 0))) := by
    simpa only [squareShift, map_add, map_mul, eval_C] using
      (tendsto_const_nhds (x := eval a (generator 0) * eval a (generator 1))).add hδ
  have hright :
      Tendsto (fun n => eval a (s₀ n + sₓ n * generator 0 + sᵧ n * generator 1)) atTop
        (𝓝 (eval a (q₀ + qₓ * generator 0 + qᵧ * generator 1))) := by
    simpa only [map_add, map_mul] using
      (((h₀ a).add ((hₓ a).mul_const (eval a (generator 0)))).add
        ((hᵧ a).mul_const (eval a (generator 1))))
  exact tendsto_nhds_unique_of_forall hleft hright
    (fun n => congrArg (fun p : SquarePoly => eval a p) (heq n))

private def gridValues {d : ℕ} (s₀ sₓ sᵧ : ℕ → SquarePoly)
    (n : ℕ) (j : Fin 3 × Grid d) : ℝ :=
  eval j.2.val (![s₀ n, sₓ n, sᵧ n] j.1)

/-- A sequence of decompositions at one weighted degree cap and shifts tending to zero
has a limit decomposition at the same cap. -/
theorem degree_bounded_decomposition_zero_of_tendsto {d : ℕ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδle : ∀ n, δ n ≤ 1)
    (h : ∀ n, HasDegreeBoundedDecomposition d (δ n)) :
    HasDegreeBoundedDecomposition d 0 := by
  classical
  unfold HasDegreeBoundedDecomposition at h
  choose s₀ sₓ sᵧ h₀ hₓ hᵧ hd₀ hdₓ hdᵧ heq using h
  have hvalues (n : ℕ) (j : Fin 3 × Grid d) :
      gridValues s₀ sₓ sᵧ n j ∈ Set.Icc (0 : ℝ) 3 := by
    rcases j with ⟨i, a⟩
    obtain ⟨hval₀, hvalₓ, hvalᵧ⟩ :=
      grid_eval_bounds a (hδle n) (h₀ n) (hₓ n) (hᵧ n) (heq n)
    fin_cases i
    · simpa [gridValues] using hval₀
    · simpa [gridValues] using hvalₓ
    · simpa [gridValues] using hvalᵧ
  obtain ⟨v, φ, hφ, hlim⟩ := exists_grid_subsequence (gridValues (d := d) s₀ sₓ sᵧ) hvalues
  have hcoord (i : Fin 3) :
      Tendsto (fun n (a : Grid d) => gridValues s₀ sₓ sᵧ (φ n) (i, a))
        atTop (𝓝 (fun a => v (i, a))) :=
    tendsto_pi_nhds.mpr fun a => (tendsto_pi_nhds.mp hlim) (i, a)
  have hgrid₀ :
      Tendsto (fun n (a : Grid d) => eval a.val (s₀ (φ n))) atTop (𝓝 (fun a => v (0, a))) := by
    simpa [gridValues] using hcoord 0
  have hgridₓ :
      Tendsto (fun n (a : Grid d) => eval a.val (sₓ (φ n))) atTop (𝓝 (fun a => v (1, a))) := by
    simpa [gridValues] using hcoord 1
  have hgridᵧ :
      Tendsto (fun n (a : Grid d) => eval a.val (sᵧ (φ n))) atTop (𝓝 (fun a => v (2, a))) := by
    simpa [gridValues] using hcoord 2
  obtain ⟨q₀, hq₀, hlim₀⟩ :=
    exists_polynomial_limit_of_grid_tendsto (le_refl d) (fun n => hd₀ (φ n)) hgrid₀
  obtain ⟨qₓ, hqₓ, hlimₓ⟩ :=
    exists_weighted_limit_of_grid_tendsto 0 (fun n => hdₓ (φ n)) hgridₓ
  obtain ⟨qᵧ, hqᵧ, hlimᵧ⟩ :=
    exists_weighted_limit_of_grid_tendsto 1 (fun n => hdᵧ (φ n)) hgridᵧ
  refine ⟨q₀, qₓ, qᵧ, globally_nonnegative_of_eval_tendsto (fun n => h₀ (φ n)) hlim₀,
    globally_nonnegative_of_eval_tendsto (fun n => hₓ (φ n)) hlimₓ,
    globally_nonnegative_of_eval_tendsto (fun n => hᵧ (φ n)) hlimᵧ, hq₀, hqₓ, hqᵧ, ?_⟩
  exact square_shift_zero_eq_of_eval_tendsto (hδ.comp hφ.tendsto_atTop)
    (fun n => heq (φ n)) hlim₀ hlimₓ hlimᵧ

def FixedDegreeObstruction : Prop :=
  ∀ d : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ δ : ℝ, 0 < δ → δ < η → ¬ HasDegreeBoundedDecomposition d δ

/-- For each weighted degree cap, sufficiently small positive shifts rule out a decomposition. -/
theorem fixed_degree_obstruction : FixedDegreeObstruction := by
  classical
  intro d
  by_contra hfail
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ HasDegreeBoundedDecomposition d δ := by
    by_contra hnone
    apply hfail
    refine ⟨ε, hε, ?_⟩
    intro δ hδ hlt hdecomp
    exact hnone ⟨δ, hδ, hlt, hdecomp⟩
  let radius (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hpos (n : ℕ) : 0 < radius n := by
    change 0 < ((n : ℝ) + 1)⁻¹
    positivity
  choose δ hδpos hδlt hdecomp using fun n => hsmall (radius n) (hpos n)
  have hradius : Tendsto radius atTop (𝓝 0) := by
    refine Tendsto.congr ?_
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
    intro n
    change ((n + 1 : ℕ) : ℝ)⁻¹ = ((n : ℝ) + 1)⁻¹
    exact congrArg (fun x : ℝ => x⁻¹) (Nat.cast_add_one n)
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hradius
      (fun n => (hδpos n).le) (fun n => (hδlt n).le)
  have hδle (n : ℕ) : δ n ≤ 1 := by
    apply (hδlt n).le.trans
    change ((n : ℝ) + 1)⁻¹ ≤ 1
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact inv_le_one_of_one_le₀ (by linarith)
  exact no_zero_shift d (degree_bounded_decomposition_zero_of_tendsto hδ hδle hdecomp)

end

end D5.S3.QuadraticForms.PutinarDegree.FixedDegreeCompactness
