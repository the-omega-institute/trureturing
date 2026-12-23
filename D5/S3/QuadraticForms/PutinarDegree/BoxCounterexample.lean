/- GID: D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/PutinarDegree/BoxCounterexample
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.claim; result=D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.result; claim=D5/S3/QuadraticForms/PutinarDegree/BoxCounterexample.claim
   digest: An Archimedean box family refutes Baldi–Kočvara Conjecture 3 for every positive exponent. -/

import D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin
import D5.S3.QuadraticForms.PutinarDegree.BoxFiniteCertificate
import D5.S3.QuadraticForms.PutinarDegree.BoxGrowth
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Counterexample to Baldi–Kočvara Conjecture 3

For arXiv:2612.07255v1, §§2.1 and 2.4, the degree is the least natural cap on
the full weighted summands, including the unweighted SOS. The condition number
is the reciprocal of the normalized BHC margin for the fixed box generators.
-/

namespace D5.S3.QuadraticForms.PutinarDegree.BoxCounterexample

open D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin
open D5.S3.QuadraticForms.PutinarDegree.BoxFamily
open D5.S3.QuadraticForms.PutinarDegree.BoxFiniteCertificate
open D5.S3.QuadraticForms.PutinarDegree.BoxGrowth

open Filter MvPolynomial
open scoped BigOperators Topology

noncomputable section

/-- The compact-superlevel-set characterization of Archimedeanness in §2.1. -/
def BoxArchimedean (g : Fin 3 → BoxPoly) : Prop :=
  ∃ p : BoxPoly, (∃ d : ℕ, PutinarAtMost g d p) ∧
    IsCompact {x : BoxPoint | 0 ≤ eval x p}

theorem box_generators_archimedean : BoxArchimedean boxGenerators := by
  let p : BoxPoly := 3 - X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2
  refine ⟨p, ?_, ?_⟩
  · obtain ⟨s₀, s, hs₀, hs, heq⟩ := box_archimedean_witness
    exact exists_putinar_at_most_of_sos hs₀ hs heq
  · have hclosed : IsClosed {x : BoxPoint | 0 ≤ eval x p} :=
      isClosed_le continuous_const (MvPolynomial.continuous_eval p)
    have hcompact : IsCompact (Set.Icc (fun _ : Fin 3 => (-2 : ℝ)) (fun _ => (2 : ℝ))) :=
      isCompact_Icc
    refine hcompact.of_isClosed_subset hclosed ?_
    intro x hx
    change 0 ≤ eval x p at hx
    have hx' : 0 ≤ 3 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 := by
      simpa [p, map_ofNat] using hx
    have hcoord (i : Fin 3) : |x i| ≤ 2 := by
      have hsq : x i ^ 2 ≤ (2 : ℝ) ^ 2 := by
        fin_cases i
        case' «0» => change x 0 ^ 2 ≤ (2 : ℝ) ^ 2
        case' «1» => change x 1 ^ 2 ≤ (2 : ℝ) ^ 2
        case' «2» => change x 2 ^ 2 ≤ (2 : ℝ) ^ 2
        all_goals
          nlinarith only [hx', sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using sq_le_sq.mp hsq
    change (∀ i, (-2 : ℝ) ≤ x i) ∧ (∀ i, x i ≤ (2 : ℝ))
    exact ⟨fun i => (abs_le.mp (hcoord i)).1, fun i => (abs_le.mp (hcoord i)).2⟩

/-- A real upper bound on the degree permits a certificate at some natural cap
whose real cast is at most that bound. -/
def PutinarDegreeAtMostReal (g : Fin 3 → BoxPoly) (p : BoxPoly) (bound : ℝ) : Prop :=
  ∃ d : ℕ, (d : ℝ) ≤ bound ∧ PutinarAtMost g d p

def boxCounterexampleShift (ε : ℝ) : ℝ :=
  boxGrowthShift (boxGrowthIndex ε)

def boxCounterexampleFamily (ε : ℝ) : BoxPoly :=
  boxFamily ε (boxCounterexampleShift ε)

def boxCounterexampleKappa (ε : ℝ) : ℝ :=
  boxKappa ε (boxCounterexampleShift ε)

private theorem box_counterexample_shift_bounds (ε : ℝ) :
    0 < boxCounterexampleShift ε ∧ boxCounterexampleShift ε ≤ 1 :=
  let h := box_growth_shift_spec (boxGrowthIndex ε)
  ⟨h.1, h.2.1⟩

private theorem box_counterexample_has_finite_certificate (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℕ, PutinarAtMost boxGenerators d (boxCounterexampleFamily ε) :=
  box_family_has_finite_certificate ε (boxCounterexampleShift ε) hε.le
    (box_counterexample_shift_bounds ε).1

/-- The minimum in §2.1, extended by zero off the positive parameter domain. -/
def boxCounterexampleDegree (ε : ℝ) : ℕ := by
  classical
  exact if hε : 0 < ε then Nat.find (box_counterexample_has_finite_certificate ε hε) else 0

theorem box_counterexample_degree_is_least (ε : ℝ) (hε : 0 < ε) :
    IsLeast {d : ℕ | PutinarAtMost boxGenerators d (boxCounterexampleFamily ε)}
      (boxCounterexampleDegree ε) := by
  classical
  unfold boxCounterexampleDegree
  rw [dite_eq_left hε]
  exact ⟨Nat.find_spec (box_counterexample_has_finite_certificate ε hε),
    fun _ hcert => Nat.find_min' (box_counterexample_has_finite_certificate ε hε) hcert⟩

theorem box_counterexample_degree_le_iff (ε bound : ℝ) (hε : 0 < ε) :
    (boxCounterexampleDegree ε : ℝ) ≤ bound ↔
      PutinarDegreeAtMostReal boxGenerators (boxCounterexampleFamily ε) bound := by
  have hleast := box_counterexample_degree_is_least ε hε
  constructor
  · intro h
    exact ⟨boxCounterexampleDegree ε, h, hleast.1⟩
  · rintro ⟨d, hd, hcert⟩
    have hle : boxCounterexampleDegree ε ≤ d := hleast.2 hcert
    exact (Nat.cast_le.mpr hle : (boxCounterexampleDegree ε : ℝ) ≤ (d : ℝ)).trans hd

theorem box_counterexample_kappa_tendsto :
    Tendsto boxCounterexampleKappa (𝓝[>] (0 : ℝ)) atTop := by
  have hdiv : Tendsto (fun ε : ℝ => 2 / ε) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  refine tendsto_atTop_mono' _ ?_ hdiv
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hsmall] with ε hε
  obtain ⟨hδ, hδle⟩ := box_counterexample_shift_bounds ε
  exact (box_kappa_bounds hε.1 hε.2.le hδ hδle).1

/-- Every positive cutoff contains a strict violation for the same family. -/
theorem box_counterexample_exceeds_power {C a r : ℝ} (hC : 0 < C) (ha : 0 < a) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧
      C * boxCounterexampleKappa ε ^ a < (boxCounterexampleDegree ε : ℝ) := by
  obtain ⟨ε, hε, hεr, hcap⟩ := box_growth_no_power_bound hC ha hr
  refine ⟨ε, hε, hεr, lt_of_not_ge ?_⟩
  intro hle
  obtain ⟨d, hd, hcert⟩ := (box_counterexample_degree_le_iff ε _ hε).mp hle
  exact hcap d hd hcert

/-- The paper's big-O for this family implies a certificate bound on a positive interval. -/
theorem exists_certificate_bound_of_is_big_o (a : ℝ)
    (h : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun ε => (boxCounterexampleDegree ε : ℝ))
      (fun ε => boxCounterexampleKappa ε ^ a)) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
      ∀ ε : ℝ, 0 < ε → ε < r → PutinarDegreeAtMostReal boxGenerators
        (boxCounterexampleFamily ε) (C * boxCounterexampleKappa ε ^ a) := by
  have hnorm (ε : ℝ) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 2) :
      ‖boxCounterexampleKappa ε ^ a‖ = boxCounterexampleKappa ε ^ a := by
    obtain ⟨hδ, hδle⟩ := box_counterexample_shift_bounds ε
    have hκ : 0 ≤ boxCounterexampleKappa ε :=
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε.le).trans
        (box_kappa_bounds hε hεsmall hδ hδle).1
    exact Real.norm_of_nonneg (Real.rpow_nonneg hκ _)
  have hnormDegree (ε : ℝ) : ‖(boxCounterexampleDegree ε : ℝ)‖ = (boxCounterexampleDegree ε : ℝ) :=
    Real.norm_of_nonneg (Nat.cast_nonneg _)
  obtain ⟨C, hC, hbound⟩ := Asymptotics.isBigO_iff'.mp h
  have hmem :
      {ε : ℝ | ‖(boxCounterexampleDegree ε : ℝ)‖ ≤ C * ‖boxCounterexampleKappa ε ^ a‖} ∈
        𝓝[>] (0 : ℝ) := hbound
  obtain ⟨r, hr, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hmem
  refine ⟨C, min r (1 / 2), hC, lt_min hr (by norm_num), ?_⟩
  intro ε hε hεr
  have hle := h (show ε ∈ Set.Ioo (0 : ℝ) r from ⟨hε, hεr.trans_le (min_le_left _ _)⟩)
  change ‖(boxCounterexampleDegree ε : ℝ)‖ ≤ C * ‖boxCounterexampleKappa ε ^ a‖ at hle
  rw [hnormDegree ε, hnorm ε hε (hεr.le.trans (min_le_right _ _))] at hle
  exact (box_counterexample_degree_le_iff ε _ hε).mp hle

theorem box_counterexample_no_power_bound :
    ¬ ∃ a C r : ℝ, 0 < a ∧ 0 < C ∧ 0 < r ∧
      ∀ ε : ℝ, 0 < ε → ε < r → PutinarDegreeAtMostReal boxGenerators
        (boxCounterexampleFamily ε) (C * boxCounterexampleKappa ε ^ a) := by
  rintro ⟨a, C, r, ha, hC, hr, h⟩
  obtain ⟨ε, hε, hεr, hexceeds⟩ := box_counterexample_exceeds_power hC ha hr
  exact (not_le_of_gt hexceeds) ((box_counterexample_degree_le_iff ε _ hε).mpr (h ε hε hεr))

/-- A single family on the fixed Archimedean box satisfies all the hypotheses
of Conjecture 3 and fails its conclusion for every family-dependent exponent. -/
theorem baldi_kocvara_conjecture_3_counterexample :
    BoxArchimedean boxGenerators ∧ (∃ x, BoxFeasible x) ∧
    (∀ ε : ℝ, 0 < ε →
      (∀ x, BoxFeasible x → 0 ≤ eval x (boxCounterexampleFamily ε)) ∧
      BoxBoundaryHessian (boxCounterexampleFamily ε) ∧
      IsLeast {d : ℕ | PutinarAtMost boxGenerators d (boxCounterexampleFamily ε)}
        (boxCounterexampleDegree ε)) ∧
    Tendsto boxCounterexampleKappa (𝓝[>] (0 : ℝ)) atTop ∧
    ¬ ∃ a : ℝ, 0 < a ∧
      Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun ε => (boxCounterexampleDegree ε : ℝ))
        (fun ε => boxCounterexampleKappa ε ^ a) := by
  refine ⟨box_generators_archimedean, ?_, ?_, box_counterexample_kappa_tendsto, ?_⟩
  · exact ⟨0, (box_feasible_iff 0).mpr (by norm_num [Set.mem_Icc])⟩
  · intro ε hε
    have hδ := (box_counterexample_shift_bounds ε).1
    exact ⟨fun _ hx => box_family_nonnegative hε.le hδ.le hx,
      box_family_boundary_hessian hε hδ, box_counterexample_degree_is_least ε hε⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨C, r, hC, hr, hbound⟩ := exists_certificate_bound_of_is_big_o a h
    exact box_counterexample_no_power_bound ⟨a, C, r, ha, hC, hr, hbound⟩

/-- Conjecture 3 specialized to the fixed generators and the selected one-parameter
family. The general published assertion implies this closed implication. -/
def claim : Prop :=
  BoxArchimedean boxGenerators →
  (∃ x, BoxFeasible x) →
  (∀ ε : ℝ, 0 < ε →
    (∀ x, BoxFeasible x → 0 ≤ eval x (boxCounterexampleFamily ε)) ∧
    BoxBoundaryHessian (boxCounterexampleFamily ε) ∧
    IsLeast {d : ℕ | PutinarAtMost boxGenerators d (boxCounterexampleFamily ε)}
      (boxCounterexampleDegree ε)) →
  Tendsto boxCounterexampleKappa (𝓝[>] (0 : ℝ)) atTop →
  ∃ a : ℝ, 0 < a ∧
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun ε => (boxCounterexampleDegree ε : ℝ))
      (fun ε => boxCounterexampleKappa ε ^ a)

/-- The fixed Archimedean family refutes the specialized conjecture. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨harch, hnonempty, hfamily, hlimit, hfailure⟩ :=
    baldi_kocvara_conjecture_3_counterexample
  exact hfailure (h harch hnonempty hfamily hlimit)

end

end D5.S3.QuadraticForms.PutinarDegree.BoxCounterexample
