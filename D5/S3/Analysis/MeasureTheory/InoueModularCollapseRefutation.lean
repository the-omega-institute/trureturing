/- GID: D5/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation
   generality: I
   mirror-B: D5/B/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Measure.Dirac.Basic, mathlib/module/Mathlib.MeasureTheory.Measure.Regular, mathlib/module/Mathlib.Topology.Instances.Int]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation.claim; result=D5/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation.result; claim=D5/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation.claim
   digest: Exponentially weighted counting measure on the integers refutes modular collapse. -/

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int

/-! # Inoué's Modular Collapse Conjecture

Conjecture 1, Definitions 1, 2 and 4, and identity (N1) of arXiv:2603.06174v2.
The integer witness also satisfies the right pushforward law of Definition 5.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology

namespace D5.S3.Analysis.MeasureTheory.InoueModularCollapseRefutation

noncomputable section

universe u

/-- Continuous multiplication and continuous division on both sides.
The two inverse laws for each division express existence and uniqueness. -/
private structure IsTopologicalQuasigroup {Q : Type u} [TopologicalSpace Q]
    (op : Q → Q → Q) : Prop where
  continuous_op : Continuous (fun p : Q × Q => op p.1 p.2)
  left_division : ∃ divide : Q → Q → Q,
    Continuous (fun p : Q × Q => divide p.1 p.2) ∧
      (∀ a b, op a (divide a b) = b) ∧ (∀ a b, divide a (op a b) = b)
  right_division : ∃ divide : Q → Q → Q,
    Continuous (fun p : Q × Q => divide p.1 p.2) ∧
      (∀ a b, op (divide a b) a = b) ∧ (∀ a b, divide a (op b a) = b)

private def MoufangN1 {Q : Type u} (op : Q → Q → Q) : Prop :=
  ∀ x y z, op (op (op x y) z) y = op x (op y (op z y))

/-- The left modular cocycle of a regular Borel measure collapses on every
locally compact Hausdorff topological quasigroup satisfying (N1). -/
def claim : Prop :=
  ∀ (Q : Type) [TopologicalSpace Q] [T2Space Q] [LocallyCompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q],
    ∀ (op : Q → Q → Q), IsTopologicalQuasigroup op → MoufangN1 op →
      ∀ (μ : Measure Q), μ.Regular →
        ∀ (j : Q → ℝ), (∀ a, 0 < j a) →
          (∀ a, Measure.map (op a) μ = ENNReal.ofReal (j a) • μ) →
          ∀ a, j a = 1

private theorem int_topologicalQuasigroup : IsTopologicalQuasigroup (fun a b : ℤ => a + b) := by
  refine ⟨continuous_of_discreteTopology, ?_, ?_⟩
  · refine ⟨fun a b => b - a, continuous_of_discreteTopology, ?_, ?_⟩
    · intro a b
      change a + (b - a) = b
      rw [add_comm a (b - a), sub_add_cancel]
    · intro a b
      change (a + b) - a = b
      rw [add_comm a b, add_sub_cancel_right]
  · exact ⟨fun a b => b - a, continuous_of_discreteTopology,
      fun a b => sub_add_cancel b a, fun a b => add_sub_cancel_right b a⟩

private theorem int_moufangN1 : MoufangN1 (fun a b : ℤ => a + b) := by
  intro x y z
  simp only [add_assoc]

private def weightedMeasure : Measure ℤ :=
  Measure.sum (fun n : ℤ => ENNReal.ofReal ((2 : ℝ) ^ n) • Measure.dirac n)

private def cocycle (a : ℤ) : ℝ := (2 : ℝ) ^ (-a)

private theorem two_zpow_pos (n : ℤ) : 0 < (2 : ℝ) ^ n :=
  zpow_pos (by norm_num) n

private theorem weightedMeasure_singleton (n : ℤ) :
    weightedMeasure {n} = ENNReal.ofReal ((2 : ℝ) ^ n) := by
  unfold weightedMeasure
  exact Measure.sum_smul_dirac_singleton

private theorem weightedMeasure_regular : weightedMeasure.Regular := by
  let : IsLocallyFiniteMeasure weightedMeasure := by
    refine ⟨fun n => ⟨{n}, by simp [nhds_discrete], ?_⟩⟩
    rw [weightedMeasure_singleton]
    exact ENNReal.ofReal_lt_top
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure weightedMeasure

private theorem weightedMeasure_rightPushforward (a : ℤ) :
    Measure.map (fun x : ℤ => x + a) weightedMeasure =
      ENNReal.ofReal (cocycle a) • weightedMeasure := by
  apply Measure.ext_of_singleton
  intro b
  have hpreimage : (fun x : ℤ => x + a) ⁻¹' ({b} : Set ℤ) = {b - a} := by
    apply Set.ext
    intro x
    change x + a = b ↔ x = b - a
    rw [eq_sub_iff_add_eq]
  have hmeas : Measurable (fun x : ℤ => x + a) := measurable_of_countable _
  rw [Measure.map_apply hmeas (measurableSet_singleton b), hpreimage]
  simp only [Measure.smul_apply, smul_eq_mul, weightedMeasure_singleton, cocycle]
  have hexponent : b - a = -a + b := by rw [sub_eq_add_neg, add_comm b (-a)]
  rw [hexponent, zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num),
    ENNReal.ofReal_mul (two_zpow_pos (-a)).le]

/-- The weighted integer measure has left modular scalar one half at translation by one. -/
theorem result : ¬ claim := by
  intro collapse
  unfold claim at collapse
  have hleft (a : ℤ) : Measure.map (fun x : ℤ => a + x) weightedMeasure =
      ENNReal.ofReal (cocycle a) • weightedMeasure := by
    have htranslations : (fun x : ℤ => a + x) = (fun x : ℤ => x + a) :=
      funext fun x => add_comm a x
    simpa only [htranslations] using weightedMeasure_rightPushforward a
  have hcollapse := collapse ℤ (fun a b => a + b) int_topologicalQuasigroup int_moufangN1
    weightedMeasure weightedMeasure_regular cocycle (fun a => two_zpow_pos (-a)) hleft 1
  have hone : cocycle 1 = 1 / 2 := by norm_num [cocycle]
  have hne : cocycle 1 ≠ 1 := by norm_num [hone]
  exact hne hcollapse

end

end D5.S3.Analysis.MeasureTheory.InoueModularCollapseRefutation
