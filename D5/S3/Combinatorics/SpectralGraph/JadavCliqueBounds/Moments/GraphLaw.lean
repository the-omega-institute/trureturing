/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/GraphLaw
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/GraphLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Real.Sqrt, mathlib/module/Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs, mathlib/module/Mathlib.Probability.Independence.InfinitePi, mathlib/module/Mathlib.Probability.Independence.Integration]
   utility: none
   digest: Joint Bernoulli edge law and standardized edge moments. -/

import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.Real.Sqrt

/-! Joint Bernoulli edge law and standardized edge moments. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped unitInterval BigOperators

set_option autoImplicit false

namespace Jadav42427
noncomputable section
open Classical

abbrev Edge (V : Type*) := (Sym2.diagSetᶜ : Set (Sym2 V))
abbrev graphLaw (V : Type*) (p : I) := SimpleGraph.binomialRandom V p

def present {V : Type*} (e : Sym2 V) (G : SimpleGraph V) : Prop := e ∈ G.edgeSet

theorem present_measurable {V : Type*} (e : Sym2 V) :
    Measurable (present e) := by
  exact (measurable_pi_apply e).comp
    (measurable_set_iff.mp SimpleGraph.measurable_edgeSet |> measurable_pi_iff.mpr)

theorem present_joint_law {V : Type*} [Countable V] (p : I) :
    (graphLaw V p).map (fun G e ↦ present e G) =
      infinitePi (fun e : Sym2 V ↦ Ber(¬e.IsDiag, False, p)) := by
  unfold graphLaw
  rw [SimpleGraph.binomialRandom_eq_map, Measure.map_map
    (measurable_pi_iff.mpr present_measurable) SimpleGraph.measurable_fromEdgeSet]
  calc
    _ = (setBernoulli (Sym2.diagSetᶜ : Set (Sym2 V)) p).map (fun s e ↦ e ∈ s) := by
      apply Measure.map_congr
      filter_upwards [setBernoulli_ae_subset (u := (Sym2.diagSetᶜ : Set (Sym2 V))) (p := p)]
        with s hs
      funext e
      change (e ∈ (SimpleGraph.fromEdgeSet s).edgeSet) = (e ∈ s)
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, hs h⟩⟩
    _ = _ := by
      rw [setBernoulli_eq_map, Measure.map_map (by fun_prop) (by fun_prop)]
      exact Measure.map_id

theorem present_law_all {V : Type*} [Countable V] (p : I) (e : Sym2 V) :
    (graphLaw V p).map (present e) = Ber(¬e.IsDiag, False, p) := by
  rw [← infinitePi_map_eval (fun f : Sym2 V ↦ Ber(¬f.IsDiag, False, p)) e,
    ← present_joint_law, Measure.map_map
    (measurable_pi_apply e) (measurable_pi_iff.mpr present_measurable)]
  rfl

theorem present_indep {V : Type*} [Countable V] (p : I) :
    iIndepFun (fun e : Edge V ↦ present e.val) (graphLaw V p) := by
  have h : iIndepFun (fun e : Sym2 V ↦ present e) (graphLaw V p) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map present_measurable, present_joint_law]
    simp_rw [present_law_all]
  exact h.precomp (g := (Subtype.val : Edge V → Sym2 V)) Subtype.val_injective

def sigma (p : I) : ℝ := Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))

def standard (p : I) (b : Prop) : ℝ := ((if b then 1 else 0) - (p : ℝ)) / sigma p

def edgeVar {V : Type*} (p : I) (e : Edge V) (G : SimpleGraph V) : ℝ :=
  standard p (present e.val G)

theorem standard_measurable (p : I) : Measurable (standard p) := by
  exact Measurable.of_discrete

theorem edgeVar_measurable {V : Type*} (p : I) (e : Edge V) :
    Measurable (edgeVar p e) :=
  (standard_measurable p).comp (present_measurable e.val)

theorem edgeVar_indep {V : Type*} [Countable V] (p : I) :
    iIndepFun (edgeVar (V := V) p) (graphLaw V p) :=
  (present_indep p).comp (fun _ ↦ standard p) (fun _ ↦ standard_measurable p)

def bernMoment (p : I) (a : ℕ) : ℝ :=
  (p : ℝ) * (standard p True)^a + (1 - (p : ℝ)) * (standard p False)^a

theorem integral_edgeVar_pow {V : Type*} [Countable V] (p : I) (e : Edge V) (a : ℕ) :
    (∫ G, (edgeVar p e G)^a ∂graphLaw V p) = bernMoment p a := by
  change (∫ G, (fun b ↦ (standard p b)^a) (present e.val G) ∂graphLaw V p) = _
  rw [← integral_map (present_measurable e.val).aemeasurable
    ((Measurable.of_discrete : Measurable (fun b ↦ (standard p b)^a)).aestronglyMeasurable),
    present_law_all]
  have he : (¬ e.val.IsDiag) = True := eq_true e.property
  rw [he, integral_bernoulliMeasure]
  rfl

theorem bernMoment_zero (p : I) : bernMoment p 0 = 1 := by
  simp [bernMoment]

theorem bernMoment_one (p : I) : bernMoment p 1 = 0 := by
  simp [bernMoment, standard]
  ring

theorem bernMoment_two (p : I) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    bernMoment p 2 = 1 := by
  have h : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp (sub_pos.mpr hp')
  have hs : sigma p ^ 2 = (p : ℝ) * (1 - (p : ℝ)) := Real.sq_sqrt h.le
  simp only [bernMoment, standard, ite_true, ite_false, div_pow]
  rw [hs]
  field_simp
  ring

theorem prod_edgeVar_pow {V : Type*} [Fintype V] [DecidableEq V] (p : I) (a : Edge V → ℕ) :
    (∫ G, ∏ e, (edgeVar p e G)^(a e) ∂graphLaw V p) = ∏ e, bernMoment p (a e) := by
  rw [iIndepFun.integral_fun_prod_comp (f := fun e (x : ℝ) ↦ x ^ a e)
    (edgeVar_indep (V := V) p)
    (fun e ↦ (edgeVar_measurable p e).aemeasurable)
    (fun e ↦ (measurable_id.pow_const (a e)).aestronglyMeasurable)]
  simp_rw [integral_edgeVar_pow]

end
end Jadav42427
