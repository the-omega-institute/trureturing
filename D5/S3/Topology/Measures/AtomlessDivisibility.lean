/- GID: D5/S3/Topology/Measures/AtomlessDivisibility
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/AtomlessDivisibility
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local atomlessness divides a finite measurable set into any prescribed mass. -/

module

public import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Basic.ENNReal.Inv

/-! # Divisibility of finite atomless measurable sets

Fremlin, Measure Theory, volume 2, 215D proves finite-set divisibility using
the exhaustion principle 215A(c). Here atomlessness is required only on
measurable subsets of the given finite set. Singleton-nullness alone is
not the splitting hypothesis used here.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace D5.S3.Topology.Measures.AtomlessDivisibility

universe u

/-- Every positive measurable subset of the finite carrier contains arbitrarily
small positive measurable pieces. -/
private theorem exists_small_piece {X : Type u} [MeasurableSpace X]
    (μ : Measure X) {s : Set X} (hsfin : μ s < ⊤)
    (hsplit : ∀ u : Set X, MeasurableSet u → u ⊆ s → 0 < μ u →
      ∃ v : Set X, MeasurableSet v ∧ v ⊆ u ∧ 0 < μ v ∧ μ v < μ u)
    {u : Set X} (hu : MeasurableSet u) (hus : u ⊆ s) (hupos : 0 < μ u)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : Set X, MeasurableSet v ∧ v ⊆ u ∧ 0 < μ v ∧ μ v ≤ ε := by
  classical
  let C : Set ℝ≥0∞ := {r | ∃ v : Set X, MeasurableSet v ∧ v ⊆ u ∧ 0 < μ v ∧ μ v = r}
  have hmem : μ u ∈ C := ⟨u, hu, Subset.rfl, hupos, rfl⟩
  have hfin : sInf C ≠ ⊤ := ne_top_of_le_ne_top
    ((measure_mono hus).trans_lt hsfin).ne (sInf_le hmem)
  have hinf : sInf C = 0 := by
    by_contra hn
    obtain ⟨r, hr, hlt⟩ := sInf_lt_iff.mp (ENNReal.lt_add_right hfin hn)
    obtain ⟨v, hv, hvu, hvpos, rfl⟩ := hr
    obtain ⟨w, hw, hwv, hwpos, hwlt⟩ := hsplit v hv (hvu.trans hus) hvpos
    have hwfin : μ w ≠ ⊤ := ((measure_mono (hwv.trans (hvu.trans hus))).trans_lt hsfin).ne
    have hdpos : 0 < μ (v \ w) := by
      rw [measure_sdiff hwv hw.nullMeasurableSet hwfin]
      exact tsub_pos_iff_lt.mpr hwlt
    have hmw : sInf C ≤ μ w := sInf_le ⟨w, hw, hwv.trans hvu, hwpos, rfl⟩
    have hmd : sInf C ≤ μ (v \ w) :=
      sInf_le ⟨v \ w, hv.diff hw, sdiff_subset.trans hvu, hdpos, rfl⟩
    have hadd : μ w + μ (v \ w) = μ v := by
      simpa only [inter_eq_right.mpr hwv] using measure_inter_add_sdiff v hw
    exact (not_lt_of_ge ((add_le_add hmw hmd).trans_eq hadd)) hlt
  obtain ⟨r, hr, hrε⟩ := sInf_lt_iff.mp (hinf ▸ hε)
  obtain ⟨v, hv, hvu, hvpos, rfl⟩ := hr
  exact ⟨v, hv, hvu, hvpos, hrε.le⟩

/-- A finite measurable set whose every positive measurable subset splits has
a measurable subset of each extended nonnegative real mass up to its own. -/
theorem exists_measurable_subset_measure_eq {X : Type u} [MeasurableSpace X]
    (μ : Measure X) {s : Set X} (hs : MeasurableSet s) (hsfin : μ s < ⊤)
    (hsplit : ∀ u : Set X, MeasurableSet u → u ⊆ s → 0 < μ u →
      ∃ v : Set X, MeasurableSet v ∧ v ⊆ u ∧ 0 < μ v ∧ μ v < μ u)
    {a : ℝ≥0∞} (ha : a ≤ μ s) :
    ∃ t : Set X, MeasurableSet t ∧ t ⊆ s ∧ μ t = a := by
  classical
  have hafin : a ≠ ⊤ := (ha.trans_lt hsfin).ne
  let P : Set X → Prop := fun t => MeasurableSet t ∧ t ⊆ s ∧ μ t ≤ a
  let R : Set X → Set ℝ≥0∞ := fun t =>
    {r | ∃ v : Set X, MeasurableSet v ∧ v ⊆ s \ t ∧ μ v ≤ a - μ t ∧ μ v = r}
  let q : Set X → ℝ≥0∞ := fun t => sSup (R t)
  have hqle : ∀ t, q t ≤ a := by
    intro t
    apply sSup_le
    rintro r ⟨v, _, _, hv, rfl⟩
    exact hv.trans tsub_le_self
  have hstep : ∀ t, P t → ∃ t', P t' ∧ t ⊆ t' ∧ μ t + q t / 2 ≤ μ t' := by
    intro t ht
    have hqfin : q t ≠ ⊤ := ne_top_of_le_ne_top hafin (hqle t)
    have hchoose : ∃ v : Set X, MeasurableSet v ∧ v ⊆ s \ t ∧
        μ v ≤ a - μ t ∧ q t / 2 ≤ μ v := by
      by_cases hz : q t = 0
      · exact ⟨∅, MeasurableSet.empty, empty_subset _, by simp, by simp [hz]⟩
      · obtain ⟨r, hr, hlt⟩ := lt_sSup_iff.mp (ENNReal.half_lt_self hz hqfin)
        obtain ⟨v, hv, hvt, hmass, rfl⟩ := hr
        exact ⟨v, hv, hvt, hmass, hlt.le⟩
    obtain ⟨v, hv, hvt, hmass, hhalf⟩ := hchoose
    have hd : Disjoint t v := by
      apply disjoint_left.mpr
      intro x hxt hxv
      exact (hvt hxv).2 hxt
    have hadd := measure_union hd hv (μ := μ)
    refine ⟨t ∪ v, ⟨ht.1.union hv, union_subset ht.2.1 (hvt.trans sdiff_subset), ?_⟩,
      subset_union_left, ?_⟩
    · rw [hadd]
      exact (add_le_add le_rfl hmass).trans (add_tsub_cancel_of_le ht.2.2).le
    · rw [hadd]
      exact add_le_add le_rfl hhalf
  let T : ℕ → {t : Set X // P t} := fun n =>
    Nat.rec ⟨∅, MeasurableSet.empty, empty_subset _, by simp⟩
      (fun _ t => ⟨(hstep t.1 t.2).choose, (hstep t.1 t.2).choose_spec.1⟩) n
  have hTstep : ∀ n, (T n).1 ⊆ (T (n + 1)).1 ∧
      μ (T n).1 + q (T n).1 / 2 ≤ μ (T (n + 1)).1 := by
    intro n
    exact (hstep (T n).1 (T n).2).choose_spec.2
  have hmono : Monotone (fun n => (T n).1) := monotone_nat_of_le_succ fun n => (hTstep n).1
  let t : Set X := ⋃ n, (T n).1
  have htm : MeasurableSet t := MeasurableSet.iUnion fun n => (T n).2.1
  have hts : t ⊆ s := iUnion_subset fun n => (T n).2.2.1
  have hμt : μ t = ⨆ n, μ (T n).1 := hmono.measure_iUnion
  have hta : μ t ≤ a := by
    rw [hμt]
    exact iSup_le fun n => (T n).2.2.2
  refine ⟨t, htm, hts, le_antisymm hta ?_⟩
  by_contra hn
  have hlt : μ t < a := lt_of_not_ge hn
  have htfin : μ t ≠ ⊤ := ne_top_of_le_ne_top hafin hta
  have hdpos : 0 < μ (s \ t) := by
    rw [measure_sdiff hts htm.nullMeasurableSet htfin]
    exact tsub_pos_iff_lt.mpr (hlt.trans_le ha)
  obtain ⟨w, hwm, hwd, hwpos, hwmass⟩ :=
    exists_small_piece μ hsfin hsplit (hs.diff htm) sdiff_subset hdpos
      (tsub_pos_iff_lt.mpr hlt)
  have hwq : ∀ n, μ w ≤ q (T n).1 := by
    intro n
    apply le_sSup
    refine ⟨w, hwm, ?_, ?_, rfl⟩
    · intro x hx
      exact ⟨(hwd hx).1, fun hxn => (hwd hx).2 (mem_iUnion.mpr ⟨n, hxn⟩)⟩
    · exact hwmass.trans (tsub_le_tsub_left (measure_mono (subset_iUnion _ n)) a)
  have hbound : ∀ n, μ (T n).1 + μ w / 2 ≤ μ t := by
    intro n
    have hh : μ w / 2 ≤ q (T n).1 / 2 := by
      exact ENNReal.div_le_div_right (hwq n) 2
    exact (add_le_add le_rfl hh).trans
      ((hTstep n).2.trans (measure_mono (subset_iUnion (fun k => (T k).1) (n + 1))))
  have hcontra : μ t + μ w / 2 ≤ μ t := by
    calc
      μ t + μ w / 2 = ⨆ n, μ (T n).1 + μ w / 2 := by
        rw [← ENNReal.iSup_add, ← hμt]
      _ ≤ μ t := iSup_le hbound
  exact (not_le_of_gt (ENNReal.lt_add_right htfin (ne_of_gt (ENNReal.half_pos hwpos.ne')))) hcontra

#print axioms exists_measurable_subset_measure_eq

end D5.S3.Topology.Measures.AtomlessDivisibility
