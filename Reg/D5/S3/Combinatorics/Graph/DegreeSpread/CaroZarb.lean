import D5.S3.Combinatorics.Graph.DegreeSpread.CaroZarb
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.NormNum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.DegreeSpread.CaroZarb

open _root_.CaroZarb
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit Filter
open scoped BigOperators Classical Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private theorem star_isDTree {n : ℕ} (hn : 0 < n) :
    IsDTree (SimpleGraph.starGraph (⟨0, hn⟩ : Fin n)) 1 := by
  let root : Fin n := ⟨0, hn⟩
  let G := SimpleGraph.starGraph root
  have rootRow : backNeighbors G (Equiv.refl _) root = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hlt := (mem_backNeighbors.mp hv).2
    change v.val < 0 at hlt
    omega
  have leafRow {i : Fin n} (hi : i ≠ root) :
      backNeighbors G (Equiv.refl _) i = {root} := by
    have hlt : root < i := Fin.lt_def.mpr (Nat.pos_of_ne_zero (fun h => hi (Fin.ext h)))
    ext v
    simp only [mem_backNeighbors, Equiv.refl_apply, Equiv.refl_symm, Finset.mem_singleton,
      G, SimpleGraph.starGraph_adj, hi, false_or]
    constructor
    · rintro ⟨⟨_, hv⟩, _⟩
      exact hv
    · rintro rfl
      exact ⟨⟨hi, rfl⟩, hlt⟩
  change IsDTree G 1
  refine ⟨hn, Equiv.refl _, ?_, ?_⟩
  · intro i
    by_cases hi : i = root
    · subst i
      rw [rootRow]; rfl
    · have hiPos : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      rw [leafRow hi, Finset.card_singleton, min_eq_left hiPos]
  · intro i hi
    have hne : i ≠ root := by
      rintro rfl
      change 1 ≤ 0 at hi
      omega
    simpa only [leafRow hne, Finset.coe_singleton] using G.isClique_singleton root

private theorem mt_one_attained {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∃ G : SimpleGraph (Fin n), IsDTree G 1 ∧ G.degreeSpread k = MT n 1 k :=
  Nat.sInf_mem (s := {s : ℕ | ∃ G : SimpleGraph (Fin n), IsDTree G 1 ∧ G.degreeSpread k = s})
    ⟨_, SimpleGraph.starGraph (⟨0, hn⟩ : Fin n), star_isDTree hn, rfl⟩

private theorem mt_eq_order_of_degree_bounds {n k a : ℕ} (hn : 0 < n) (ha : a ≤ n)
    (h : ∀ (G : SimpleGraph (Fin n)), IsDTree G 1 → ∀ v,
      a ≤ G.degree v ∧ G.degree v ≤ a + k) : MT n 1 k = n := by
  obtain ⟨G, hG, hspread⟩ := mt_one_attained hn k
  rw [← hspread]
  apply le_antisymm
  · unfold SimpleGraph.degreeSpread
    apply Finset.sup_le
    intro b _
    simpa only [Fintype.card_fin] using (G.degreeWindow k b).card_le_univ
  · have hwindow : G.degreeWindow k a = Finset.univ := by
      ext v
      constructor
      · intro _
        exact Finset.mem_univ v
      · intro _
        change v ∈ Finset.univ.filter (fun w => a ≤ G.degree w ∧ G.degree w ≤ a + k)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, h G hG v⟩
    have hmem : a ∈ Finset.range (Fintype.card (Fin n) + 1) := by
      apply Finset.mem_range.mpr
      simpa only [Fintype.card_fin] using Nat.lt_succ_of_le ha
    have hle : (G.degreeWindow k a).card ≤ G.degreeSpread k :=
      Finset.le_sup (f := fun b => (G.degreeWindow k b).card) hmem
    simpa only [hwindow, Finset.card_univ, Fintype.card_fin] using hle

private theorem mt_eq_order_of_wide_window {n k : ℕ} (hn : 0 < n) (hk : n ≤ k + 1) :
    MT n 1 k = n := by
  apply mt_eq_order_of_degree_bounds (a := 0) hn (Nat.zero_le n)
  intro G _ v
  have hdeg : G.degree v < n := by
    simpa only [Fintype.card_fin] using SimpleGraph.degree_lt_card_verts (G := G) v
  exact ⟨Nat.zero_le _, by omega⟩

private theorem mt_two_width_zero : MT 2 1 0 = 2 := by
  apply mt_eq_order_of_degree_bounds (a := 1) (by decide) (by decide)
  intro G hG v
  obtain ⟨_, _, hOrder, _⟩ := hG
  have hLower := hOrder.degree_ge (by decide) v
  have hUpper : G.degree v < 2 := by
    simpa only [Fintype.card_fin] using SimpleGraph.degree_lt_card_verts (G := G) v
  exact ⟨hLower, by omega⟩

private theorem mt_three_width_zero_le_two : MT 3 1 0 ≤ 2 := by
  obtain ⟨G, hG, hspread⟩ := mt_one_attained (n := 3) (by decide) 0
  have hExcess : (∑ v, (G.degree v - 1)) = 1 := by
    exact hG.isMaximalDegenerate.sum_degree_excess
  have hSome : ∃ v, G.degree v ≠ 1 := by
    by_contra hNone
    have hAll (v : Fin 3) : G.degree v = 1 := by
      by_contra hv
      exact hNone ⟨v, hv⟩
    simp [hAll] at hExcess
  obtain ⟨v, hv⟩ := hSome
  obtain ⟨_, order, hOrder, _⟩ := hG
  let last : Fin 3 := order ⟨2, by decide⟩
  have hLast : G.degree last = 1 := hOrder.degree_last (by decide)
  rw [← hspread]
  unfold SimpleGraph.degreeSpread
  apply Finset.sup_le
  intro a _
  have degree_eq {w : Fin 3} (hw : w ∈ G.degreeWindow 0 a) : G.degree w = a := by
    change w ∈ Finset.univ.filter (fun x => a ≤ G.degree x ∧ G.degree x ≤ a + 0) at hw
    have h := (Finset.mem_filter.mp hw).2
    omega
  have hCard {w : Fin 3} (hw : w ∉ G.degreeWindow 0 a) : (G.degreeWindow 0 a).card ≤ 2 := by
    have h : (G.degreeWindow 0 a).card < 3 := by
      simpa only [Fintype.card_fin] using Finset.card_lt_univ_of_notMem hw
    omega
  by_cases ha : a = 1
  · exact hCard (w := v) (fun hw => hv ((degree_eq hw).trans ha))
  · exact hCard (w := last) (fun hw => ha ((degree_eq hw).symm.trans hLast))

private abbrev Parameters : Type := Σ _d : ℕ, ℕ

namespace FiniteComparison

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℕ) (fun _ => ℕ)

private def arena : Arena where
  signature := signature
  Law R := ∀ {d n : ℕ}, d ≤ n → ∀ k : ℕ,
    R.readout () ⟨d, k⟩ n ≤ MD n d k + (2 * d - 1)

private def actual : Realization signature :=
  realize signature (fun _ p n => MT n p.1 p.2) (fun e => nomatch e)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 2⟩, (2 : ℕ), (3 : ℕ), ?_⟩
  change MT 2 1 2 ≠ MT 3 1 2
  rw [mt_eq_order_of_wide_window (n := 2) (k := 2) (by decide) (by decide),
    mt_eq_order_of_wide_window (n := 3) (k := 2) (by decide) (by decide)]
  decide

private def rejected : Realization signature :=
  realize signature (fun _ p n => MD n p.1 p.2 + (2 * p.1 - 1) + 1)
    (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law (d := 1) (n := 2) (by decide) 2
  change MD 2 1 2 + (2 * 1 - 1) + 1 ≤ MD 2 1 2 + (2 * 1 - 1) at h
  omega

private def family : Registration arena (type_of% (@mt_le_md_add)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mt_le_md_add, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mt_le_md_add) (Realization signature) Unit Unit where
  unitName := `CaroZarb.mt_le_md_add.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => MT n p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.DegreeSpread.CaroZarb
    definition := none
    -- The telescope is d, n, hn, k. Read n directly from MT's first operand.
    coordinates := #[0, 3]
    readouts := #[{
      -- The left operand of the upper bound is MT n d k.
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{name := `autoImplicit, value := .bool false},
    {name := `relaxedAutoImplicit, value := .bool false}]

namespace LowerBound

private def arena : Arena where
  signature := signature
  Law R := ∀ {d n : ℕ}, d ≤ n → ∀ k : ℕ, MD n d k ≤ R.readout () ⟨d, k⟩ n

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℕ)) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hLower := law (d := 1) (n := 2) (by decide) 2
  change MD 2 1 2 ≤ 0 at hLower
  have hUpper : MT 2 1 2 ≤ MD 2 1 2 + 1 :=
    mt_le_md_add (d := 1) (n := 2) (by decide) 2
  rw [mt_eq_order_of_wide_window (n := 2) (k := 2) (by decide) (by decide)] at hUpper
  omega

private def family : Registration arena (type_of% (@md_le_mt)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@md_le_mt, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@md_le_mt) (Realization signature) Unit Unit where
  unitName := `CaroZarb.md_le_mt.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => MT n p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.DegreeSpread.CaroZarb
    definition := none
    -- The telescope is d, n, hn, k. The right operand is MT n d k.
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{name := `autoImplicit, value := .bool false},
    {name := `relaxedAutoImplicit, value := .bool false}]

end LowerBound

end FiniteComparison

namespace NormalizedLimits

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℕ) (fun _ => ℝ)

private def arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (k : ℕ),
    ∃ c : ℝ,
      Tendsto (fun n : ℕ => R.readout () ⟨d, k⟩ n) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => (MD n d k : ℝ) / n) atTop (𝓝 c)

private def actual : Realization signature :=
  realize signature (fun _ p n => (MT n p.1 p.2 : ℝ) / n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ p n => (↑(MT n p.1 p.2 + n) : ℝ) / n) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨c, hMT, hMD⟩ := exists_normalized_limits (d := 1) 0
  obtain ⟨b, hBadMT, hBadMD⟩ := law (d := 1) 0
  change Tendsto (fun n : ℕ => (↑(MT n 1 0 + n) : ℝ) / n) atTop (𝓝 b) at hBadMT
  have shifted : Tendsto (fun n : ℕ => (↑(MT n 1 0 + n) : ℝ) / n) atTop (𝓝 (c + 1)) := by
    refine (hMT.add (tendsto_const_nhds (x := (1 : ℝ)))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change (MT n 1 0 : ℝ) / n + 1 = (↑(MT n 1 0 + n) : ℝ) / n
    rw [Nat.cast_add, add_div, div_self hnReal]
  have hb := tendsto_nhds_unique shifted hBadMT
  have hc := tendsto_nhds_unique hMD hBadMD
  rw [← hc] at hb
  exact (ne_of_gt (lt_add_one c)) hb

private def family : Registration arena (type_of% (@exists_normalized_limits)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_normalized_limits, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨⟨1, 0⟩, (2 : ℕ), (3 : ℕ), ?_⟩
    change (MT 2 1 0 : ℝ) / 2 ≠ (MT 3 1 0 : ℝ) / 3
    have h₃ : (MT 3 1 0 : ℝ) ≤ 2 := by exact_mod_cast mt_three_width_zero_le_two
    rw [mt_two_width_zero]
    have hTwo : (↑(2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    have hThree : (MT 3 1 0 : ℝ) / 3 < 1 := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3), one_mul]
      exact h₃.trans_lt (by norm_num)
    rw [hTwo]
    exact ne_of_gt hThree

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_normalized_limits) (Realization signature) Unit Unit where
  unitName := `CaroZarb.exists_normalized_limits.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => (MT n p.1 p.2 : ℝ) / n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.DegreeSpread.CaroZarb
    definition := none
    -- The first sequence body is under d, k, c, and n.
    coordinates := #[0, 1]
    readouts := #[{
      -- Enter the sequence lambda in the first Tendsto arm.
      path := #["body", "body", "arg", "body", "fn", "arg",
        "fn", "fn", "arg", "body"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{name := `autoImplicit, value := .bool false},
    {name := `relaxedAutoImplicit, value := .bool false}]

end NormalizedLimits

end
end Reg.D5.S3.Combinatorics.Graph.DegreeSpread.CaroZarb
