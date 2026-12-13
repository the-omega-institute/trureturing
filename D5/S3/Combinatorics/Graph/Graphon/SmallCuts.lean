/- GID: D5/S3/Combinatorics/Graph/Graphon/SmallCuts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Graphon/SmallCuts
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: The tree bound controls small connected sides with a bounded external boundary. -/

import D5.S3.Combinatorics.Graph.Graphon.PairArrivals
import D5.S3.Combinatorics.Graph.CayleyColoring.CayleyCode
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.Exponential

/-! The tree bound controls small connected sides with a bounded external boundary. -/

section

/-! The finite small connected cut estimate at fixed graphon types. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace D5.S3.Combinatorics.Graph.Graphon

variable {V Ω : Type*}

/-- Unordered pair coordinates with both endpoints on the side. -/
def internalPairs (A : Set V) : Set (Sym2 V) :=
  {e | ∀ v ∈ e, v ∈ A}

private def externalPairs (A : Set V) (i : V) : Set (Sym2 V) :=
  {e | ∃ v ∉ A, e = s(i, v)}

/-- A connected induced side with at most `r` external neighbors. -/
def smallCutEvent (Z : Sym2 V → Ω → Fin 3) (r : ℕ) (A : Set V) : Set Ω :=
  {ω | ((cutGraph Z 1 ω).induce A).Connected ∧ ((cutGraph Z 1 ω).externalNeighborSet A).ncard ≤ r}

/-- Early low degree when only edges leaving the side are counted. -/
def externalLowEvent (Z : Sym2 V → Ω → Fin 3) (r : ℕ) (A : Set V) (i : V) : Set Ω :=
  {ω | ((cutGraph Z 1 ω).neighborSet i \ A).ncard ≤ r}

private def blockEvent (Z : Sym2 V → Ω → Fin 3) (S : Set (Sym2 V))
    (B : Set (S → Fin 3)) : Set Ω :=
  (fun ω (e : S) => Z e ω) ⁻¹' B

private def statusLowOn (r : ℕ) (A : Set V) (i : V) :
    Set (externalPairs A i → Fin 3) :=
  {z | ((cutGraphOn (externalPairs A i) 1 z).neighborSet i).ncard ≤ r}

private theorem externalLowEvent_block (Z : Sym2 V → Ω → Fin 3) (r : ℕ)
    (A : Set V) (i : V) :
    externalLowEvent Z r A i =
      blockEvent Z (externalPairs A i) (statusLowOn r A i) := by
  ext ω
  change _ ↔ ((cutGraphOn (externalPairs A i) 1 (fun e => Z e ω)).neighborSet i).ncard ≤ r
  have h : (cutGraphOn (externalPairs A i) 1 (fun e => Z e ω)).neighborSet i =
      (cutGraph Z 1 ω).neighborSet i \ A := by
    ext v
    simp only [SimpleGraph.mem_neighborSet, Set.mem_sdiff, cutGraphOn,
      SimpleGraph.fromEdgeSet_adj, cutGraph_adj, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨w, hw, he⟩, hz⟩, hne⟩
      rcases Sym2.eq_iff.mp he with h | h
      · exact ⟨⟨hz, hne⟩, h.2 ▸ hw⟩
      · exact (hne h.2.symm).elim
    · rintro ⟨⟨hz, hne⟩, hv⟩
      exact ⟨⟨⟨v, hv, rfl⟩, hz⟩, hne⟩
  rw [h]
  rfl

private theorem externalPairs_disjoint_internal (A : Set V) (i : V) :
    Disjoint (externalPairs A i) (internalPairs A) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨v, hv, rfl⟩ he
  exact hv (he v (Sym2.mem_mk_right _ _))

private theorem externalPairs_pairwise (A : Set V) :
    Pairwise (fun i j : A => Disjoint (externalPairs A i) (externalPairs A j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨v, hv, rfl⟩ ⟨w, _, he⟩
  rcases Sym2.eq_iff.mp he with h | h
  · exact hij (Subtype.ext h.1)
  · exact hv (h.2 ▸ j.property)

private theorem induce_cutGraphOn_internal (Z : Sym2 V → Ω → Fin 3) (A : Set V) (ω : Ω) :
    (cutGraphOn (internalPairs A) 1 (fun e => Z e ω)).induce A =
      (cutGraph Z 1 ω).induce A := by
  ext i j
  have he : s(i.val, j.val) ∈ internalPairs A := by
    intro v hv
    rcases Sym2.mem_iff.mp hv with h | h
    · exact h ▸ i.property
    · exact h ▸ j.property
  simp [cutGraphOn, SimpleGraph.fromEdgeSet_adj, he]

section Probability

variable [MeasurableSpace Ω] [Fintype V] {μ : Measure Ω}
variable {Z : Sym2 V → Ω → Fin 3}

private theorem indep_blockEvents (hZ : ∀ e, Measurable (Z e)) (hInd : iIndepFun Z μ)
    {S T : Set (Sym2 V)} (hd : Disjoint S T) (B : Set (S → Fin 3)) (C : Set (T → Fin 3)) :
    IndepSet (blockEvent Z S B) (blockEvent Z T C) μ := by
  classical
  let : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  exact (indepFun_iff_indepSet_preimage
    (Measurable.of_eval fun e : S => hZ e)
    (Measurable.of_eval fun e : T => hZ e)).mp
      (hInd.indepFun_set S T hd hZ) B C .of_discrete .of_discrete

private theorem measureReal_inter_indep {B C : Set Ω} (h : IndepSet B C μ) :
    μ.real (B ∩ C) = μ.real B * μ.real C := by
  simp only [Measure.real, h.measure_inter_eq_mul, ENNReal.toReal_mul]

omit [Fintype V] in
private theorem measureReal_iInter_status {ι : Type*} [Fintype ι] (hInd : iIndepFun Z μ)
    (e : ι → Sym2 V) (he : Function.Injective e) (B : ι → Set (Fin 3)) :
    μ.real (⋂ i, (Z (e i)) ⁻¹' B i) = ∏ i, μ.real ((Z (e i)) ⁻¹' B i) := by
  classical
  have h := (hInd.precomp he).meas_iInter (s := fun i => (Z (e i)) ⁻¹' B i)
    (fun i => ⟨B i, .of_discrete, rfl⟩)
  simp only [Measure.real, h, ENNReal.toReal_prod]

private theorem measure_biInter_blocks {ι : Type*}
    (hZ : ∀ e, Measurable (Z e)) (hInd : iIndepFun Z μ)
    (S : ι → Set (Sym2 V)) (B : ∀ i, Set (S i → Fin 3))
    (hd : Pairwise (fun i j => Disjoint (S i) (S j))) (t : Finset ι) :
    μ (⋂ i ∈ t, blockEvent Z (S i) (B i)) =
      ∏ i ∈ t, μ (blockEvent Z (S i) (B i)) := by
  classical
  let : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    let T := ⋃ j ∈ t, S j
    let C : Set (T → Fin 3) := {z | ∀ j, ∀ hj : j ∈ t,
      (fun e : S j => z ⟨e, Set.mem_iUnion₂.mpr ⟨j, hj, e.property⟩⟩) ∈ B j}
    have hC : (⋂ j ∈ t, blockEvent Z (S j) (B j)) = blockEvent Z T C := by
      ext ω
      simp only [Set.mem_iInter]
      rfl
    have hST : Disjoint (S i) T := by
      refine Set.disjoint_left.mpr ?_
      intro e hei heT
      obtain ⟨j, hj, hej⟩ := Set.mem_iUnion₂.mp heT
      exact Set.disjoint_left.mp (hd (i := i) (j := j) (fun h => hi (h.symm ▸ hj))) hei hej
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, ← ih, hC,
      (indep_blockEvents hZ hInd hST (B i) C).measure_inter_eq_mul]

theorem externalLowEvent_iIndep (hZ : ∀ e, Measurable (Z e)) (hInd : iIndepFun Z μ)
    (r : ℕ) (A : Set V) : iIndepSet (fun i : A => externalLowEvent Z r A i) μ := by
  classical
  apply (iIndepSet_iff_meas_biInter (fun i : A => ?_)).mpr
  · intro t
    have h := measure_biInter_blocks hZ hInd (fun i : A => externalPairs A i)
      (fun i => statusLowOn r A i) (externalPairs_pairwise A) t
    simpa only [← externalLowEvent_block] using h
  · rw [externalLowEvent_block]
    exact MeasurableSet.of_discrete.preimage (Measurable.of_eval fun e => hZ e)

/-- The joint external degree event is independent of any event on the internal statuses. -/
theorem indep_internalEvent_externalLow (hZ : ∀ e, Measurable (Z e))
    (hInd : iIndepFun Z μ) (r : ℕ) (A : Set V) (B : Set (internalPairs A → Fin 3)) :
    IndepSet ((fun ω (e : internalPairs A) => Z e ω) ⁻¹' B)
      (⋂ i : A, externalLowEvent Z r A i) μ := by
  let T := ⋃ i : A, externalPairs A i
  let C : Set (T → Fin 3) := {z | ∀ i : A,
    (fun e : externalPairs A i => z ⟨e, Set.mem_iUnion.mpr ⟨i, e.property⟩⟩) ∈
      statusLowOn r A i}
  have hC : (⋂ i : A, externalLowEvent Z r A i) = blockEvent Z T C := by
    ext ω
    simp only [Set.mem_iInter, externalLowEvent_block]
    rfl
  have hd : Disjoint (internalPairs A) T := Set.disjoint_left.mpr (by
    intro e he ht
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
    exact Set.disjoint_left.mp (externalPairs_disjoint_internal A i).symm he hi)
  rw [hC]
  exact indep_blockEvents hZ hInd hd B C

/-- The conjunction of external degree bounds is independent of internal connectedness. -/
theorem indep_connected_externalLow (hZ : ∀ e, Measurable (Z e)) (hInd : iIndepFun Z μ)
    (r : ℕ) (A : Set V) :
    IndepSet {ω | ((cutGraph Z 1 ω).induce A).Connected}
      (⋂ i : A, externalLowEvent Z r A i) μ := by
  let B : Set (internalPairs A → Fin 3) := {z | ((cutGraphOn (internalPairs A) 1 z).induce A).Connected}
  have hB : {ω | ((cutGraph Z 1 ω).induce A).Connected} =
      (fun ω (e : internalPairs A) => Z e ω) ⁻¹' B := by
    ext ω
    change _ ↔ ((cutGraphOn (internalPairs A) 1 (fun e => Z e ω)).induce A).Connected
    rw [induce_cutGraphOn_internal]
    rfl
  rw [hB]
  exact indep_internalEvent_externalLow hZ hInd r A B

private def internalAbsent (Z : Sym2 V → Ω → Fin 3) {A : Set V} (i : A) : Set Ω :=
  ⋂ v : {v : A // v ≠ i}, (statusEvent Z i v.val 0)ᶜ

omit [MeasurableSpace Ω] [Fintype V] in
private theorem externalLow_inter_absent_subset (r : ℕ) (A : Set V) (i : A) :
    externalLowEvent Z r A i ∩ internalAbsent Z i ⊆ lowEvent Z r i := by
  rintro ω ⟨he, ha⟩
  change ((cutGraph Z 1 ω).neighborSet i \ A).ncard ≤ r at he
  change ((cutGraph Z 1 ω).neighborSet i).ncard ≤ r
  have h : (cutGraph Z 1 ω).neighborSet i \ A = (cutGraph Z 1 ω).neighborSet i := by
    refine Set.Subset.antisymm Set.sdiff_subset (fun v hv => ⟨hv, fun hvA => ?_⟩)
    have hadj := (cutGraph_adj Z).mp hv
    have hv' : (⟨v, hvA⟩ : A) ≠ i := fun h => hadj.2 (congrArg Subtype.val h).symm
    have hno := Set.mem_iInter.mp ha ⟨⟨v, hvA⟩, hv'⟩
    apply hno
    change Z s(i.val, v) ω = 0
    have := hadj.1
    omega
  rwa [h] at he

private theorem indep_externalLow_internalAbsent (hZ : ∀ e, Measurable (Z e))
    (hInd : iIndepFun Z μ) (r : ℕ) (A : Set V) (i : A) :
    IndepSet (externalLowEvent Z r A i) (internalAbsent Z i) μ := by
  let e (v : {v : A // v ≠ i}) : internalPairs A := ⟨s(i.val, v.val.val), by
    intro w hw
    rcases Sym2.mem_iff.mp hw with h | h
    · exact h ▸ i.property
    · exact h ▸ v.val.property⟩
  let C : Set (internalPairs A → Fin 3) := {z | ∀ v, z (e v) ≠ 0}
  have hC : internalAbsent Z i = blockEvent Z (internalPairs A) C := by
    ext ω
    simp only [internalAbsent, Set.mem_iInter]
    rfl
  rw [externalLowEvent_block, hC]
  exact indep_blockEvents hZ hInd (externalPairs_disjoint_internal A i) _ _

/-- Requiring all the internal incident edges to be absent compares the two degree probabilities. -/
theorem externalLowProb_mul_le (hZ : ∀ e, Measurable (Z e)) (hInd : iIndepFun Z μ)
    (r : ℕ) (A : Set V) [Fintype A] (i : A) {p : ℝ} (hp : p ≤ 1)
    (hEarly : ∀ u v, u ≠ v → μ.real (statusEvent Z u v 0) ≤ p) :
    (1 - p) ^ (Fintype.card A - 1) * μ.real (externalLowEvent Z r A i) ≤
      μ.real (lowEvent Z r i) := by
  classical
  let : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  let e (v : {v : A // v ≠ i}) : Sym2 V := s(i.val, v.val.val)
  have he : Function.Injective e := by
    intro v w h
    rcases Sym2.eq_iff.mp h with h | h
    · exact Subtype.ext (Subtype.ext h.2)
    · exact (w.property (Subtype.ext h.1.symm)).elim
  have hCard : Fintype.card {v : A // v ≠ i} = Fintype.card A - 1 := by
    rw [Fintype.card_subtype_compl (· = i), Fintype.card_subtype_eq]
  have hBefore : (1 - p) ^ (Fintype.card A - 1) ≤ μ.real (internalAbsent Z i) := by
    rw [← hCard, ← Finset.card_univ, ← Finset.prod_const]
    change _ ≤ μ.real (⋂ v, (Z (e v)) ⁻¹' ({0}ᶜ : Set (Fin 3)))
    rw [measureReal_iInter_status hInd e he]
    refine Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hp) (fun v _ => ?_)
    have hm : MeasurableSet (statusEvent Z i v.val 0) :=
      (measurableSet_singleton _).preimage (hZ _)
    change _ ≤ μ.real (statusEvent Z i v.val 0)ᶜ
    rw [measureReal_compl hm, probReal_univ]
    exact sub_le_sub_left (hEarly _ _ (fun h => v.property (Subtype.ext h.symm))) _
  calc
    _ ≤ μ.real (externalLowEvent Z r A i) * μ.real (internalAbsent Z i) := by
      rw [mul_comm ((1 - p) ^ _)]
      exact mul_le_mul_of_nonneg_left hBefore measureReal_nonneg
    _ = μ.real (externalLowEvent Z r A i ∩ internalAbsent Z i) :=
      (measureReal_inter_indep (indep_externalLow_internalAbsent hZ hInd r A i)).symm
    _ ≤ _ := measureReal_mono (externalLow_inter_absent_subset r A i)

end Probability

private theorem card_labelled_trees {U : Type*} [Fintype U] [DecidableEq U]
    (hj : 2 ≤ Fintype.card U) [Fintype (CayleyProbe.Tree U)] :
    Fintype.card (CayleyProbe.Tree U) = (Fintype.card U) ^ (Fintype.card U - 2) := by
  classical
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card U)
  have ha : Nat.card (CayleyColors.Away a) = Fintype.card U - 1 := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card {v : U // v ≠ a} = _
    rw [Fintype.card_subtype_compl (· = a), Fintype.card_subtype_eq]
  have h := Nat.card_congr (CayleyCore.rootedCode a)
  rw [Nat.card_fun, ha, Nat.card_congr (Equiv.sigmaEquivProd U (CayleyProbe.Tree U)),
    Nat.card_prod, Nat.card_eq_fintype_card (α := U),
    Nat.card_eq_fintype_card (α := CayleyProbe.Tree U)] at h
  have hk : Fintype.card U - 1 = (Fintype.card U - 2) + 1 := by omega
  rw [hk, pow_succ'] at h
  exact (Nat.eq_of_mul_eq_mul_left (by omega) h).symm

section Connectivity

variable [MeasurableSpace Ω] [Fintype V] {μ : Measure Ω}
variable {Z : Sym2 V → Ω → Fin 3}

/-- The exact Cayley upper bound for connectivity of the early induced graph. -/
theorem induced_connected_prob_le (hInd : iIndepFun Z μ) (A : Set V) [Fintype A]
    (hj : 2 ≤ Fintype.card A) {p : ℝ}
    (hEarly : ∀ u v, u ≠ v → μ.real (statusEvent Z u v 0) ≤ p) :
    μ.real {ω | ((cutGraph Z 1 ω).induce A).Connected} ≤
      (Fintype.card A : ℝ) ^ (Fintype.card A - 2) * p ^ (Fintype.card A - 1) := by
  classical
  let : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  let : Fintype (CayleyProbe.Tree A) := Fintype.ofFinite _
  let event (T : CayleyProbe.Tree A) : Set Ω := {ω | T.val ≤ (cutGraph Z 1 ω).induce A}
  have hUnion : {ω | ((cutGraph Z 1 ω).induce A).Connected} ⊆ ⋃ T, event T := by
    intro ω hω
    obtain ⟨T, hT, ht⟩ := SimpleGraph.Connected.exists_isTree_le hω
    exact Set.mem_iUnion.mpr ⟨⟨T, ht⟩, hT⟩
  have hTree (T : CayleyProbe.Tree A) : μ.real (event T) ≤ p ^ (Fintype.card A - 1) := by
    let : Fintype T.val.edgeSet := Fintype.ofFinite _
    let e (x : T.val.edgeSet) := Sym2.map (Subtype.val : A → V) x.val
    have he : Function.Injective e := fun _ _ h =>
      Subtype.ext (Sym2.map.injective Subtype.val_injective h)
    have hEvt : event T = ⋂ x, (Z (e x)) ⁻¹' ({0} : Set (Fin 3)) := by
      ext ω
      simp only [Set.mem_iInter]
      change T.val ≤ (cutGraph Z 1 ω).induce A ↔ ∀ x, Z (e x) ω = 0
      constructor
      · intro h
        rintro ⟨⟨u, v⟩, huv⟩
        have hAdj : (cutGraph Z 1 ω).Adj u.val v.val := h ((SimpleGraph.mem_edgeSet _).mp huv)
        have := (cutGraph_adj Z).mp hAdj |>.1
        change Z s(u.val, v.val) ω = 0
        omega
      · intro h u v huv
        have hz := h ⟨s(u, v), (SimpleGraph.mem_edgeSet _).mpr huv⟩
        change Z s(u.val, v.val) ω = 0 at hz
        exact SimpleGraph.induce_adj.mpr ((cutGraph_adj Z).mpr
          ⟨by rw [hz]; decide, fun hEq => huv.ne (Subtype.ext hEq)⟩)
    have hCard : Fintype.card T.val.edgeSet = Fintype.card A - 1 := by
      have h := T.property.card_edgeFinset
      rw [SimpleGraph.edgeFinset, Set.toFinset_card] at h
      omega
    rw [hEvt, measureReal_iInter_status hInd e he, ← hCard, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) (fun x _ => ?_)
    obtain ⟨⟨u, v⟩, huv⟩ := x
    exact hEarly _ _ (fun h => ((SimpleGraph.mem_edgeSet _).mp huv).ne (Subtype.ext h))
  calc
    _ ≤ μ.real (⋃ T, event T) := measureReal_mono hUnion
    _ ≤ ∑ T, μ.real (event T) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : CayleyProbe.Tree A, p ^ (Fintype.card A - 1) :=
      Finset.sum_le_sum (fun T _ => hTree T)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_labelled_trees hj, Nat.cast_pow]

end Connectivity

private theorem inv_absent_pow_le_exp_two {p : ℝ} (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (j : ℕ) (hpj : p * j ≤ 1) : (1 - p)⁻¹ ^ (j - 1) ≤ Real.exp 2 := by
  have hd : 0 < 1 - p := by linarith
  have hBase : (1 - p)⁻¹ ≤ Real.exp (2 * p) := calc
    _ ≤ 1 + 2 * p := by
      rw [inv_eq_one_div, div_le_iff₀ hd]
      nlinarith [mul_nonneg hp (show 0 ≤ 1 - 2 * p by linarith)]
    _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (2 * p)
  calc
    _ ≤ Real.exp (2 * p) ^ (j - 1) := pow_le_pow_left₀ (by positivity) hBase _
    _ = Real.exp ((↑(j - 1) : ℝ) * (2 * p)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hNat : ((j - 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 1
      nlinarith [mul_le_mul_of_nonneg_right hNat hp]

section FixedSide

variable [MeasurableSpace Ω] [Fintype V] {μ : Measure Ω}
variable {Z : Sym2 V → Ω → Fin 3}

/-- The paper's fixed-side estimate, with the individual full low-degree probabilities. -/
theorem smallCutEvent_prob_le (hZ : ∀ e, Measurable (Z e)) (hInd : iIndepFun Z μ)
    (r : ℕ) (A : Set V) [Fintype A] (hj : 2 ≤ Fintype.card A)
    {p : ℝ} (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (hpj : p * Fintype.card A ≤ 1)
    (hEarly : ∀ u v, u ≠ v → μ.real (statusEvent Z u v 0) ≤ p) :
    μ.real (smallCutEvent Z r A) ≤
      (Fintype.card A : ℝ) ^ (Fintype.card A - 2) * p ^ (Fintype.card A - 1) *
        (Real.exp 2 ^ Fintype.card A * ∏ i : A, μ.real (lowEvent Z r i)) := by
  classical
  let : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  have hd : 0 < 1 - p := by linarith
  have hExt (i : A) : μ.real (externalLowEvent Z r A i) ≤
      Real.exp 2 * μ.real (lowEvent Z r i) := calc
    _ ≤ (1 - p)⁻¹ ^ (Fintype.card A - 1) * μ.real (lowEvent Z r i) := by
      rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hd _), mul_comm]
      exact externalLowProb_mul_le hZ hInd r A i (by linarith) hEarly
    _ ≤ _ := mul_le_mul_of_nonneg_right (inv_absent_pow_le_exp_two hp hpHalf _ hpj)
        measureReal_nonneg
  let C : Set Ω := {ω | ((cutGraph Z 1 ω).induce A).Connected}
  let E : Set Ω := ⋂ i : A, externalLowEvent Z r A i
  have hSub : smallCutEvent Z r A ⊆ C ∩ E := by
    rintro ω ⟨hC, hN⟩
    refine ⟨hC, Set.mem_iInter.mpr fun i => ?_⟩
    exact (Set.ncard_le_ncard (s := (cutGraph Z 1 ω).neighborSet i \ A)
      (t := (cutGraph Z 1 ω).externalNeighborSet A)
      (fun v hv => ⟨hv.2, i, i.property, hv.1⟩)).trans hN
  have hProd : μ.real E = ∏ i : A, μ.real (externalLowEvent Z r A i) := by
    have h := (externalLowEvent_iIndep hZ hInd r A).meas_biInter Finset.univ
    simp only [Finset.mem_univ, Set.iInter_true] at h
    simp only [Measure.real, E, h, ENNReal.toReal_prod]
  calc
    _ ≤ μ.real (C ∩ E) := measureReal_mono hSub
    _ = μ.real C * μ.real E := measureReal_inter_indep (indep_connected_externalLow hZ hInd r A)
    _ ≤ _ := by
      apply mul_le_mul (induced_connected_prob_le hInd A hj hEarly) _ measureReal_nonneg
        (by positivity)
      rw [hProd, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) (fun i _ => hExt i)

end FixedSide

section SubsetWeights

variable [Fintype V]

private noncomputable def subsetEnumeration (j : ℕ) :
    (Σ A : ↥((Finset.univ : Finset V).powersetCard j), Fin j ≃ ↥A.val) ↪ (Fin j → V) where
  toFun x i := (x.2 i).val
  inj' := by
    classical
    rintro ⟨A, e⟩ ⟨B, f⟩ hef
    have hA : A = B := by
      apply Subtype.ext
      ext v
      constructor
      · intro hv
        obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
        have h := congrFun hef i
        change (e i).val = (f i).val at h
        have hvf : v = (f i).val := (congrArg Subtype.val hi).symm.trans h
        exact hvf.symm ▸ (f i).property
      · intro hv
        obtain ⟨i, hi⟩ := f.surjective ⟨v, hv⟩
        have h := congrFun hef i
        change (e i).val = (f i).val at h
        have hve : (e i).val = v := h.trans (congrArg Subtype.val hi)
        exact hve ▸ (e i).property
    subst B
    have hEq : e = f := Equiv.ext fun i => Subtype.ext (congrFun hef i)
    subst f
    rfl

/-- Each size-`j` subset contributes `j!` ordered tuples to the power of the total weight. -/
theorem sum_powersetCard_prod_le (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) (j : ℕ) :
    (∑ A ∈ (Finset.univ : Finset V).powersetCard j, ∏ i ∈ A, a i) ≤
      (∑ i, a i) ^ j / (j.factorial : ℝ) := by
  classical
  let S := (Finset.univ : Finset V).powersetCard j
  let : ∀ A : S, Fintype (Fin j ≃ ↥A.val) := fun _ => Fintype.ofFinite _
  let f (g : Fin j → V) := ∏ i, a (g i)
  let e := subsetEnumeration (V := V) j
  have hCount (A : S) : Fintype.card (Fin j ≃ ↥A.val) = j.factorial := by
    have hc : Fintype.card (↥A.val) = j := by
      rw [Fintype.card_coe]
      exact (Finset.mem_powersetCard.mp A.property).2
    let d : Fin j ≃ ↥A.val := Fintype.equivOfCardEq (by simp [hc])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin j)) d.symm), Fintype.card_perm,
      Fintype.card_fin]
  have hWeight (A : S) (g : Fin j ≃ ↥A.val) :
      f (e ⟨A, g⟩) = ∏ i ∈ A.val, a i := by
    rw [← Finset.prod_coe_sort]
    exact Fintype.prod_equiv g _ _ (fun _ => rfl)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = ∑ A : S, ∑ g : Fin j ≃ ↥A.val, f (e ⟨A, g⟩) := by
      simp only [hWeight, Finset.sum_const, Finset.card_univ, hCount, nsmul_eq_mul,
        ← Finset.mul_sum]
      change (∑ A ∈ S, ∏ i ∈ A, a i) * _ = _ * (∑ A : S, (fun A : Finset V => ∏ i ∈ A, a i) A.val)
      rw [Finset.sum_coe_sort S (fun A => ∏ i ∈ A, a i)]
      exact mul_comm _ _
    _ = ∑ x, f (e x) := (Fintype.sum_sigma (fun x => f (e x))).symm
    _ = ∑ g ∈ Finset.univ.map e, f g := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ g, f g :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun g _ _ =>
        Finset.prod_nonneg fun i _ => ha (g i))
    _ = _ := by
      rw [← Fintype.prod_sum]
      simp

end SubsetWeights

section AllSides

variable [MeasurableSpace Ω] [Fintype V] {μ : Measure Ω}
variable {Z : Sym2 V → Ω → Fin 3}

/-- The exact sum over all sides of one size, with `h` the sum of the low-degree probabilities. -/
theorem sum_smallCutEvent_prob_le (hZ : ∀ e, Measurable (Z e))
    (hInd : iIndepFun Z μ) (r j : ℕ) (hj : 2 ≤ j)
    {p : ℝ} (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (hpj : p * j ≤ 1)
    (hEarly : ∀ u v, u ≠ v → μ.real (statusEvent Z u v 0) ≤ p) :
    (∑ A ∈ (Finset.univ : Finset V).powersetCard j, μ.real (smallCutEvent Z r A)) ≤
      (j : ℝ) ^ (j - 2) * p ^ (j - 1) * Real.exp 2 ^ j *
        ((lowMean Z μ r) ^ j / (j.factorial : ℝ)) := by
  let c := (j : ℝ) ^ (j - 2) * p ^ (j - 1) * Real.exp 2 ^ j
  calc
    _ ≤ ∑ A ∈ (Finset.univ : Finset V).powersetCard j,
        c * (∏ i ∈ A, μ.real (lowEvent Z r i)) := by
      refine Finset.sum_le_sum fun A hA => ?_
      have hCard : Fintype.card (↥(A : Set V)) = j :=
        (Fintype.card_coe A).trans (Finset.mem_powersetCard.mp hA).2
      have h := smallCutEvent_prob_le hZ hInd r (A : Set V) (hCard ▸ hj) hp hpHalf
        (by simpa only [hCard] using hpj) hEarly
      rw [hCard, Finset.prod_finset_coe (fun i => μ.real (lowEvent Z r i)) A] at h
      simpa only [c, mul_assoc] using h
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_powersetCard_prod_le _ (fun _ => measureReal_nonneg) j) (by dsimp [c]; positivity)

/-- Existence of a connected side in the small-size range used by the deletion bridge. -/
def smallCutFailure (Z : Sym2 V → Ω → Fin 3) (r : ℕ) (p : ℝ) : Set Ω :=
  {ω | ∃ A : Set V, 2 ≤ A.ncard ∧ A.ncard ≤ Fintype.card V / 2 ∧
    p * A.ncard ≤ 1 ∧ ω ∈ smallCutEvent Z r A}

private theorem smallCutCoefficient_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h)
    {j : ℕ} (hj : 2 ≤ j) :
    (j : ℝ) ^ (j - 2) * p ^ (j - 1) * Real.exp 2 ^ j * (h ^ j / j.factorial) ≤
      Real.exp 6 * p * h ^ 2 * (Real.exp 3 * p * h) ^ (j - 2) := by
  have hFac : (0 : ℝ) < j.factorial := by positivity
  have hCount : (j : ℝ) ^ (j - 2) / j.factorial ≤ Real.exp j := calc
    _ ≤ (j : ℝ) ^ j / j.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ j by omega))
        (Nat.sub_le _ _)) hFac.le
    _ ≤ _ := Real.pow_div_factorial_le_exp (j : ℝ) (by positivity) j
  have hOne : j - 1 = (j - 2) + 1 := by omega
  have hTwo : j = (j - 2) + 2 := by omega
  calc
    _ = ((j : ℝ) ^ (j - 2) / j.factorial) *
        (p ^ (j - 1) * Real.exp 2 ^ j * h ^ j) := by ring
    _ ≤ Real.exp j * (p ^ (j - 1) * Real.exp 2 ^ j * h ^ j) :=
      mul_le_mul_of_nonneg_right hCount (by positivity)
    _ = Real.exp 3 ^ j * p ^ (j - 1) * h ^ j := by
      have hExp : Real.exp (j : ℝ) * Real.exp 2 ^ j = Real.exp 3 ^ j := by
        have hExpOne : Real.exp (j : ℝ) = Real.exp 1 ^ j := by
          simpa only [mul_one] using Real.exp_nat_mul 1 j
        rw [hExpOne, ← mul_pow, ← Real.exp_add]
        norm_num
      rw [← hExp]
      ring
    _ = _ := by
      have hPow (b : ℝ) : b ^ j = b ^ (j - 2) * b ^ 2 :=
        (congrArg (b ^ ·) hTwo).trans (pow_add _ _ _)
      have hExp : Real.exp 3 ^ 2 = Real.exp 6 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hPow (Real.exp 3), hPow h, hOne, pow_succ p (j - 2), hExp, mul_pow, mul_pow]
      ring

/-- Uniform finite bound for all small connected cuts, with no limiting probability assumptions. -/
theorem smallCutFailure_prob_le (hZ : ∀ e, Measurable (Z e)) (hInd : iIndepFun Z μ)
    (r : ℕ) {p : ℝ} (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (hEarly : ∀ u v, u ≠ v → μ.real (statusEvent Z u v 0) ≤ p)
    (hRatio : Real.exp 3 * p * lowMean Z μ r < 1) :
    μ.real (smallCutFailure Z r p) ≤
      Real.exp 6 * p * (lowMean Z μ r)^2 / (1 - Real.exp 3 * p * lowMean Z μ r) := by
  classical
  let : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  let h := lowMean Z μ r
  let x := Real.exp 3 * p * h
  let c := Real.exp 6 * p * h ^ 2
  have hh : 0 ≤ h := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let sizes := Finset.Ico 2 (Fintype.card V / 2 + 1)
  let B (j : ℕ) : Set Ω :=
    if p * j ≤ 1 then ⋃ A ∈ (Finset.univ : Finset V).powersetCard j, smallCutEvent Z r A
    else ∅
  have hSub : smallCutFailure Z r p ⊆ ⋃ j ∈ sizes, B j := by
    intro ω hω
    obtain ⟨A, h2, hHalf, hpj, hA⟩ := hω
    have hSize : A.ncard ∈ sizes := Finset.mem_Ico.mpr ⟨h2, by omega⟩
    refine Set.mem_iUnion₂.mpr ⟨A.ncard, hSize, ?_⟩
    simp only [B, ite_eq_left hpj]
    refine Set.mem_iUnion₂.mpr ⟨A.toFinite.toFinset, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (Set.ncard_eq_toFinset_card A A.toFinite).symm⟩
    · simpa only [Set.Finite.coe_toFinset] using hA
  have hSize (j : ℕ) (hj : j ∈ sizes) : μ.real (B j) ≤ c * x ^ (j - 2) := by
    have h2 := (Finset.mem_Ico.mp hj).1
    by_cases hpj : p * j ≤ 1
    · simp only [B, ite_eq_left hpj]
      exact (measureReal_biUnion_finset_le _ _).trans
        ((sum_smallCutEvent_prob_le hZ hInd r j h2 hp hpHalf hpj hEarly).trans
          (smallCutCoefficient_le hp hh h2))
    · simp [B, hpj, mul_nonneg hc (pow_nonneg hx _)]
  calc
    _ ≤ μ.real (⋃ j ∈ sizes, B j) := measureReal_mono hSub (measure_ne_top μ _)
    _ ≤ ∑ j ∈ sizes, μ.real (B j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ sizes, c * x ^ (j - 2) := Finset.sum_le_sum hSize
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      change c * (∑ j ∈ sizes, x ^ (j - 2)) ≤ c / (1 - x)
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ hc
      dsimp [sizes]
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [show ∀ k : ℕ, 2 + k - 2 = k from fun k => by omega]
      simpa only [Nat.Ico_zero_eq_range, pow_zero, inv_eq_one_div] using
        (geom_sum_Ico_le_of_lt_one (m := 0) (n := Fintype.card V / 2 + 1 - 2) hx hRatio)

end AllSides

section FixedTypes

variable [Fintype V]

private theorem fixedTypeLaw_early_prob_le (w : Sym2 V → Set.Icc (0 : ℝ) 1) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (u v : V) :
    (fixedTypeLaw w hp hpq hq).real (statusEvent pairStatus u v 0) ≤ p := by
  rw [fixedTypeLaw_early_prob]
  simpa using mul_le_mul_of_nonneg_left (w s(u, v)).property.2 hp

/-- A finite `O(p h²)` bound at fixed types, with the ratio restricted to at most one half. -/
theorem fixedTypeLaw_smallCutFailure_prob_le
    (w : Sym2 V → Set.Icc (0 : ℝ) 1) {p q : ℝ}
    (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2) (hpq : p ≤ q) (hq : q ≤ 1) (r : ℕ)
    (hRatio : Real.exp 3 * p * lowMean pairStatus (fixedTypeLaw w hp hpq hq) r ≤ 1 / 2) :
    let μ := fixedTypeLaw w hp hpq hq
    μ.real (smallCutFailure pairStatus r p) ≤
      2 * Real.exp 6 * p * (lowMean pairStatus μ r)^2 := by
  let μ := fixedTypeLaw w hp hpq hq
  let h := lowMean pairStatus μ r
  let x := Real.exp 3 * p * h
  have hx : x ≤ 1 / 2 := hRatio
  have hDen : 0 < 1 - x := by linarith
  change μ.real (smallCutFailure pairStatus r p) ≤ 2 * Real.exp 6 * p * h ^ 2
  calc
    _ ≤ Real.exp 6 * p * h ^ 2 / (1 - x) :=
      smallCutFailure_prob_le measurable_pairStatus (iIndepFun_pairStatus w hp hpq hq)
        r hp hpHalf (fun u v _ => fixedTypeLaw_early_prob_le w hp hpq hq u v) (by linarith)
    _ ≤ _ := by
      rw [div_le_iff₀ hDen]
      have hc : 0 ≤ Real.exp 6 * p * h ^ 2 := by positivity
      have hFactor := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - x) by linarith) hc
      calc
        Real.exp 6 * p * h ^ 2 = (Real.exp 6 * p * h ^ 2) * 1 := by ring
        _ ≤ (Real.exp 6 * p * h ^ 2) * (2 * (1 - x)) := hFactor
        _ = _ := by ring

end FixedTypes
end D5.S3.Combinatorics.Graph.Graphon

end
