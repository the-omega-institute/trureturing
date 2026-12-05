/- GID: D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/CleanHandshake/CubicAsymptotic
   mirror-E: none(waiver:no-independent-evidence-module)
   anchors: [mathlib/module/Mathlib.Topology.Order.LiminfLimsup]
   utility: none
   digest: The normalized cubic glove maximum converges to one half given approximate internal bisections. -/

import D5.S3.Combinatorics.CleanHandshake.Complete
import D5.S3.Combinatorics.CleanHandshake.CubicRepair
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The cubic glove maximum and its limit along admissible orders. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.CleanHandshake.CubicAsymptotic

open Filter SimpleGraph
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

private theorem edge_has_endpoints {V : Type} {G : SimpleGraph V} (e : G.edgeSet) :
    ∃ p : V × V, e.val = s(p.1, p.2) := by
  obtain ⟨p, hp⟩ := Sym2.mk_surjective e.val
  exact ⟨p, hp.symm⟩

/-- A fresh physical glove per edge gives a clean schedule on every finite graph. -/
theorem exists_clean_cost_le_edges {V : Type} (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ k ∈ gloveCosts G, k ≤ Fintype.card G.edgeSet := by
  classical
  let m := Fintype.card G.edgeSet
  let order := (Fintype.equivFin G.edgeSet).symm
  let ends (i : Fin m) := (edge_has_endpoints (order i)).choose
  let S : Schedule G (Fin m) :=
    { move := fun i => .one (ends i).1 (ends i).2 (i, false)
      covers := by
        intro e
        have he (i : Fin m) :
            (Move.one (ends i).1 (ends i).2 (i, false)).edge = (order i).val :=
          (edge_has_endpoints (order i)).choose_spec.symm
        refine ⟨order.symm e, ?_, ?_⟩
        · exact (he _).trans (congrArg Subtype.val (order.apply_symm_apply e))
        · intro i hi
          change (Move.one (ends i).1 (ends i).2 (i, false)).edge = e.val at hi
          rw [he] at hi
          exact order.injective (by simpa using (Subtype.ext hi : order i = e)) }
  let labels (t : Fin (m + 1)) (a : Side (Fin m)) : Set V :=
    if a.1.val < t.val then
      if a.2 = false then {(ends a.1).1} else {(ends a.1).2}
    else ∅
  have T : S.CleanTrace := by
    refine ⟨labels, ?_, ?_, ?_⟩
    · funext a
      simp [labels]
    · intro i
      change (Move.one _ _ (i, false)).Transition (labels i.castSucc) (labels i.succ)
      refine ⟨?_, ?_, ?_⟩
      · simp [labels]
      · simp [labels, flip]
      · intro a ha hb
        rcases a with ⟨j, b⟩
        have hji : j.val ≠ i.val := by
          intro h
          have : j = i := Fin.ext h
          subst j
          cases b
          · exact ha rfl
          · exact hb rfl
        have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
        simp [labels, hlt]
    · intro i a v hv
      change (a = (i, false) ∧ v = (ends i).1) ∨
        (a = flip (i, false) ∧ v = (ends i).2) at hv
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [labels, flip]
  exact ⟨S.cost, ⟨Fin m, S, ⟨T⟩, rfl⟩,
    (Finset.card_le_univ S.used).trans_eq (Fintype.card_fin m)⟩

theorem gloveNumber_isLeast {V : Type} (G : SimpleGraph V) [Fintype G.edgeSet] :
    IsLeast (gloveCosts G) (gloveNumber G) := by
  obtain ⟨k, hk, _⟩ := exists_clean_cost_le_edges G
  exact ⟨Nat.sInf_mem ⟨k, hk⟩, fun _ h => Nat.sInf_le h⟩

/-- Each vertex of positive degree occupies a distinct side among the used gloves. -/
theorem twice_gloveNumber_ge_card {V : Type} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hG : ∀ v, ¬ G.IsIsolated v) :
    Fintype.card V ≤ 2 * gloveNumber G := by
  classical
  obtain ⟨A, S, ⟨T⟩, hk⟩ := (gloveNumber_isLeast G).1
  have touched (v : V) : ∃ s i, (S.move i).touches s v := by
    obtain ⟨e, he, hv⟩ := not_isIsolated_iff_exists_edgeSet_mem.mp (hG v)
    obtain ⟨i, hi, _⟩ := S.covers ⟨e, he⟩
    change (S.move i).edge = e at hi
    rw [← hi] at hv
    cases hm : S.move i with
    | one x y a =>
      rw [hm, Move.edge, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact ⟨a, i, by rw [hm]; exact Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨flip a, i, by rw [hm]; exact Or.inr ⟨rfl, rfl⟩⟩
    | two x y a b h =>
      rw [hm, Move.edge, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact ⟨a, i, by rw [hm]; exact Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨b, i, by rw [hm]; exact Or.inr ⟨rfl, rfl⟩⟩
  choose side time ht using touched
  let f (v : V) : S.used × Bool :=
    (⟨(side v).1, (S.mem_used_iff _).2 ⟨time v, side v, v, rfl, ht v⟩⟩, (side v).2)
  have hf : Function.Injective f := by
    intro v w he
    have hs : side v = side w := congrArg (fun a : S.used × Bool => (a.1.val, a.2)) he
    exact T.touch_unique (ht v) (hs.symm ▸ ht w)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, ← Schedule.cost, hk, Nat.mul_comm] at hc
  exact hc

/-- All valid positive orders of simple cubic graphs. -/
def admissibleOrders : Set ℕ := {n | 4 ≤ n ∧ Even n}

theorem admissible_iff_cubic {n : ℕ} (hn : 0 < n) :
    n ∈ admissibleOrders ↔ ∃ G : SimpleGraph (Fin n), G.IsRegularOfDegree 3 := by
  constructor
  · rintro ⟨hfour, hEven⟩
    obtain ⟨j, hj⟩ := hEven
    by_cases hn4 : n = 4
    · rw [hn4]
      refine ⟨⊤, ?_⟩
      intro v
      calc
        _ = (completeGraph (Fin 4)).degree v :=
          congrArg (fun f => @SimpleGraph.degree (Fin 4) ⊤ v f) (Subsingleton.elim _ _)
        _ = 3 := by simp
    · have hj3 : 3 ≤ j := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj3
      let H := (cycleGraph (k + 3)).boxProd (⊤ : SimpleGraph (Fin 2))
      have hcard : Fintype.card (Fin (k + 3) × Fin 2) = n := by
        simp only [Fintype.card_prod, Fintype.card_fin]
        omega
      let f : (Fin (k + 3) × Fin 2) ≃ Fin n := Fintype.equivFinOfCardEq hcard
      refine ⟨H.map f, ?_⟩
      intro v
      obtain ⟨w, rfl⟩ := f.surjective v
      erw [degree_map_apply H f.toEmbedding]
      rw [show H.degree w = (cycleGraph (k + 3)).degree w.1 +
        (⊤ : SimpleGraph (Fin 2)).degree w.2 from degree_boxProd w]
      simp [cycleGraph_degree_three_le]
  · rintro ⟨G, hG⟩
    refine ⟨?_, ?_⟩
    · have hdeg := G.degree_lt_card_verts (⟨0, hn⟩ : Fin n)
      rw [hG.degree_eq, Fintype.card_fin] at hdeg
      omega
    · have hsum := G.sum_degrees_eq_twice_card_edges
      simp [hG.degree_eq] at hsum
      exact ⟨n / 2, by omega⟩

/-- Values attained by the original glove number on actual cubic graphs of order n. -/
def cubicGloveValues (n : ℕ) : Set ℕ :=
  {k | ∃ G : SimpleGraph (Fin n), G.IsRegularOfDegree 3 ∧ gloveNumber G = k}

noncomputable def cubicGloveMax (n : ℕ) : ℕ := sSup (cubicGloveValues n)

private theorem cubicGloveValues_bddAbove (n : ℕ) : BddAbove (cubicGloveValues n) := by
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro k ⟨G, _, rfl⟩
  obtain ⟨cost, hcost, hedge⟩ := exists_clean_cost_le_edges G
  exact ((gloveNumber_isLeast G).2 hcost).trans
    (hedge.trans (Fintype.card_subtype_le _))

/-- On every admissible order, the maximum exists and is attained by a cubic graph. -/
theorem cubicGloveMax_isGreatest {n : ℕ} (hn : n ∈ admissibleOrders) :
    IsGreatest (cubicGloveValues n) (cubicGloveMax n) := by
  have hn' : 0 < n := by have := hn.1; omega
  obtain ⟨G, hG⟩ := (admissible_iff_cubic hn').mp hn
  have hne : (cubicGloveValues n).Nonempty := ⟨gloveNumber G, G, hG, rfl⟩
  exact ⟨Nat.sSup_mem hne (cubicGloveValues_bddAbove n),
    fun _ hk => le_csSup (cubicGloveValues_bddAbove n) hk⟩

/-- Every cubic graph of order four is complete, so the order-four maximum is three. -/
theorem cubicGloveMax_four : cubicGloveMax 4 = 3 := by
  have hn : 4 ∈ admissibleOrders := ⟨le_rfl, ⟨2, rfl⟩⟩
  obtain ⟨G, hG, hmax⟩ := (cubicGloveMax_isGreatest hn).1
  have htop : G = ⊤ := by
    apply top_unique
    intro v w hvw
    have hv : G.IsUniversal v := (G.degree_eq_card_sub_one v).mp (by simp [hG.degree_eq])
    exact hv ((SimpleGraph.top_adj v w).mp hvw)
  subst G
  have hcomplete : gloveNumber (⊤ : SimpleGraph (Fin 4)) = 3 :=
    (gloveNumber_isLeast (⊤ : SimpleGraph (Fin 4))).unique (complete_glove_number 4 (by omega))
  apply hmax.symm.trans
  trans gloveNumber (⊤ : SimpleGraph (Fin 4))
  · exact congrArg (fun f => @gloveNumber (Fin 4) ⊤ f) (Subsingleton.elim _ _)
  · exact hcomplete

noncomputable def normalizedCubicGloveMax (n : ℕ) : ℝ := (cubicGloveMax n : ℝ) / n

/-- The universal lower bound for the original extremal quantity. -/
theorem half_le_normalizedCubicGloveMax {n : ℕ} (hn : n ∈ admissibleOrders) :
    1 / 2 ≤ normalizedCubicGloveMax n := by
  obtain ⟨G, hG, hmax⟩ := (cubicGloveMax_isGreatest hn).1
  have hcard := twice_gloveNumber_ge_card G (fun v h =>
    (by simpa [hG.degree_eq v] using (G.degree_eq_zero v).mpr h : False))
  rw [Fintype.card_fin, hmax] at hcard
  have hcard' : (n : ℝ) ≤ 2 * (cubicGloveMax n : ℝ) := by exact_mod_cast hcard
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := hn.1; omega)
  exact (le_div_iff₀ hn').2 (by linarith)

section Bisection

variable {V : Type} [Fintype V]

noncomputable def crossingNeighbors (G : SimpleGraph V) (side : V → Bool) (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun w => side v ≠ side w)

noncomputable def badVertices (G : SimpleGraph V) (side : V → Bool) : Finset V :=
  Finset.univ.filter (fun v => 1 < (crossingNeighbors G side v).card)

noncomputable def crossingEdges (G : SimpleGraph V) (side : V → Bool) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ x y, e = s(x, y) ∧ side x ≠ side y)

noncomputable def omittedCrossingEdges (G : SimpleGraph V) (side : V → Bool)
    (M : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical
  exact crossingEdges G side \ M

def IsMatching (M : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ v : V, v ∈ e → v ∈ f → e = f

def IsBisection (side : V → Bool) : Prop :=
  (Finset.univ.filter (fun v => side v = false)).card =
    (Finset.univ.filter (fun v => side v = true)).card

/-- For a cubic vertex, the internal majority test is equivalent to having at most
one crossing neighbor. The doubled inequality expresses “at least half”. -/
theorem internal_iff_crossing_le_one (G : SimpleGraph V) (hG : G.IsRegularOfDegree 3)
    (side : V → Bool) (v : V) :
    G.degree v ≤ 2 * ((G.neighborFinset v).filter (fun w => side v = side w)).card ↔
      (crossingNeighbors G side v).card ≤ 1 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := G.neighborFinset v) (fun w => side v = side w)
  rw [card_neighborFinset_eq_degree, hG.degree_eq] at h
  have hcross : (crossingNeighbors G side v).card =
      ((G.neighborFinset v).filter (fun w => ¬ side v = side w)).card :=
    congrArg Finset.card (Finset.ext (by intro w; simp [crossingNeighbors]))
  rw [hG.degree_eq, hcross]
  omega

private theorem crossing_edge_from (G : SimpleGraph V) (side : V → Bool)
    {e : Sym2 V} (he : e ∈ crossingEdges G side) {v : V} (hv : v ∈ e) :
    ∃ w ∈ crossingNeighbors G side v, e = s(v, w) := by
  obtain ⟨hG, x, y, rfl, hxy⟩ := Finset.mem_filter.mp he
  have hadj := G.mem_edgeSet.mp (mem_edgeFinset.mp hG)
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hxy⟩, rfl⟩
  · exact ⟨x, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hxy.symm⟩,
      Sym2.eq_swap⟩

/-- Removing crossing edges incident to exceptional vertices leaves a matching.
Each exceptional cubic vertex accounts for at most three removed edges. -/
theorem crossing_matching_repair_count (G : SimpleGraph V) (hG : G.IsRegularOfDegree 3)
    (side : V → Bool) :
    ∃ M ⊆ crossingEdges G side, IsMatching M ∧
      (omittedCrossingEdges G side M).card ≤ 3 * (badVertices G side).card := by
  classical
  let B := badVertices G side
  let removed := B.biUnion (fun v => G.incidenceFinset v)
  let C := crossingEdges G side
  let M := C \ removed
  refine ⟨M, Finset.sdiff_subset, ?_, ?_⟩
  · intro e he f hf v hve hvf
    obtain ⟨heC, heR⟩ := Finset.mem_sdiff.mp he
    have hvB : v ∉ B := by
      intro hvB
      apply heR
      refine Finset.mem_biUnion.mpr ⟨v, hvB, ?_⟩
      exact mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp (Finset.mem_filter.mp heC).1, hve⟩
    have hv : (crossingNeighbors G side v).card ≤ 1 := by
      simpa [B, badVertices] using hvB
    obtain ⟨w, hw, rfl⟩ := crossing_edge_from G side heC hve
    obtain ⟨z, hz, rfl⟩ := crossing_edge_from G side (Finset.mem_sdiff.mp hf).1 hvf
    rw [Finset.card_le_one] at hv
    rw [hv w hw z hz]
  · change (C \ M).card ≤ 3 * B.card
    have hsub : C \ M ⊆ removed := by
      intro e he
      by_contra heR
      exact (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp he).1, heR⟩)
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    simp [card_incidenceFinset_eq_degree, hG.degree_eq, Nat.mul_comm]

/-- Apply the clean schedule repair construction to the crossing edges of the Boolean cut. -/
theorem gloveNumber_le_crossing_matching (G : SimpleGraph V) (side : V → Bool)
    (hs : IsBisection side) (M : Finset (Sym2 V))
    (hsub : M ⊆ crossingEdges G side) (hM : IsMatching M) :
    gloveNumber G ≤ Fintype.card V / 2 + (omittedCrossingEdges G side M).card := by
  classical
  let X : Set V := {v | side v = false}
  have hX : X.toFinset = Finset.univ.filter (fun v => side v = false) := by
    ext v
    simp [X]
  have hY : Xᶜ.toFinset = Finset.univ.filter (fun v => side v = true) := by
    ext v
    cases h : side v <;> simp [X, h]
  have balance : Fintype.card X = Fintype.card (↥Xᶜ : Type) := by
    rw [← Set.toFinset_card X, ← Set.toFinset_card Xᶜ, hX, hY]
    exact hs
  have crosses (x y : V) : Crosses X s(x, y) ↔ side x ≠ side y := by
    change (¬ (side x = false ↔ side y = false)) ↔ _
    cases side x <;> cases side y <;> simp
  have mem_cut (e : Sym2 V) : e ∈ crossingEdges G side ↔ e ∈ G.edgeSet ∧ Crosses X e := by
    constructor
    · rintro h
      obtain ⟨he, x, y, rfl, hd⟩ := Finset.mem_filter.mp h
      exact ⟨mem_edgeFinset.mp he, (crosses x y).mpr hd⟩
    · rintro ⟨he, hc⟩
      obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective e
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, x, y, rfl, (crosses x y).mp hc⟩
  let subgraph : G.Subgraph :=
    { verts := {v | ∃ w, s(v, w) ∈ M}
      Adj := fun v w => s(v, w) ∈ M
      adj_sub := fun h => G.mem_edgeSet.mp ((mem_cut _).mp (hsub h)).1
      edge_vert := fun {_ w} h => ⟨w, h⟩
      symm := ⟨fun _ _ h => Sym2.eq_swap ▸ h⟩ }
  have mem_subgraph (e : Sym2 V) : e ∈ subgraph.edgeSet ↔ e ∈ M := by
    induction e using Sym2.inductionOn with
    | hf x y => exact subgraph.mem_edgeSet
  have matching : subgraph.IsMatching := by
    intro v hv
    obtain ⟨w, hw⟩ := hv
    refine ⟨w, hw, ?_⟩
    intro z hz
    have h := hM _ hz _ hw v (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.2
    · exact ((subgraph.adj_sub hw).ne h.1).elim
  have crossing : ∀ e ∈ subgraph.edgeSet, Crosses X e :=
    fun e he => ((mem_cut e).mp (hsub ((mem_subgraph e).mp he))).2
  have same_repair_edges : repairEdges G X subgraph = omittedCrossingEdges G side M := by
    ext e
    simp only [repairEdges, Finset.mem_filter, omittedCrossingEdges, Finset.mem_sdiff,
      mem_edgeFinset, mem_subgraph, mem_cut, and_assoc]
  simpa only [same_repair_edges] using gloveNumber_le_bisection_repair balance subgraph matching crossing

end Bisection

/-- The internal part of Anastos–Cooley–Kang–Kwan, Theorem 1.4, specialized
to degree three and even orders using `internal_iff_crossing_le_one`.
The threshold is uniform over graphs, with no connectedness constraint. -/
def ApproximateInternalBisection : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ N : ℕ,
    ∀ n : ℕ, n ∈ admissibleOrders → N ≤ n →
      ∀ G : SimpleGraph (Fin n), G.IsRegularOfDegree 3 →
        ∃ side : Fin n → Bool, IsBisection side ∧
          ((badVertices G side).card : ℝ) ≤ δ * n

/-- For every positive error one threshold works for every cubic graph,
and for the attained maximum, at every admissible order beyond it. -/
theorem cubicGloveMax_epsilon (hB : ApproximateInternalBisection) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, n ∈ admissibleOrders → N ≤ n →
      (∀ G : SimpleGraph (Fin n), G.IsRegularOfDegree 3 →
        (gloveNumber G : ℝ) / n < 1 / 2 + ε) ∧
      1 / 2 ≤ normalizedCubicGloveMax n ∧ normalizedCubicGloveMax n < 1 / 2 + ε := by
  intro ε hε
  let δ := min (ε / 4) (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ₁ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδε : 3 * δ < ε := by
    have h := min_le_left (ε / 4) (1 / 2 : ℝ)
    change δ ≤ ε / 4 at h
    linarith
  obtain ⟨N, hN⟩ := hB δ hδ hδ₁
  refine ⟨N, ?_⟩
  intro n hn hNn
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := hn.1; omega)
  have hhalf_nat : 2 * (n / 2) = n := by
    obtain ⟨k, hk⟩ := hn.2
    omega
  have hhalf_real : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = n := by exact_mod_cast hhalf_nat
  have hGraph (G : SimpleGraph (Fin n)) (hG : G.IsRegularOfDegree 3) :
      (gloveNumber G : ℝ) / n < 1 / 2 + ε := by
    obtain ⟨side, hs, hb⟩ := hN n hn hNn G hG
    obtain ⟨M, hM, hm, hc⟩ := crossing_matching_repair_count G hG side
    have cost := (gloveNumber_le_crossing_matching G side hs M hM hm).trans
      (Nat.add_le_add_left hc _)
    rw [Fintype.card_fin] at cost
    have costReal : (gloveNumber G : ℝ) ≤
        ((n / 2 : ℕ) : ℝ) + 3 * ((badVertices G side).card : ℝ) := by exact_mod_cast cost
    have hstrict := mul_lt_mul_of_pos_right hδε hn₀
    exact (div_lt_iff₀ hn₀).2 (by linarith)
  refine ⟨hGraph, half_le_normalizedCubicGloveMax hn, ?_⟩
  obtain ⟨G, hG, hk⟩ := (cubicGloveMax_isGreatest hn).1
  simpa only [normalizedCubicGloveMax, hk] using hGraph G hG

/-- Ordinary divergence to infinity restricted to admissible cubic orders. -/
def admissibleAtTop : Filter ℕ := atTop ⊓ 𝓟 admissibleOrders

theorem admissibleAtTop_neBot : NeBot admissibleAtTop := by
  unfold admissibleAtTop
  refine inf_principal_neBot_iff.mpr (fun U hU => ?_)
  obtain ⟨N, hN⟩ := mem_atTop_sets.mp hU
  refine ⟨2 * (N + 2), hN _ (by omega), ?_⟩
  exact ⟨by omega, ⟨N + 2, by omega⟩⟩

theorem normalizedCubicGloveMax_tendsto (hB : ApproximateInternalBisection) :
    Tendsto normalizedCubicGloveMax admissibleAtTop (𝓝 (1 / 2 : ℝ)) := by
  have ha : ∀ᶠ n in admissibleAtTop, n ∈ admissibleOrders :=
    (show admissibleAtTop ≤ 𝓟 admissibleOrders from inf_le_right) (by simp)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha'
    filter_upwards [ha] with n hn using ha'.trans_le (half_le_normalizedCubicGloveMax hn)
  · intro b hb
    obtain ⟨N, hN⟩ := cubicGloveMax_epsilon hB (b - 1 / 2) (sub_pos.mpr hb)
    have hN' : ∀ᶠ n in admissibleAtTop, N ≤ n :=
      (eventually_ge_atTop N).filter_mono (show admissibleAtTop ≤ atTop from inf_le_left)
    filter_upwards [ha, hN'] with n hn hNn
    have h := (hN n hn hNn).2.2
    linarith

theorem normalizedCubicGloveMax_limsup (hB : ApproximateInternalBisection) :
    limsup normalizedCubicGloveMax admissibleAtTop = (1 / 2 : ℝ) := by
  have := admissibleAtTop_neBot
  exact (normalizedCubicGloveMax_tendsto hB).limsup_eq

end D5.S3.Combinatorics.CleanHandshake.CubicAsymptotic
