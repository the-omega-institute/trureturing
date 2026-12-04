/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/ConstructionParameters
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Computes order, cut count and edge count for a concrete pattern graph. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.ConstructionCount
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Finset SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score

section

variable {V : Type*}

theorem card_layer [Fintype V] (n : ℕ) :
    Fintype.card (Layer V n) = Fintype.card V + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Option (Layer V n)) = _
    rw [Fintype.card_option, ih]
    omega

private instance [Nontrivial V] (n : ℕ) : Nontrivial (Layer V n) :=
  (old_injective n).nontrivial

theorem extendPath_connected {G : SimpleGraph V} (h : G.Connected) (r : V) (x : ℕ) :
    (extendPath G r x).Connected := by
  induction x with
  | zero => exact h
  | succ x ih => exact addLeaf_connected _ _ ih

theorem attachLeaves_connected {G : SimpleGraph V} (h : G.Connected) (rs : List V) :
    (attachLeaves G rs).Connected := by
  induction rs with
  | nil => exact h
  | cons r rs ih => exact addLeaf_connected _ _ ih

theorem attachLeaves_isCut_iff [Nontrivial V] {G : SimpleGraph V} (h : G.Connected)
    (rs : List V) (v : Layer V rs.length) :
    IsCut (attachLeaves G rs) v ↔ ∃ i, old rs.length i = v ∧ (IsCut G i ∨ i ∈ rs) := by
  induction rs with
  | nil => simp [attachLeaves, old]
  | cons r rs ih =>
    change Option (Layer V rs.length) at v
    cases v with
    | none =>
      change IsCut (addLeaf (attachLeaves G rs) (old rs.length r)) none ↔ _
      simp [addLeaf_isCut_none _ _ (attachLeaves_connected h rs), old]
    | some v =>
      change IsCut (addLeaf (attachLeaves G rs) (old rs.length r)) (some v) ↔ _
      rw [addLeaf_isCut_some, ih]
      simp only [List.length_cons, old, Option.some.injEq, List.mem_cons]
      constructor
      · rintro (⟨i, hi, hc | hm⟩ | he)
        · exact ⟨i, hi, Or.inl hc⟩
        · exact ⟨i, hi, Or.inr (Or.inr hm)⟩
        · exact ⟨r, he.symm, Or.inr (Or.inl rfl)⟩
      · rintro ⟨i, hi, hc | rfl | hm⟩
        · exact Or.inl ⟨i, hi, Or.inl hc⟩
        · exact Or.inr hi.symm
        · exact Or.inl ⟨i, hi, Or.inr hm⟩

theorem extendPath_cut_or_tip [Nontrivial V]
    (G : SimpleGraph V) (r : V) (x : ℕ) (v : Layer V x) :
    IsCut (extendPath G r x) v ∨ v = tip r x ↔
      (¬ ∃ i, old x i = v) ∨ ∃ i, old x i = v ∧ (IsCut G i ∨ i = r) := by
  induction x with
  | zero => simp [old, extendPath, tip]
  | succ x ih =>
    change Option (Layer V x) at v
    cases v with
    | none => simp [tip, old]
    | some v =>
      change IsCut (addLeaf (extendPath G r x) (tip r x)) (some v) ∨ some v = none ↔ _
      rw [addLeaf_isCut_some]
      simpa only [old, Option.some.injEq, reduceCtorEq, or_false] using ih v

end

theorem cycle_not_cut (m : ℕ) (v : Fin (m + 3)) : ¬ IsCut (cycleGraph (m + 3)) v := by
  apply not_not_intro
  let e : Fin (m + 2) → ({v}ᶜ : Set (Fin (m + 3))) := fun i =>
    ⟨i.succ + v, by simp⟩
  let f : pathGraph (m + 2) →g (cycleGraph (m + 3)).induce ({v}ᶜ : Set _) :=
    ⟨e, by
      intro i j h
      change (cycleGraph (m + 3)).Adj (i.succ + v) (j.succ + v)
      rw [pathGraph_adj] at h
      rw [cycleGraph_adj', add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
      rcases h with h | h
      · right
        rw [Fin.sub_val_of_le (by change i.succ.val ≤ j.succ.val; simp only [Fin.val_succ]; omega)]
        simp
        omega
      · left
        rw [Fin.sub_val_of_le (by change j.succ.val ≤ i.succ.val; simp only [Fin.val_succ]; omega)]
        simp
        omega⟩
  apply (connected_pathGraph_add_one (m + 1)).map f
  rintro ⟨u, hu⟩
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero (x := u - v) (fun he => hu (sub_eq_zero.mp he))
  exact ⟨i, Subtype.ext (by simp [f, e, hi])⟩

private theorem fit_card_order {m c d : ℕ} (p : Pattern m) (h : p.Fits d)
    (hc : p.activeCount ≤ c) :
    Nat.card (p.Vertex c) = d + c := by
  rw [Nat.card_eq_fintype_card, card_layer, card_layer, leafSites_length, Fintype.card_fin,
    Fin.sum_univ_succ]
  simp only [Pattern.atRoot, Fin.cases_zero, Fin.cases_succ]
  have hz := h.2
  unfold Pattern.leafCount at hz
  omega

theorem mem_leafSites {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (x : ℕ) (a : V → ℕ) (q : ℕ) (v : Layer V x) :
    v ∈ leafSites r x a q ↔
      (∃ i, old x i = v ∧ 0 < a i) ∨ (v = tip r x ∧ 0 < q) := by
  classical
  rw [← List.count_pos_iff, leafSites_count]
  by_cases h : ∃ i, old x i = v
  · obtain ⟨i, rfl⟩ := h
    simp only [(old_injective x).eq_iff, sum_ite_eq', mem_univ, ite_true]
    by_cases he : tip r x = old x i
    · simp [he]
    · simp [he, Ne.symm he]
  · have hn (i : V) : old x i ≠ v := fun hi => h ⟨i, hi⟩
    simp only [hn, ite_false, sum_const_zero, zero_add, false_and, exists_false, false_or]
    by_cases he : tip r x = v
    · simp [he]
    · simp [he, Ne.symm he]

theorem cutCount_pathAndLeaves {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : ∀ v, ¬ IsCut G v)
    (r : V) (x : ℕ) (a : V → ℕ) (q : ℕ) (hq : 0 < q) :
    cutCount (pathAndLeaves G r x a q) = x + ((univ : Finset V).filter (fun v => v = r ∨ 0 < a v)).card := by
  classical
  let rs := leafSites r x a q
  let inactive (v : V) : Prop := v ≠ r ∧ a v = 0
  let excluded (w : Layer V x) : Prop := ∃ v, old x v = w ∧ inactive v
  have hc (w : Layer V x) :
      IsCut (extendPath G r x) w ∨ w ∈ rs ↔ ¬ excluded w := by
    dsimp only [rs]
    rw [mem_leafSites]
    simp only [hq, and_true]
    rw [@or_comm (∃ i, old x i = w ∧ 0 < a i) (w = tip r x), ← or_assoc, extendPath_cut_or_tip]
    by_cases he : ∃ v, old x v = w
    · obtain ⟨v, rfl⟩ := he
      by_cases hv : v = r <;> simp [(old_injective x).eq_iff, excluded, inactive, hn, hv, Nat.pos_iff_ne_zero]
    · have he' (v : V) : old x v ≠ w := fun hv => he ⟨v, hv⟩
      simp [he', excluded]
  have hequiv : {v // IsCut (pathAndLeaves G r x a q) v} ≃ {w // ¬ excluded w} := by
    have hw (v : Layer (Layer V x) rs.length) :
        IsCut (pathAndLeaves G r x a q) v ↔ ∃ w, old rs.length w = v ∧ ¬ excluded w := by
      change IsCut (attachLeaves (extendPath G r x) rs) v ↔ _
      rw [attachLeaves_isCut_iff (extendPath_connected hG r x)]
      simp only [hc]
    let mapOld : {w // ¬ excluded w} → {v // IsCut (pathAndLeaves G r x a q) v} :=
      fun w => ⟨old rs.length w.val, (hw _).2 ⟨_, rfl, w.property⟩⟩
    refine (Equiv.ofBijective mapOld ⟨?_, ?_⟩).symm
    · intro v w h
      exact Subtype.ext ((old_injective _).eq_iff.mp (congrArg Subtype.val h))
    · intro v
      obtain ⟨w, he, hp⟩ := (hw _).mp v.property
      exact ⟨⟨w, hp⟩, Subtype.ext he⟩
  have hinactive : Fintype.card {w // excluded w} = Fintype.card {v // inactive v} := by
    let mapOld : {v // inactive v} → {w // excluded w} :=
      fun v => ⟨old x v.val, ⟨_, rfl, v.property⟩⟩
    symm
    apply Fintype.card_congr (Equiv.ofBijective mapOld ⟨?_, ?_⟩)
    · intro v w h
      exact Subtype.ext ((old_injective x).eq_iff.mp (congrArg Subtype.val h))
    · intro v
      obtain ⟨w, he, hp⟩ := v.property
      exact ⟨⟨w, hp⟩, Subtype.ext he⟩
  have hactive :
      (univ.filter (fun v => v = r ∨ 0 < a v)).card =
        Fintype.card V - Fintype.card {v // inactive v} := by
    rw [← Fintype.card_subtype_compl inactive]
    exact (Fintype.card_of_subtype _ (fun v => by
      by_cases hv : v = r <;> simp [inactive, hv, Nat.pos_iff_ne_zero])).symm
  have hle : Fintype.card {v // inactive v} ≤ Fintype.card V := Fintype.card_subtype_le _
  change Nat.card {v // IsCut (pathAndLeaves G r x a q) v} = _
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype_compl excluded,
    hinactive, hactive, card_layer]
  omega

/-- The pattern realizes the intended order and the intended number of cut vertices.
The count remains exact when all cut vertices lie on the cycle. -/
theorem Pattern.graph_order_cutCount {m c d : ℕ} (p : Pattern m) (h : p.Fits d)
    (hc : p.activeCount ≤ c) :
    Nat.card (p.Vertex c) = d + c ∧
      cutCount (p.graph c) = c := by
  constructor
  · exact fit_card_order p h hc
  · unfold Pattern.graph
    rw [cutCount_pathAndLeaves connected_cycleGraph_add_one (cycle_not_cut m) _ _ _ _ h.1]
    have ha : (univ.filter (fun v : Fin (m + 3) => v = 0 ∨ 0 < p.atRoot v)).card =
        p.activeCount := by
      rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_succ]
      simp only [eq_self, true_or, ite_true, Fin.succ_ne_zero, false_or, Pattern.atRoot,
        Fin.cases_succ, Nat.pos_iff_ne_zero, Pattern.activeCount]
      rw [← sum_filter]
      simp
    rw [ha, Nat.sub_add_cancel hc]

open scoped Sym2

private theorem edgeCount_addLeaf {V : Type*} [Finite V] (G : SimpleGraph V) (r : V) :
    Nat.card (addLeaf G r).edgeSet = Nat.card G.edgeSet + 1 := by
  have hset : (addLeaf G r).edgeSet =
      insert s(none, some r) (Sym2.map some '' G.edgeSet) := by
    ext e
    induction e using Sym2.inductionOn with
    | hf u v =>
      cases u <;> cases v <;>
        simp [addLeaf, Set.mem_image, Sym2.exists]
      grind [adj_comm]
  have hnew : s(none, some r) ∉ Sym2.map some '' G.edgeSet := by
    simp [Set.mem_image, Sym2.exists]
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hset, Set.ncard_insert_of_notMem hnew,
    Set.ncard_image_of_injective _ (Sym2.map.injective (Option.some_injective V))]

theorem edgeCount_extendPath {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V)
    (x : ℕ) :
    Nat.card (extendPath G r x).edgeSet = Nat.card G.edgeSet + x := by
  induction x with
  | zero => simp [extendPath]
  | succ x ih =>
    change Nat.card (addLeaf (extendPath G r x) (tip r x)).edgeSet = _
    rw [edgeCount_addLeaf, ih, Nat.add_assoc]

theorem edgeCount_attachLeaves {V : Type*} [Fintype V] (G : SimpleGraph V)
    (rs : List V) :
    Nat.card (attachLeaves G rs).edgeSet = Nat.card G.edgeSet + rs.length := by
  induction rs with
  | nil => simp [attachLeaves]
  | cons r rs ih =>
    change Nat.card (addLeaf (attachLeaves G rs) (old rs.length r)).edgeSet = _
    rw [edgeCount_addLeaf, ih, List.length_cons, Nat.add_assoc]

theorem edgeCount_cycle (m : ℕ) : Nat.card (cycleGraph (m + 3)).edgeSet = m + 3 := by
  rw [Nat.card_eq_fintype_card, card_edgeSet]
  have h := sum_degrees_eq_twice_card_edges (cycleGraph (m + 3))
  simp only [cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

/-- Connectedness and the exact number of edges of the fitting graph.
Together with its order this gives the source's definition of unicyclicity. -/
theorem Pattern.graph_connected_edgeCount {m d c : ℕ} (p : Pattern m) (h : p.Fits d)
    (hc : p.activeCount ≤ c) :
    (p.graph c).Connected ∧ Nat.card (p.graph c).edgeSet = d + c := by
  constructor
  · exact attachLeaves_connected (extendPath_connected connected_cycleGraph_add_one _ _) _
  · unfold Pattern.graph pathAndLeaves
    rw [edgeCount_attachLeaves, edgeCount_extendPath, edgeCount_cycle, leafSites_length,
      Fin.sum_univ_succ]
    simp only [Pattern.atRoot, Fin.cases_zero, Fin.cases_succ]
    have hh := h.2
    unfold Pattern.leafCount at hh
    omega

/-- The square construction attains the bound with the prescribed deficit and cut count. -/
theorem square_attains {c : ℕ} (hc : 5 ≤ c) :
    (squarePattern.graph c).Connected ∧ Nat.card (squarePattern.graph c).edgeSet = 5 + c ∧
      Nat.card (squarePattern.Vertex c) = 5 + c ∧
      cutCount (squarePattern.graph c) = c ∧
      connectedSetCount (squarePattern.graph c) = c.choose 2 + 10 * c + 26 := by
  have hd : squarePattern.Fits 5 := by decide +kernel
  have hr : squarePattern.activeCount ≤ c := (by decide : squarePattern.activeCount ≤ 5).trans hc
  obtain ⟨hconn, he⟩ := squarePattern.graph_connected_edgeCount hd hr
  obtain ⟨hV, hcut⟩ := squarePattern.graph_order_cutCount hd hr
  exact ⟨hconn, he, hV, hcut, (squarePattern.connectedSetCount_five_noncut hd hc).2.mpr
    (by decide +kernel)⟩

end D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score
