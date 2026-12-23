/- GID: D5/S3/Combinatorics/Graph/PStability/HalfGraph
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/PStability/HalfGraph
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Unique labeled half-graph and exponential upward perturbations. -/

import D5.S3.Combinatorics.Graph.PStability.Join
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset

/-!
# Fixed-label half-graph perturbations

The split half-graph of Erdős, Miklós and Soukup, arXiv:2405.12013v2,
Lemma 5.9, has a unique realization of its base degree vector. The chain
construction below gives an explicit family of upward perturbations indexed
by subsets of its internal diagonals.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PStableHalfGraph

open PStableJoin
open scoped BigOperators

noncomputable section

abbrev Labels (m : ℕ) := Fin m ⊕ Fin m

/-- A split graph, whose cross edges are given by the relation (C). -/
private def splitGraph {m : ℕ} (C : Fin m → Fin m → Prop) : SimpleGraph (Labels m) where
  Adj
    | .inl _, .inl _ => False
    | .inl i, .inr j => C i j
    | .inr j, .inl i => C i j
    | .inr i, .inr j => i ≠ j
  symm := ⟨by intro x y h; cases x <;> cases y <;> first | exact h | exact Ne.symm h⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

/-- The original half-graph. Indices are zero-based. -/
def halfGraph (m : ℕ) : SimpleGraph (Labels m) := splitGraph (fun i j => i ≤ j)

/-- The prescribed degrees in the original half-graph. -/
def halfDegree (m : ℕ) : Labels m → ℕ
  | .inl i => m - i.val
  | .inr j => m + j.val

open Classical in
private theorem degree_split_left {m : ℕ} (C : Fin m → Fin m → Prop) (i : Fin m) :
    vertexDegree (splitGraph C) (.inl i) = (Finset.univ.filter (C i)).card := by
  classical
  have h : (splitGraph C).neighborFinset (.inl i) =
      (∅ : Finset (Fin m)).disjSum (Finset.univ.filter (C i)) := by
    ext x
    cases x <;>
      simp only [SimpleGraph.mem_neighborFinset, Finset.inl_mem_disjSum,
        Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty,
        true_and] <;> rfl
  simp [vertexDegree, ← SimpleGraph.card_neighborFinset_eq_degree, h]

open Classical in
private theorem degree_split_right {m : ℕ} (C : Fin m → Fin m → Prop) (j : Fin m) :
    vertexDegree (splitGraph C) (.inr j) =
      (Finset.univ.filter (fun i => C i j)).card + (m - 1) := by
  classical
  have h : (splitGraph C).neighborFinset (.inr j) =
      (Finset.univ.filter (fun i => C i j)).disjSum (Finset.univ.erase j) := by
    ext x
    cases x <;>
      simp only [SimpleGraph.mem_neighborFinset, Finset.inl_mem_disjSum,
        Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase,
        true_and, and_true]
    · rfl
    · exact ne_comm
  simp [vertexDegree, ← SimpleGraph.card_neighborFinset_eq_degree, h]

theorem halfGraph_realizes (m : ℕ) (v : Labels m) :
    vertexDegree (halfGraph m) v = halfDegree m v := by
  classical
  cases v with
  | inl i =>
    rw [halfGraph, degree_split_left]
    change _ = m - i.val
    rw [← Fin.card_Ici i]
    congr 1
    apply Finset.ext
    intro j
    simp
  | inr j =>
    rw [halfGraph, degree_split_right]
    calc
      _ = (Finset.Iic j).card + (m - 1) := by
        congr 2
        apply Finset.ext
        intro i
        simp
      _ = _ := by rw [Fin.card_Iic]; simp only [halfDegree]; omega

private def oldLabel (m : ℕ) : Labels m ↪ Labels (m + 1) :=
  ⟨Sum.map Fin.castSucc Fin.castSucc, by
    intro x y h
    cases x <;> cases y <;> simp_all⟩

private theorem last_left_not_old {m : ℕ} (v : Labels m) :
    oldLabel m v ≠ Sum.inl (Fin.last m) := by
  cases v with
  | inl i =>
    intro h
    have h' := congrArg Fin.val (Sum.inl.inj h)
    simp at h'
    omega
  | inr i => exact Sum.inr_ne_inl

private theorem last_right_not_old {m : ℕ} (v : Labels m) :
    oldLabel m v ≠ Sum.inr (Fin.last m) := by
  cases v with
  | inl i => exact Sum.inl_ne_inr
  | inr i =>
    intro h
    have h' := congrArg Fin.val (Sum.inr.inj h)
    simp at h'
    omega

private theorem label_cases {m : ℕ} (v : Labels (m + 1)) :
    v = Sum.inl (Fin.last m) ∨ v = Sum.inr (Fin.last m) ∨
      ∃ w : Labels m, v = oldLabel m w := by
  cases v with
  | inl i =>
    induction i using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast i => exact Or.inr (Or.inr ⟨.inl i, rfl⟩)
  | inr i =>
    induction i using Fin.lastCases with
    | last => exact Or.inr (Or.inl rfl)
    | cast i => exact Or.inr (Or.inr ⟨.inr i, rfl⟩)

/-- Removing the last A and B vertices reduces the degree vector to the
preceding half-graph vector. The maximal B vertex is universal, and the last
A vertex has it as its sole neighbor. -/
theorem halfGraph_unique (m : ℕ) (G : SimpleGraph (Labels m))
    (hG : ∀ v, vertexDegree G v = halfDegree m v) : G = halfGraph m := by
  classical
  induction m with
  | zero =>
    ext v w
    cases v with
    | inl i => exact Fin.elim0 i
    | inr i => exact Fin.elim0 i
  | succ m ih =>
    let a : Labels (m + 1) := .inl (Fin.last m)
    let b : Labels (m + 1) := .inr (Fin.last m)
    have hab : a ≠ b := by simp [a, b]
    have hb : G.IsUniversal b := by
      apply (G.degree_eq_card_sub_one b).1
      change vertexDegree G b = _
      rw [hG]
      simp [b, halfDegree]
    have ha : G.degree a = 1 := by
      change vertexDegree G a = 1
      rw [hG]
      simp [a, halfDegree]
    have hab_adj := G.adj_symm (hb hab.symm)
    have ha_only : ∀ v, G.Adj a v ↔ v = b := by
      obtain ⟨w, hw, hunique⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp ha)
      have hwb : b = w := hunique b hab_adj
      intro v
      exact ⟨fun hv => (hunique v hv).trans hwb.symm, fun e => e.symm ▸ hab_adj⟩
    let H := G.comap (oldLabel m)
    have hdegree (v : Labels m) : vertexDegree G (oldLabel m v) = vertexDegree H v + 1 := by
      have hn : G.neighborFinset (oldLabel m v) =
          insert b ((H.neighborFinset v).map (oldLabel m)) := by
        ext x
        rcases label_cases x with rfl | rfl | ⟨w, rfl⟩
        · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map]
          have hx : ¬ G.Adj (oldLabel m v) a := fun h =>
            last_right_not_old v ((ha_only _).mp (G.adj_symm h))
          simp [hx, hab, a, b, last_left_not_old]
        · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map]
          exact iff_of_true (G.adj_symm (hb (last_right_not_old v).symm)) (Or.inl rfl)
        · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map]
          rw [or_iff_right (show oldLabel m w ≠ b from last_right_not_old w)]
          exact ⟨fun h => ⟨w, h, rfl⟩, fun ⟨z, hz, he⟩ =>
            (oldLabel m).injective he ▸ hz⟩
      have hnot : b ∉ (H.neighborFinset v).map (oldLabel m) := by
        simp [b, last_right_not_old]
      simp [vertexDegree, ← SimpleGraph.card_neighborFinset_eq_degree, hn,
        Finset.card_insert_of_notMem hnot]
      rfl
    have hH : ∀ v, vertexDegree H v = halfDegree m v := by
      intro v
      have hv := hdegree v
      rw [hG] at hv
      cases v with
      | inl i =>
        change m + 1 - i.val = vertexDegree H (.inl i) + 1 at hv
        simp only [halfDegree]
        omega
      | inr j =>
        change m + 1 + j.val = vertexDegree H (.inr j) + 1 at hv
        simp only [halfDegree]
        omega
    have hOld := ih H hH
    have ha_base (v : Labels (m + 1)) : (halfGraph (m + 1)).Adj a v ↔ v = b := by
      cases v with
      | inl i => simp [halfGraph, splitGraph, a, b]
      | inr j =>
        change Fin.last m ≤ j ↔ Sum.inr j = Sum.inr (Fin.last m)
        simp only [Sum.inr.injEq]
        exact ⟨fun h => le_antisymm (Fin.le_last j) h, fun h => h.symm ▸ le_rfl⟩
    have hb_base : (halfGraph (m + 1)).IsUniversal b := by
      intro x hx
      cases x with
      | inl i => exact Fin.le_last i
      | inr j => exact fun e => hx (congrArg Sum.inr e)
    ext x y
    rcases label_cases x with rfl | rfl | ⟨v, rfl⟩
    · exact (ha_only y).trans (ha_base y).symm
    · by_cases h : b = y
      · subst y; exact iff_of_false (G.loopless.irrefl _) ((halfGraph _).loopless.irrefl _)
      · exact iff_of_true (hb h) (hb_base h)
    · rcases label_cases y with rfl | rfl | ⟨w, rfl⟩
      · rw [G.adj_comm, (halfGraph (m + 1)).adj_comm, ha_only, ha_base]
      · exact iff_of_true (G.adj_symm (hb (last_right_not_old v).symm))
          ((halfGraph (m + 1)).adj_symm (hb_base (last_right_not_old v).symm))
      · have h : H.Adj v w ↔ (halfGraph m).Adj v w := by rw [hOld]
        cases v <;> cases w
        · exact h
        · exact h
        · exact h
        · exact h.trans (not_congr Fin.castSucc_inj).symm

/-- Exactly one graph realizes the base degree vector. -/
theorem halfGraph_realizationCount (m : ℕ) : realizationCount (halfDegree m) = 1 := by
  classical
  let : Unique (Realization (halfDegree m)) :=
    { default := ⟨halfGraph m, halfGraph_realizes m⟩
      uniq := fun G => Subtype.ext (halfGraph_unique m G.val G.property) }
  simp [realizationCount, Nat.card_eq_fintype_card]

/-- The endpoints and the chosen internal indices, in zero-based coordinates. -/
def internalIndex (k : ℕ) : Fin k ↪ Fin (k + 2) :=
  ⟨fun i => ⟨i.val + 1, by omega⟩, by
    intro i j h
    apply Fin.ext
    have h' := congrArg Fin.val h
    simp at h'
    omega⟩

private def chain {k : ℕ} (S : Finset (Fin k)) : Finset (Fin (k + 2)) :=
  insert 0 (insert (Fin.last (k + 1)) (S.map (internalIndex k)))

/-- A chosen row and its immediately preceding chosen column. -/
private def step {m : ℕ} (T : Finset (Fin m)) (i j : Fin m) : Prop :=
  i ∈ T ∧ j ∈ T ∧ j < i ∧ ∀ z ∈ T, j < z → ¬ z < i

private theorem step_unique_left {m : ℕ} {T : Finset (Fin m)} {i j j' : Fin m}
    (h : step T i j) (h' : step T i j') : j = j' := by
  rcases lt_trichotomy j j' with hlt | he | hgt
  · exact False.elim (h.2.2.2 j' h'.2.1 hlt h'.2.2.1)
  · exact he
  · exact False.elim (h'.2.2.2 j h.2.1 hgt h.2.2.1)

private theorem step_unique_right {m : ℕ} {T : Finset (Fin m)} {i i' j : Fin m}
    (h : step T i j) (h' : step T i' j) : i = i' := by
  rcases lt_trichotomy i i' with hlt | he | hgt
  · exact False.elim (h'.2.2.2 i h.1 h.2.2.1 hlt)
  · exact he
  · exact False.elim (h.2.2.2 i' h'.1 h'.2.2.1 hgt)

private theorem exists_step_left {m : ℕ} (T : Finset (Fin m)) {i p : Fin m}
    (hi : i ∈ T) (hp : p ∈ T) (hlt : p < i) : ∃ j, step T i j := by
  let U := T.filter (· < i)
  have hU : U.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, hlt⟩⟩
  let j := U.max' hU
  have hj := Finset.mem_filter.mp (U.max'_mem hU)
  refine ⟨j, hi, hj.1, hj.2, ?_⟩
  intro z hz hjz hzi
  exact (not_lt_of_ge (U.le_max' z (Finset.mem_filter.mpr ⟨hz, hzi⟩))) hjz

private theorem exists_step_right {m : ℕ} (T : Finset (Fin m)) {j p : Fin m}
    (hj : j ∈ T) (hp : p ∈ T) (hlt : j < p) : ∃ i, step T i j := by
  let U := T.filter (j < ·)
  have hU : U.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, hlt⟩⟩
  let i := U.min' hU
  have hi := Finset.mem_filter.mp (U.min'_mem hU)
  refine ⟨i, hi.1, hj, hi.2, ?_⟩
  intro z hz hjz hzi
  exact (not_lt_of_ge (U.min'_le z (Finset.mem_filter.mpr ⟨hz, hjz⟩))) hzi

private theorem internal_ne_zero {k : ℕ} (i : Fin k) : internalIndex k i ≠ 0 := by
  intro h
  have h' := congrArg Fin.val h
  change i.val + 1 = 0 at h'
  omega

private theorem internal_ne_last {k : ℕ} (i : Fin k) :
    internalIndex k i ≠ Fin.last (k + 1) := by
  intro h
  have h' := congrArg Fin.val h
  change i.val + 1 = k + 1 at h'
  omega

/-- Remove exactly the selected internal diagonals, and add exactly the edges
from a chosen index to its immediately preceding chosen index. -/
private def perturbedCross {k : ℕ} (S : Finset (Fin k)) (i j : Fin (k + 2)) : Prop :=
  (i ≤ j ∧ ¬ (i = j ∧ i ∈ S.map (internalIndex k))) ∨ step (chain S) i j

def perturbedGraph {k : ℕ} (S : Finset (Fin k)) : SimpleGraph (Labels (k + 2)) :=
  splitGraph (perturbedCross S)

open Classical in
private theorem row_count {k : ℕ} (S : Finset (Fin k)) (i : Fin (k + 2)) :
    (Finset.univ.filter (perturbedCross S i)).card =
      k + 2 - i.val + if i = Fin.last (k + 1) then 1 else 0 := by
  classical
  let D := S.map (internalIndex k)
  let T := chain S
  let L := Fin.last (k + 1)
  have h0 : (0 : Fin (k + 2)) ∉ D := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    exact internal_ne_zero j hj
  have hL : L ∉ D := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    exact internal_ne_last j hj
  have count_base : (Finset.Ici i).card = k + 2 - i.val := Fin.card_Ici i
  by_cases hi : i ∈ D
  · have hi0 : i ≠ 0 := fun e => h0 (e ▸ hi)
    have hiL : i ≠ L := fun e => hL (e ▸ hi)
    obtain ⟨j, hj⟩ := exists_step_left T
      (show i ∈ T from Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))
      (show (0 : Fin (k + 2)) ∈ T by simp [T, chain])
      (lt_of_le_of_ne (Fin.zero_le i) hi0.symm)
    have he : Finset.univ.filter (perturbedCross S i) =
        insert j ((Finset.Ici i).erase i) := by
      apply Finset.ext
      intro z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, Finset.mem_Ici]
      change ((i ≤ z ∧ ¬(i = z ∧ i ∈ D)) ∨ step T i z) ↔ _
      simp only [hi, and_true]
      constructor
      · rintro (⟨hz, hn⟩ | h)
        · exact Or.inr ⟨Ne.symm hn, hz⟩
        · exact Or.inl (step_unique_left h hj)
      · rintro (rfl | ⟨hn, hz⟩)
        · exact Or.inr hj
        · exact Or.inl ⟨hz, Ne.symm hn⟩
    have hn : j ∉ (Finset.Ici i).erase i := fun h =>
      (not_le_of_gt hj.2.2.1) (Finset.mem_Ici.mp (Finset.mem_of_mem_erase h))
    rw [he, Finset.card_insert_of_notMem hn,
      Finset.card_erase_add_one (by simp : i ∈ Finset.Ici i), count_base]
    simp [show i ≠ Fin.last (k + 1) from hiL]
  · by_cases hiL : i = L
    · subst i
      obtain ⟨j, hj⟩ := exists_step_left T (i := L) (p := 0) (by simp [T, chain, L])
        (by simp [T, chain]) (by change 0 < k + 1; omega)
      have he : Finset.univ.filter (perturbedCross S L) = insert j (Finset.Ici L) := by
        apply Finset.ext
        intro z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_Ici]
        change ((L ≤ z ∧ ¬(L = z ∧ L ∈ D)) ∨ step T L z) ↔ _
        simp only [hL, and_false, not_false_eq_true, and_true]
        constructor
        · rintro (hz | hz)
          · exact Or.inr hz
          · exact Or.inl (step_unique_left hz hj)
        · rintro (rfl | hz)
          · exact Or.inr hj
          · exact Or.inl hz
      have hn : j ∉ Finset.Ici L := fun h => (not_le_of_gt hj.2.2.1) (Finset.mem_Ici.mp h)
      rw [he, Finset.card_insert_of_notMem hn, Fin.card_Ici]
      simp [L]
    · have noStep (j : Fin (k + 2)) : ¬ step T i j := by
        intro h
        have hm := h.1
        change i ∈ insert 0 (insert L D) at hm
        rcases Finset.mem_insert.mp hm with hzero | hm
        · exact (not_lt_of_ge (Fin.zero_le j)) (hzero ▸ h.2.2.1)
        · rcases Finset.mem_insert.mp hm with he | hm
          · exact hiL he
          · exact hi hm
      have he : Finset.univ.filter (perturbedCross S i) = Finset.Ici i := by
        apply Finset.ext
        intro z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
        change ((i ≤ z ∧ ¬(i = z ∧ i ∈ D)) ∨ step T i z) ↔ _
        simp only [hi, and_false, not_false_eq_true, and_true]
        exact or_iff_left (noStep z)
      rw [he, count_base]
      simp [show i ≠ Fin.last (k + 1) from hiL]

open Classical in
private theorem col_count {k : ℕ} (S : Finset (Fin k)) (j : Fin (k + 2)) :
    (Finset.univ.filter (fun i => perturbedCross S i j)).card =
      j.val + 1 + if j = 0 then 1 else 0 := by
  classical
  let D := S.map (internalIndex k)
  let T := chain S
  let L := Fin.last (k + 1)
  have h0 : (0 : Fin (k + 2)) ∉ D := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    exact internal_ne_zero i hi
  by_cases hj : j ∈ D
  · have hj0 : j ≠ 0 := fun e => h0 (e ▸ hj)
    have hjL : j ≠ L := by
      intro e
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hj
      exact internal_ne_last i (hi.trans e)
    obtain ⟨i, hi⟩ := exists_step_right T
      (show j ∈ T from Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))
      (show L ∈ T by simp [T, chain, L])
      (lt_of_le_of_ne (Fin.le_last j) hjL)
    have he : Finset.univ.filter (fun i => perturbedCross S i j) =
        insert i ((Finset.Iic j).erase j) := by
      apply Finset.ext
      intro z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, Finset.mem_Iic]
      change ((z ≤ j ∧ ¬(z = j ∧ z ∈ D)) ∨ step T z j) ↔ _
      constructor
      · rintro (⟨hz, hn⟩ | h)
        · exact Or.inr ⟨fun e => hn ⟨e, e.symm ▸ hj⟩, hz⟩
        · exact Or.inl (step_unique_right h hi)
      · rintro (rfl | ⟨hn, hz⟩)
        · exact Or.inr hi
        · exact Or.inl ⟨hz, fun h => hn h.1⟩
    have hn : i ∉ (Finset.Iic j).erase j := fun h =>
      (not_le_of_gt hi.2.2.1) (Finset.mem_Iic.mp (Finset.mem_of_mem_erase h))
    rw [he, Finset.card_insert_of_notMem hn,
      Finset.card_erase_add_one (by simp : j ∈ Finset.Iic j), Fin.card_Iic]
    simp [hj0]
  · by_cases hj0 : j = 0
    · subst j
      obtain ⟨i, hi⟩ := exists_step_right T (j := 0) (p := L)
        (by simp [T, chain]) (by simp [T, chain, L]) (by change 0 < k + 1; omega)
      have he : Finset.univ.filter (fun i => perturbedCross S i 0) =
          insert i (Finset.Iic 0) := by
        apply Finset.ext
        intro z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_Iic]
        change ((z ≤ 0 ∧ ¬(z = 0 ∧ z ∈ D)) ∨ step T z 0) ↔ _
        constructor
        · rintro (⟨hz,_⟩ | h)
          · exact Or.inr hz
          · exact Or.inl (step_unique_right h hi)
        · rintro (rfl | hz)
          · exact Or.inr hi
          · exact Or.inl ⟨hz, fun h => h0 (h.1 ▸ h.2)⟩
      have hn : i ∉ Finset.Iic 0 := fun h => (not_le_of_gt hi.2.2.1) (Finset.mem_Iic.mp h)
      rw [he, Finset.card_insert_of_notMem hn, Fin.card_Iic]
      simp
    · have noStep (i : Fin (k + 2)) : ¬ step T i j := by
        intro h
        have hm := h.2.1
        change j ∈ insert 0 (insert L D) at hm
        rcases Finset.mem_insert.mp hm with he | hm
        · exact hj0 he
        · rcases Finset.mem_insert.mp hm with he | hm
          · exact (not_lt_of_ge (Fin.le_last i)) ((show j = Fin.last (k + 1) from he) ▸ h.2.2.1)
          · exact hj hm
      have he : Finset.univ.filter (fun i => perturbedCross S i j) = Finset.Iic j := by
        apply Finset.ext
        intro z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
        change ((z ≤ j ∧ ¬(z = j ∧ z ∈ D)) ∨ step T z j) ↔ _
        exact ⟨fun h => h.elim And.left (fun h => False.elim (noStep z h)),
          fun h => Or.inl ⟨h, fun e => hj (e.1 ▸ e.2)⟩⟩
      rw [he, Fin.card_Iic]
      simp [hj0]

/-- The increment is at the last A vertex and the first B vertex, as in the
original perturbation. -/
def increasedPair (k : ℕ) : Sym2 (Labels (k + 2)) :=
  s(Sum.inl (Fin.last (k + 1)), Sum.inr 0)

theorem perturbedGraph_realizes {k : ℕ} (S : Finset (Fin k)) (v : Labels (k + 2)) :
    vertexDegree (perturbedGraph S) v = raisePair (halfDegree (k + 2)) (increasedPair k) v := by
  classical
  cases v with
  | inl i =>
    rw [perturbedGraph, degree_split_left, row_count]
    simp [raisePair, increasedPair, Sym2.mem_iff, halfDegree]
  | inr j =>
    rw [perturbedGraph, degree_split_right, col_count]
    simp only [raisePair, increasedPair, Sym2.mem_iff, Sum.inr_ne_inl, false_or,
      Sum.inr.injEq, halfDegree]
    omega

/-- Reading the missing internal diagonals recovers the chosen subset. -/
private theorem missing_diagonal_iff {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    ¬ (perturbedGraph S).Adj (.inl (internalIndex k i)) (.inr (internalIndex k i)) ↔
      i ∈ S := by
  classical
  change ¬ perturbedCross S (internalIndex k i) (internalIndex k i) ↔ _
  simp [perturbedCross, step]

def perturbationEmbedding (k : ℕ) :
    Finset (Fin k) ↪ Realization (raisePair (halfDegree (k + 2)) (increasedPair k)) where
  toFun S := ⟨perturbedGraph S, perturbedGraph_realizes S⟩
  inj' := by
    intro S T h
    have he : perturbedGraph S = perturbedGraph T := congrArg Subtype.val h
    ext i
    rw [← missing_diagonal_iff S, ← missing_diagonal_iff T, he]

theorem perturbation_lower (k : ℕ) :
    2 ^ k ≤ realizationCount (raisePair (halfDegree (k + 2)) (increasedPair k)) := by
  classical
  have : Finite (Realization (raisePair (halfDegree (k + 2)) (increasedPair k))) := by
    unfold Realization
    infer_instance
  have h := Nat.card_le_card_of_injective _ (perturbationEmbedding k).injective
  simpa [Nat.card_eq_fintype_card (α := Finset (Fin k)), Fintype.card_finset,
    realizationCount] using h

private theorem upwardSum_lower (k : ℕ) : 2 ^ k ≤ upwardSum (halfDegree (k + 2)) := by
  classical
  apply (perturbation_lower k).trans
  unfold upwardSum
  apply Finset.single_le_sum (f := fun p => realizationCount (raisePair (halfDegree (k + 2)) p))
  · intro p _; exact Nat.zero_le _
  · simp [vertexPairs, increasedPair]

/-- The full upward ratio obeys the original exponential lower bound. -/
private theorem upwardRatio_lower (m : ℕ) (hm : 2 ≤ m) :
    (2 : ℚ) ^ (m - 2) ≤ upwardRatio (halfDegree m) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
  rw [upwardRatio, halfGraph_realizationCount, Nat.cast_one, div_one]
  simp only [Nat.add_sub_cancel]
  exact_mod_cast upwardSum_lower k

/-- The real - valued source ratio required by the padding - scale argument. -/
theorem sourceRatio_lower (m : ℕ) (hm : 2 ≤ m) :
    (2 : ℝ) ^ (m - 2) ≤ (upwardRatio (halfDegree m) : ℝ) := by
  exact_mod_cast upwardRatio_lower m hm


end
end PStableHalfGraph
