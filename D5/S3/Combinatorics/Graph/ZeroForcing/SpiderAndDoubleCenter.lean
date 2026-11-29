/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SpiderAndDoubleCenter
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/SpiderAndDoubleCenter
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Native comparison trees and their leaf counts. -/

import D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree
import D5.S3.Combinatorics.Graph.ZeroForcing.ConnectedForcingCrossingRefutation
import D5.S3.Combinatorics.Graph.ZeroForcing.SpiderConnectedForcing
import D5.S3.Combinatorics.Graph.ZeroForcing.TreeBranchCore

/-! Native comparison trees and their leaf counts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction

open SimpleGraph Finset
open ConnectedForcingCrossingRefutation
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree

open scoped Sym2

/-- A finite graph with one rank-decreasing parent per nonroot vertex is a tree
when its edges are precisely the child-parent pairs. -/
private theorem isTree_of_parent {V : Type*} [Finite V] (T : SimpleGraph V)
    (r : V) (rank : V → ℕ) (parent : V → V)
    (hparent : ∀ v, v ≠ r → rank (parent v) < rank v)
    (hadj : ∀ v w, T.Adj v w ↔ (v ≠ r ∧ parent v = w) ∨ (w ≠ r ∧ parent w = v)) :
    T.IsTree := by
  classical
  let := Fintype.ofFinite V
  have hr : ∀ v, T.Reachable r v := by
    intro v
    refine (measure rank).wf.induction v ?_
    intro v ih
    by_cases hv : v = r
    · subst v; exact .rfl
    have he : T.Adj v (parent v) := (hadj _ _).mpr (Or.inl ⟨hv, rfl⟩)
    exact (ih _ (hparent v hv)).trans he.symm.reachable
  have : Nonempty V := ⟨r⟩
  refine isTree_iff_connected_and_card.mpr ⟨⟨fun u v => (hr u).symm.trans (hr v)⟩, ?_⟩
  let edge (x : {v : V // v ≠ r}) : T.edgeSet :=
    ⟨s(x.val, parent x.val),
      (SimpleGraph.mem_edgeSet (G := T)).mpr ((hadj _ _).mpr (Or.inl ⟨x.property, rfl⟩))⟩
  have hedgeInj : Function.Injective edge := by
    intro x y h
    have he : s(x.val, parent x.val) = s(y.val, parent y.val) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp he with ⟨hxy, _⟩ | ⟨hxy, hyx⟩
    · exact Subtype.ext hxy
    · have hx := hparent x.val x.property
      have hy := hparent y.val y.property
      rw [← hxy] at hy
      rw [hyx] at hx
      omega
  have hedgeSurj : Function.Surjective edge := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf v w =>
      rcases (hadj v w).mp ((SimpleGraph.mem_edgeSet (G := T)).mp he) with ⟨hv, hp⟩ | ⟨hw, hp⟩
      · exact ⟨⟨v, hv⟩, Subtype.ext (by simp [edge, hp])⟩
      · exact ⟨⟨w, hw⟩, Subtype.ext (by simp [edge, hp, Sym2.eq_swap])⟩
  have hc := Nat.card_congr (Equiv.ofBijective edge ⟨hedgeInj, hedgeSurj⟩)
  rw [← hc]
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype_compl] using
    (show Fintype.card V - 1 + 1 = Fintype.card V by
      have : Nonempty V := ⟨r⟩
      have := Fintype.card_pos (α := V)
      omega)

private def spiderRank {p : ℕ} {h : Fin p → ℕ} : SpiderConnectedForcing.V h → ℕ
  | none => 0
  | some x => x.2.val + 1

private def spiderParent {p : ℕ} {h : Fin p → ℕ} :
    SpiderConnectedForcing.V h → SpiderConnectedForcing.V h
  | none => none
  | some ⟨j, i⟩ => if hi : i.val = 0 then none else some ⟨j, ⟨i.val - 1, by omega⟩⟩

private theorem spider_parent_description {p : ℕ} {h : Fin p → ℕ}
    (v w : SpiderConnectedForcing.V h) :
    (SpiderConnectedForcing.spider h).Adj v w ↔
      (v ≠ none ∧ spiderParent v = w) ∨ (w ≠ none ∧ spiderParent w = v) := by
  rcases v with _ | ⟨j, i⟩ <;> rcases w with _ | ⟨k, t⟩
  · simp [SpiderConnectedForcing.spider]
  · simp [SpiderConnectedForcing.spider, SpiderConnectedForcing.adj, spiderParent]
  · simp [SpiderConnectedForcing.spider, SpiderConnectedForcing.adj, spiderParent]
  · by_cases hji : j = k
    · subst k
      simp [SpiderConnectedForcing.spider, SpiderConnectedForcing.adj, spiderParent,
        Fin.ext_iff]
      omega
    · simp [SpiderConnectedForcing.spider, SpiderConnectedForcing.adj, spiderParent,
        hji, Ne.symm hji]

theorem spider_isTree {p : ℕ} (h : Fin p → ℕ) :
    (SpiderConnectedForcing.spider h).IsTree := by
  apply isTree_of_parent _ none spiderRank spiderParent _ spider_parent_description
  rintro (_ | ⟨j, i⟩) hv
  · exact (hv rfl).elim
  by_cases hi : i.val = 0 <;> simp [spiderRank, spiderParent, hi]; omega
private theorem leaf_iff_no_children {V : Type*} (T : SimpleGraph V)
    (r : V) (rank : V → ℕ) (parent : V → V)
    (hparent : ∀ v, v ≠ r → rank (parent v) < rank v)
    (hadj : ∀ v w, T.Adj v w ↔ (v ≠ r ∧ parent v = w) ∨ (w ≠ r ∧ parent w = v))
    {v : V} (hv : v ≠ r) :
    Nat.card (T.neighborSet v) = 1 ↔ ¬ ∃ w, w ≠ r ∧ parent w = v := by
  have hp : T.Adj v (parent v) := (hadj _ _).mpr (Or.inl ⟨hv, rfl⟩)
  rw [leaf_iff_unique_neighbor T v]
  constructor
  · rintro ⟨w, hw, hu⟩ ⟨x, hx, hxv⟩
    have he : x = parent v := (hu x ((hadj _ _).mpr (Or.inr ⟨hx, hxv⟩))).trans (hu _ hp).symm
    have hlt := hparent x hx
    rw [hxv, he] at hlt
    exact (not_lt_of_ge (hparent v hv).le) hlt
  · intro hn
    refine ⟨parent v, hp, fun u hu => ?_⟩
    exact ((hadj _ _).mp hu).elim (fun h => h.2.symm) (fun h => (hn ⟨u, h⟩).elim)

theorem spider_leafCount {p : ℕ} (h : Fin p → ℕ) (hp : 2 ≤ p)
    (hpos : ∀ j, 0 < h j) :
    leafCount (SpiderConnectedForcing.spider h) = p := by
  classical
  let T := SpiderConnectedForcing.spider h
  have hc : Nat.card (T.neighborSet none) ≠ 1 := by
    intro h1
    obtain ⟨w, _, hw⟩ := (leaf_iff_unique_neighbor T none).mp h1
    let i : Fin p := ⟨0, by omega⟩
    let j : Fin p := ⟨1, by omega⟩
    have hbase (k : Fin p) : T.Adj none (some ⟨k, ⟨0, hpos k⟩⟩) := Eq.refl _
    have he : (some ⟨i, ⟨0, hpos i⟩⟩ : SpiderConnectedForcing.V h) =
        some ⟨j, ⟨0, hpos j⟩⟩ := (hw _ (hbase i)).trans (hw _ (hbase j)).symm
    have hij : i = j := congrArg Sigma.fst (Option.some.inj he)
    exact Nat.zero_ne_one (congrArg Fin.val hij)
  have hl (j : Fin p) (i : Fin (h j)) :
      Nat.card (T.neighborSet (some ⟨j, i⟩)) = 1 ↔ i.val + 1 = h j := by
    have hpar (v : SpiderConnectedForcing.V h) (hv : v ≠ none) :
        spiderRank (spiderParent v) < spiderRank v := by
      rcases v with _ | ⟨k, t⟩
      · exact (hv rfl).elim
      by_cases ht : t.val = 0 <;> simp [spiderRank, spiderParent, ht]; omega
    rw [leaf_iff_no_children T none spiderRank spiderParent hpar spider_parent_description
      (Option.some_ne_none _)]
    constructor
    · intro hn
      by_contra! hi
      have hz : i.val + 1 < h j := lt_of_le_of_ne i.isLt (by omega)
      apply hn
      refine ⟨some ⟨j, ⟨i.val + 1, hz⟩⟩, Option.some_ne_none _, ?_⟩
      simp [spiderParent]
    · intro hi
      rintro ⟨(_ | ⟨k, t⟩), hv, he⟩
      · exact hv rfl
      by_cases ht : t.val = 0
      · simp [spiderParent, ht] at he
      have he' := Option.some.inj (show some (⟨k, ⟨t.val - 1, by omega⟩⟩ :
        Σ j, Fin (h j)) = some ⟨j, i⟩ by simpa [spiderParent, ht] using he)
      have hkj : k = j := congrArg Sigma.fst he'
      subst k
      have hval : t.val - 1 = i.val := congrArg Fin.val (Sigma.mk.inj_iff.mp he').2.eq
      have htlt := t.isLt
      omega
  unfold leafCount
  change Nat.card {v : SpiderConnectedForcing.V h // Nat.card (T.neighborSet v) = 1} = p
  let terminal (j : Fin p) : Fin (h j) := ⟨h j - 1, by have := hpos j; omega⟩
  let f (j : Fin p) : {v : SpiderConnectedForcing.V h // Nat.card (T.neighborSet v) = 1} :=
    ⟨some ⟨j, terminal j⟩, (hl j (terminal j)).mpr (by dsimp [terminal]; have := hpos j; omega)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩), Nat.card_fin]
  · intro i j he
    exact congrArg Sigma.fst (Option.some.inj (congrArg Subtype.val he))
  · rintro ⟨(_ | ⟨j, i⟩), hv⟩
    · exact (hc hv).elim
    have he := (hl j i).mp hv
    refine ⟨j, Subtype.ext ?_⟩
    have hi : terminal j = i := Fin.ext (by dsimp [terminal]; omega)
    simp [f, hi]

private abbrev DoubleV {p : ℕ} (h : Fin p → ℕ) := Bool ⊕ (Σ j, Fin (h j))

private def owner {p : ℕ} (j : Fin p) : Bool := decide (2 ≤ j.val)

private def doubleAdj {p : ℕ} (h : Fin p → ℕ) : DoubleV h → DoubleV h → Prop
  | .inl a, .inl b => a ≠ b
  | .inl a, .inr ⟨j, i⟩ => a = owner j ∧ i.val = 0
  | .inr ⟨j, i⟩, .inl a => a = owner j ∧ i.val = 0
  | .inr ⟨j, i⟩, .inr ⟨k, t⟩ =>
    j = k ∧ (i.val + 1 = t.val ∨ t.val + 1 = i.val)

private def doubleTree {p : ℕ} (h : Fin p → ℕ) : SimpleGraph (DoubleV h) where
  Adj := doubleAdj h
  symm.symm u v huv := by
    rcases u with a | ⟨j, i⟩ <;> rcases v with b | ⟨k, t⟩ <;>
      simp only [doubleAdj] at huv ⊢
    · exact huv.symm
    · exact huv
    · exact huv
    · exact ⟨huv.1.symm, huv.2.symm⟩
  loopless.irrefl u hloop := by
    rcases u with a | ⟨j, i⟩ <;> simp [doubleAdj] at hloop

private def doubleRank {p : ℕ} {h : Fin p → ℕ} : DoubleV h → ℕ
  | .inl false => 0
  | .inl true => 1
  | .inr ⟨_, i⟩ => i.val + 2

private def doubleParent {p : ℕ} {h : Fin p → ℕ} : DoubleV h → DoubleV h
  | .inl _ => .inl false
  | .inr ⟨j, i⟩ =>
    if hi : i.val = 0 then .inl (owner j) else .inr ⟨j, ⟨i.val - 1, by omega⟩⟩

private theorem double_parent_description {p : ℕ} {h : Fin p → ℕ} (v w : DoubleV h) :
    (doubleTree h).Adj v w ↔
      (v ≠ .inl false ∧ doubleParent v = w) ∨ (w ≠ .inl false ∧ doubleParent w = v) := by
  rcases v with a | ⟨j, i⟩ <;> rcases w with b | ⟨k, t⟩
  · cases a <;> cases b <;> simp [doubleTree, doubleAdj, doubleParent]
  · cases a <;> by_cases ht : t.val = 0 <;>
      simp [doubleTree, doubleAdj, doubleParent, ht]
  · cases b <;> by_cases hi : i.val = 0 <;>
      simp [doubleTree, doubleAdj, doubleParent, hi]
  · by_cases hjk : j = k
    · subst k
      by_cases hi : i.val = 0 <;> by_cases ht : t.val = 0 <;>
        simp [doubleTree, doubleAdj, doubleParent, hi, ht, Fin.ext_iff] <;> omega
    · by_cases hi : i.val = 0 <;> by_cases ht : t.val = 0 <;>
        simp [doubleTree, doubleAdj, doubleParent, hjk, Ne.symm hjk, hi, ht]

private theorem double_parent_decreases {p : ℕ} {h : Fin p → ℕ}
    (v : DoubleV h) (hv : v ≠ .inl false) :
    doubleRank (doubleParent v) < doubleRank v := by
  rcases v with a | ⟨j, i⟩
  · cases a
    · exact (hv rfl).elim
    · simp [doubleRank, doubleParent]
  by_cases hi : i.val = 0
  · rw [show doubleParent (.inr ⟨j, i⟩ : DoubleV h) = .inl (owner j) by simp [doubleParent, hi]]
    cases owner j <;> simp [doubleRank]
  · simp [doubleParent, doubleRank, hi]
    omega

private theorem double_isTree {p : ℕ} (h : Fin p → ℕ) : (doubleTree h).IsTree :=
  isTree_of_parent _ (.inl false) doubleRank doubleParent
    double_parent_decreases double_parent_description

private def first {p : ℕ} {h : Fin p → ℕ} (hpos : ∀ j, 0 < h j) (j : Fin p) :
    DoubleV h := .inr ⟨j, ⟨0, hpos j⟩⟩

private theorem first_injective {p : ℕ} {h : Fin p → ℕ} (hpos : ∀ j, 0 < h j) :
    Function.Injective (first hpos) := by
  intro i j hij
  exact congrArg Sigma.fst (Sum.inr.inj hij)

private theorem arm_force_from_first {p : ℕ} {h : Fin p → ℕ}
    (hpos : ∀ j, 0 < h j) {S : Set (DoubleV h)} (j : Fin p)
    (hc : Black (doubleTree h) S (.inl (owner j)))
    (hfirst : Black (doubleTree h) S (first hpos j)) :
    ∀ i : Fin (h j), Black (doubleTree h) S (.inr ⟨j, i⟩) := by
  have aux (m : ℕ) : ∀ hm : m < h j,
      Black (doubleTree h) S (.inr ⟨j, ⟨m, hm⟩⟩) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      cases m with
      | zero => exact hfirst
      | succ t =>
        have ht : t < h j := by omega
        refine .force (u := .inr ⟨j, ⟨t, ht⟩⟩) (ih t (by omega) ht) ?_ ?_
        · exact ⟨rfl, Or.inl rfl⟩
        rintro (a | ⟨k, i⟩) ha hne
        · obtain ⟨rfl, _⟩ := show a = owner j ∧ t = 0 from ha
          exact hc
        obtain ⟨rfl, hi | hi⟩ := show j = k ∧ (t + 1 = i.val ∨ i.val + 1 = t) from ha
        · exact (hne (congrArg (fun i : Fin (h j) => (Sum.inr ⟨j, i⟩ : DoubleV h))
            (Fin.ext hi.symm))).elim
        · exact ih i.val (by omega) i.isLt
  exact fun i => aux i.val i.isLt

private theorem double_connected_forcing_witness {p : ℕ} {h : Fin p → ℕ}
    (hpos : ∀ j, 0 < h j) {i j : Fin p}
    (hi : owner i = false) (hj : owner j = true) :
    let S : Finset (DoubleV h) := by
      classical
      exact insert (.inl false) (insert (.inl true)
        (((univ.erase i).erase j).map ⟨first hpos, first_injective hpos⟩))
    S.card = p ∧ connectedForcing (doubleTree h) S := by
  classical
  dsimp only
  let kept := (univ.erase i).erase j
  let S := insert (.inl false) (insert (.inl true)
    (kept.map ⟨first hpos, first_injective hpos⟩))
  change S.card = p ∧ connectedForcing (doubleTree h) S
  have hij : i ≠ j := fun h => by rw [h, hj] at hi; contradiction
  have hne (a : Bool) : Sum.inl a ∉ kept.map ⟨first hpos, first_injective hpos⟩ := by
    simp [first]
  have hc (a : Bool) : Sum.inl a ∈ S := by cases a <;> simp [S]
  have hf (k : Fin p) (hki : k ≠ i) (hkj : k ≠ j) : first hpos k ∈ S := by
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    exact mem_map_of_mem _ (mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, mem_univ _⟩⟩)
  constructor
  · rw [show S.card = kept.card + 2 by simp [S, card_insert_of_notMem, hne]]
    have hcard : kept.card = p - 2 := by
      rw [show kept = (univ.erase i).erase j from rfl,
        card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
        card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      omega
    have := j.isLt
    have := i.isLt
    have hp : 2 ≤ p := by
      have hj' : 2 ≤ j.val := by simpa [owner] using hj
      omega
    omega
  constructor
  · let root : (S : Set (DoubleV h)) := ⟨.inl false, hc false⟩
    have hcenter (a : Bool) : ((doubleTree h).induce (S : Set _)).Reachable
        root ⟨.inl a, hc a⟩ := by
      cases a
      · exact .rfl
      · have he : ((doubleTree h).induce (S : Set _)).Adj root ⟨.inl true, hc true⟩ :=
          Bool.false_ne_true
        exact he.reachable
    have hreach (w : (S : Set (DoubleV h))) :
        ((doubleTree h).induce (S : Set _)).Reachable root w := by
      obtain ⟨w, hw⟩ := w
      have hw' : w = Sum.inl false ∨ w = Sum.inl true ∨
          w ∈ kept.map ⟨first hpos, first_injective hpos⟩ := by simpa [S] using hw
      rcases hw' with rfl | rfl | hw'
      · exact hcenter false
      · exact hcenter true
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hw'
      have he : ((doubleTree h).induce (S : Set _)).Adj
          ⟨.inl (owner k), hc _⟩ ⟨first hpos k, hw⟩ := ⟨rfl, rfl⟩
      exact (hcenter (owner k)).trans he.reachable
    have : Nonempty (S : Set (DoubleV h)) := ⟨root⟩
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  · have hb (a : Bool) : Black (doubleTree h) (S : Set _) (.inl a) := .init (hc a)
    have hout (k : Fin p) (a : Bool) (hk : owner k = a)
        (hsole : ∀ t, owner t = a → t ≠ k → t ≠ i ∧ t ≠ j) :
        Black (doubleTree h) (S : Set _) (first hpos k) := by
      have hadj : (doubleTree h).Adj (.inl a) (first hpos k) := ⟨hk.symm, rfl⟩
      refine .force (hb a) hadj ?_
      rintro (b | ⟨t, z⟩) hz hne
      · exact hb b
      obtain ⟨ha, hzero⟩ := show a = owner t ∧ z.val = 0 from hz
      have hze : (Sum.inr ⟨t, z⟩ : DoubleV h) = first hpos t := by
        congr 1
        exact congrArg (Sigma.mk t) (Fin.ext hzero)
      rw [hze] at hne ⊢
      obtain ⟨hti, htj⟩ := hsole t ha.symm (fun ht => hne (congrArg (first hpos) ht))
      exact .init (hf t hti htj)
    have hfi := hout i false hi (fun t ht hti => ⟨hti, fun h => by rw [h, hj] at ht; contradiction⟩)
    have hfj := hout j true hj (fun t ht htj => ⟨fun h => by rw [h, hi] at ht; contradiction, htj⟩)
    rintro (a | ⟨k, t⟩)
    · exact hb a
    refine arm_force_from_first hpos k (hb _) ?_ t
    rcases eq_or_ne k i with rfl | hki
    · exact hfi
    rcases eq_or_ne k j with rfl | hkj
    · exact hfj
    exact .init (hf k hki hkj)

private def inArm {p : ℕ} {h : Fin p → ℕ} (j : Fin p) (v : DoubleV h) : Prop :=
  ∃ t : Fin (h j), v = .inr ⟨j, t⟩

private theorem walk_exit {V : Type*} {T : SimpleGraph V} {S R : Set V}
    {u v : S} (w : (T.induce S).Walk u v) (hu : u.val ∈ R) (hv : v.val ∉ R) :
    ∃ a b : S, a.val ∈ R ∧ b.val ∉ R ∧ T.Adj a.val b.val := by
  induction w with
  | nil => exact (hv hu).elim
  | @cons x y z h w ih =>
    by_cases hy : y.val ∈ R
    · exact ih hy hv
    exact ⟨x, y, hu, hy, h⟩

private theorem leaves_adj_exit {p : ℕ} {h : Fin p → ℕ}
    (hpos : ∀ i, 0 < h i) {j : Fin p} {u v : DoubleV h}
    (huj : inArm j u) (hvj : ¬ inArm j v) (ha : (doubleTree h).Adj u v) :
    u = first hpos j ∧ v = .inl (owner j) := by
  obtain ⟨i, rfl⟩ := huj
  rcases v with a | ⟨k, t⟩
  · obtain ⟨rfl, hi⟩ := show a = owner j ∧ i.val = 0 from ha
    exact ⟨congrArg (fun i : Fin (h j) => (Sum.inr ⟨j, i⟩ : DoubleV h)) (Fin.ext hi), rfl⟩
  obtain ⟨rfl, _⟩ := show j = k ∧ (i.val + 1 = t.val ∨ t.val + 1 = i.val) from ha
  exact (hvj ⟨t, rfl⟩).elim

private theorem no_two_missing_at_center {p : ℕ} {h : Fin p → ℕ}
    (hpos : ∀ j, 0 < h j) {S : Finset (DoubleV h)} (hS : connectedForcing (doubleTree h) S)
    (hcenter : ∀ a : Bool, Sum.inl a ∈ S) {i j : Fin p}
    (he : owner i = owner j) (hi : first hpos i ∉ S) (hj : first hpos j ∉ S) :
    i = j := by
  classical
  by_contra hij
  have hinit (k : Fin p) (hk : first hpos k ∉ S) (w : DoubleV h) (hw : w ∈ S) :
      ¬ inArm k w := by
    intro hkw
    let R : Set (DoubleV h) := {v | inArm k v}
    let root : (S : Set (DoubleV h)) := ⟨.inl false, hcenter false⟩
    obtain ⟨walk⟩ := hS.1.preconnected ⟨w, hw⟩ root
    have hroot : root.val ∉ R := by rintro ⟨t, ht⟩; cases ht
    obtain ⟨a, b, ha, hb, hab⟩ := walk_exit walk hkw hroot
    exact hk ((leaves_adj_exit hpos ha hb hab).1 ▸ a.property)
  have hinv (v : DoubleV h) (hv : Black (doubleTree h) (S : Set _) v) :
      ¬ inArm i v ∧ ¬ inArm j v := by
    induction hv with
    | init hw => exact ⟨hinit i hi _ hw, hinit j hj _ hw⟩
    | @force u w _ huw _ ihu ihall =>
      constructor
      · intro hwi
        obtain ⟨hw, hu⟩ := leaves_adj_exit hpos hwi ihu.1 huw.symm
        have he' : (doubleTree h).Adj u (first hpos j) := by
          rw [hu]
          exact ⟨he, rfl⟩
        have hne : first hpos j ≠ w :=
          fun hh => hij ((first_injective hpos) (hw.symm.trans hh.symm))
        exact (ihall (first hpos j) he' hne).2 ⟨⟨0, hpos j⟩, rfl⟩
      · intro hwj
        obtain ⟨hw, hu⟩ := leaves_adj_exit hpos hwj ihu.2 huw.symm
        have he' : (doubleTree h).Adj u (first hpos i) := by
          rw [hu]
          exact ⟨he.symm, rfl⟩
        have hne : first hpos i ≠ w :=
          fun hh => hij ((first_injective hpos) (hh.trans hw))
        exact (ihall (first hpos i) he' hne).1 ⟨⟨0, hpos i⟩, rfl⟩
  exact (hinv (first hpos i) (hS.2 _)).1 ⟨⟨0, hpos i⟩, rfl⟩

open Classical in
private def doubleWitnessSet {p : ℕ} {h : Fin p → ℕ} (hpos : ∀ j, 0 < h j)
    (i j : Fin p) : Finset (DoubleV h) :=
  insert (.inl false) (insert (.inl true)
    (((univ.erase i).erase j).map ⟨first hpos, first_injective hpos⟩))

private theorem first_mem_doubleWitnessSet {p : ℕ} {h : Fin p → ℕ} (hpos : ∀ j, 0 < h j)
    (i j k : Fin p) :
    first hpos k ∈ doubleWitnessSet hpos i j ↔ k ≠ i ∧ k ≠ j := by
  classical
  have hm : first hpos k ∈ ((univ.erase i).erase j).map
      ⟨first hpos, first_injective hpos⟩ ↔ k ≠ i ∧ k ≠ j := by
    simp [and_comm, (first_injective hpos).eq_iff]
  simpa [doubleWitnessSet, first] using hm

private theorem double_centers_are_branches {p : ℕ} (hp : 4 ≤ p) {h : Fin p → ℕ}
    (hpos : ∀ j, 0 < h j) (a : Bool) :
    ∃ x y z : (doubleTree h).neighborSet (.inl a), x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  let i : Fin p := if a then ⟨2, by omega⟩ else ⟨0, by omega⟩
  let j : Fin p := if a then ⟨3, by omega⟩ else ⟨1, by omega⟩
  have hi : owner i = a := by cases a <;> simp [i, owner]
  have hj : owner j = a := by cases a <;> simp [j, owner]
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    cases a <;> simp [i, j] at hv
  refine ⟨⟨.inl (!a), ?_⟩, ⟨first hpos i, ⟨hi.symm, rfl⟩⟩,
    ⟨first hpos j, ⟨hj.symm, rfl⟩⟩, ?_, ?_, ?_⟩
  · cases a <;> simp [doubleTree, doubleAdj]
  · intro h
    cases congrArg Subtype.val h
  · intro h
    cases congrArg Subtype.val h
  · intro he
    exact hij (first_injective hpos (congrArg Subtype.val he))

private theorem omitted_pair_of_double_set {p : ℕ} (hp : 4 ≤ p) {h : Fin p → ℕ}
    (hpos : ∀ j, 0 < h j) {S : Finset (DoubleV h)} (hS : connectedForcing (doubleTree h) S)
    (hcard : S.card = p) :
    ∃ i j, owner i = false ∧ owner j = true ∧ S = doubleWitnessSet hpos i j := by
  classical
  have hcenter (a : Bool) : Sum.inl a ∈ S :=
    branch_mem_connected_forcing (double_isTree h).isAcyclic hS
      (double_centers_are_branches hp hpos a)
  let M (a : Bool) := (univ : Finset (Fin p)).filter fun j => owner j = a ∧ first hpos j ∉ S
  have hM (a : Bool) : (M a).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ha, hi⟩ := (mem_filter.mp hi).2
    obtain ⟨hb, hj⟩ := (mem_filter.mp hj).2
    exact no_two_missing_at_center hpos hS hcenter (ha.trans hb.symm) hi hj
  let kept : Finset (Fin p) := univ.filter fun j => first hpos j ∈ S
  let B : Finset (DoubleV h) :=
    insert (.inl false) (insert (.inl true) (kept.map ⟨first hpos, first_injective hpos⟩))
  have hBm (b : Bool) : Sum.inl b ∉ kept.map ⟨first hpos, first_injective hpos⟩ := by
    simp [first]
  have hB : B ⊆ S := by
    intro v hv
    simp only [B, mem_insert] at hv
    rcases hv with rfl | rfl | hv
    · exact hcenter false
    · exact hcenter true
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    exact (mem_filter.mp ha).2
  have hBcard : B.card = kept.card + 2 := by
    simp [B, card_insert_of_notMem, hBm]
  have hKept := card_le_card hB
  rw [hBcard, hcard] at hKept
  have hFull : kept.card + ((M false) ∪ (M true)).card = p := by
    have heq : M false ∪ M true = univ.filter fun j => first hpos j ∉ S := by
      ext j
      simp [M]
      cases owner j <;> simp
    rw [heq]
    simpa [kept] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin p))) (fun j => first hpos j ∈ S)
  have hUnion := card_union_le (M false) (M true)
  have hf := hM false
  have ht := hM true
  have hfpos : 0 < (M false).card := by omega
  have htpos : 0 < (M true).card := by omega
  obtain ⟨i, hi⟩ := card_pos.mp hfpos
  obtain ⟨j, hj⟩ := card_pos.mp htpos
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  have hcert := double_connected_forcing_witness hpos hi'.1 hj'.1
  change (doubleWitnessSet hpos i j).card = p ∧ _ at hcert
  refine ⟨i, j, hi'.1, hj'.1, (eq_of_subset_of_card_le ?_ (by rw [hcard, hcert.1])).symm⟩
  intro v hv
  simp only [doubleWitnessSet, mem_insert] at hv
  rcases hv with rfl | rfl | hv
  · exact hcenter false
  · exact hcenter true
  obtain ⟨k, hk, rfl⟩ := mem_map.mp hv
  have hkj := (mem_erase.mp hk).1
  have hki := (mem_erase.mp (mem_erase.mp hk).2).1
  by_contra hk'
  cases ha : owner k
  · exact hki (no_two_missing_at_center hpos hS hcenter (ha.trans hi'.1.symm) hk' hi'.2)
  · exact hkj (no_two_missing_at_center hpos hS hcenter (ha.trans hj'.1.symm) hk' hj'.2)

private theorem double_coefficient_at_leaves {p : ℕ} (hp : 4 ≤ p) {h : Fin p → ℕ}
    (hpos : ∀ j, 0 < h j) : coefficient (doubleTree h) p = 2 * (p - 2) := by
  classical
  let choices := (univ : Finset {i : Fin p // owner i = false}) ×ˢ
    (univ : Finset {j : Fin p // owner j = true})
  have hcard : choices.card = 2 * (p - 2) := by
    let ef : Fin 2 ≃ {i : Fin p // owner i = false} :=
      { toFun := fun i => ⟨⟨i.val, by have := i.isLt; omega⟩, by simp [owner, i.isLt]⟩
        invFun := fun i => ⟨i.val, by have h := i.property; simpa [owner] using h⟩
        left_inv := fun i => Fin.ext rfl
        right_inv := fun i => Subtype.ext (Fin.ext rfl) }
    let et : Fin (p - 2) ≃ {j : Fin p // owner j = true} :=
      { toFun := fun i => ⟨⟨i.val + 2, by have := i.isLt; omega⟩, by simp [owner]⟩
        invFun := fun j => ⟨j.val.val - 2, by
          have hj : 2 ≤ j.val.val := by simpa [owner] using j.property
          have := j.val.isLt
          omega⟩
        left_inv := fun i => Fin.ext (by simp)
        right_inv := fun j => Subtype.ext (Fin.ext (by
          have hj : 2 ≤ j.val.val := by simpa [owner] using j.property
          change j.val.val - 2 + 2 = j.val.val
          omega)) }
    rw [show choices = univ ×ˢ univ from rfl, card_product, card_univ, card_univ,
      ← Fintype.card_congr ef, ← Fintype.card_congr et]
    simp
  unfold coefficient
  rw [← hcard]
  symm
  refine card_bij (fun x _ => doubleWitnessSet hpos x.1.val x.2.val) ?_ ?_ ?_
  · intro x _
    have hx := double_connected_forcing_witness hpos x.1.property x.2.property
    exact mem_filter.mpr ⟨mem_univ _, hx⟩
  · intro x _ y _ he
    have hx (a : Fin p) : (a ≠ x.1.val ∧ a ≠ x.2.val) ↔ (a ≠ y.1.val ∧ a ≠ y.2.val) := by
      rw [← first_mem_doubleWitnessSet, ← first_mem_doubleWitnessSet, he]
    have hdiff {i j : Fin p} (hi : owner i = false) (hj : owner j = true) :
        i ≠ j := fun e => by rw [e, hj] at hi; contradiction
    apply Prod.ext
    · apply Subtype.ext
      by_contra hn
      have h := (hx x.1.val).mpr ⟨hn, hdiff x.1.property y.2.property⟩
      exact h.1 rfl
    · apply Subtype.ext
      by_contra hn
      have h := (hx x.2.val).mpr ⟨(hdiff y.1.property x.2.property).symm, hn⟩
      exact h.2 rfl
  · intro S hS
    obtain ⟨hc, hf⟩ := (mem_filter.mp hS).2
    obtain ⟨i, j, hi, hj, he⟩ := omitted_pair_of_double_set hp hpos hf hc
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), by simp [choices], he.symm⟩

private theorem double_leafCount {p : ℕ} (hp : 4 ≤ p) (h : Fin p → ℕ)
    (hpos : ∀ j, 0 < h j) : leafCount (doubleTree h) = p := by
  classical
  let T := doubleTree h
  have hc (a : Bool) : Nat.card (T.neighborSet (.inl a)) ≠ 1 := by
    intro h1
    obtain ⟨w, _, hw⟩ := (leaf_iff_unique_neighbor T _).mp h1
    obtain ⟨x, y, _, hxy, _, _⟩ := double_centers_are_branches hp hpos a
    exact hxy (Subtype.ext ((hw x x.property).trans (hw y y.property).symm))
  have hl (j : Fin p) (i : Fin (h j)) :
      Nat.card (T.neighborSet (.inr ⟨j, i⟩)) = 1 ↔ i.val + 1 = h j := by
    rw [leaf_iff_no_children T (.inl false) doubleRank doubleParent
      double_parent_decreases double_parent_description (by simp)]
    constructor
    · intro hn
      by_contra hi
      have hz : i.val + 1 < h j := by have := i.isLt; omega
      apply hn
      refine ⟨.inr ⟨j, ⟨i.val + 1, hz⟩⟩, by simp, ?_⟩
      simp [doubleParent]
    · intro hi
      rintro ⟨(a | ⟨k, t⟩), hv, he⟩
      · simp [doubleParent] at he
      by_cases ht : t.val = 0
      · simp [doubleParent, ht] at he
      have he' := Sum.inr.inj (show (Sum.inr ⟨k, ⟨t.val - 1, by omega⟩⟩ : DoubleV h) =
        Sum.inr ⟨j, i⟩ by simpa [doubleParent, ht] using he)
      have hkj : k = j := congrArg Sigma.fst he'
      subst k
      have hval : t.val - 1 = i.val := congrArg Fin.val (Sigma.mk.inj_iff.mp he').2.eq
      have htlt := t.isLt
      omega
  change Nat.card {v : DoubleV h // Nat.card (T.neighborSet v) = 1} = p
  let terminal (j : Fin p) : Fin (h j) := ⟨h j - 1, by have := hpos j; omega⟩
  let f (j : Fin p) : {v : DoubleV h // Nat.card (T.neighborSet v) = 1} :=
    ⟨.inr ⟨j, terminal j⟩, (hl j _).mpr (by dsimp [terminal]; have := hpos j; omega)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩), Nat.card_fin]
  · intro i j he
    exact congrArg Sigma.fst (Sum.inr.inj (congrArg Subtype.val he))
  · rintro ⟨(a | ⟨j, i⟩), hv⟩
    · exact (hc a hv).elim
    have hv' := (hl j i).mp hv
    have he : terminal j = i := Fin.ext (by dsimp [terminal]; omega)
    exact ⟨j, Subtype.ext (by simp [f, he])⟩

/-- A two-center tree of the prescribed order and leaf count has coefficient
`2 * (p - 2)` at degree `p`. -/
theorem exists_double_center {p n : ℕ} (hp : 4 ≤ p) (hn' : p + 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (U : SimpleGraph W),
      U.IsTree ∧ Fintype.card W = n ∧ leafCount U = p ∧
        coefficient U p = 2 * (p - 2) := by
  classical
  let i₀ : Fin p := ⟨0, by omega⟩
  let d : Fin p → ℕ := Function.update (fun _ => 1) i₀ (n - p - 1)
  have hdpos (j : Fin p) : 0 < d j := by
    by_cases hj : j = i₀
    · subst j; simp [d]; omega
    · simp [d, hj]
  have hdsum : (∑ j, d j) = n - 2 := by
    have hrest : ∀ j ∈ univ.erase i₀, d j = 1 := fun j hj => by
      simp [d, (mem_erase.mp hj).1]
    rw [← sum_erase_add univ d (mem_univ i₀), sum_const_nat hrest]
    simp [d, card_erase_of_mem, Fintype.card_fin]
    omega
  refine ⟨DoubleV d, inferInstance, doubleTree d, double_isTree d, ?_,
    double_leafCount hp d hdpos, double_coefficient_at_leaves hp hdpos⟩
  · simp [DoubleV, Fintype.card_sigma, hdsum]
    omega

end D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction
