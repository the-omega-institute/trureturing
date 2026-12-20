/- GID: D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CutComplex/FourSameMinimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exchange for disconnected four-sets with a common least vertex. -/

import D5.S3.Combinatorics.Graph.CutComplex.CutShelling
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Prod.Lex.Basic

/-!
# Same-minimum exchanges for disconnected four-sets

Within a least-vertex block, compare neighbor counts, then neighbor sets,
then the remaining vertices. When there is one neighbor, its nonneighbors
precede its neighbors in the last comparison.
For different neighbor subsets, a fresh tail vertex can replace a
neighbor. With an unchanged tail, the earlier set is one swap away.
-/

set_option autoImplicit false

namespace HexFour

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V)

/-- The first vertex in the symmetric difference belongs to the earlier set. -/
def FirstDifference {α : Type*} [LT α] (rank : V → α) (S T : Finset V) : Prop :=
  ∃ x ∈ S \ T, ∀ y ∈ T \ S, rank x < rank y

theorem FirstDifference.ne {α : Type*} [LT α] {rank : V → α} {S T : Finset V}
    (h : FirstDifference rank S T) : S ≠ T := by
  rintro rfl
  obtain ⟨x, hx, _⟩ := h
  simp at hx

theorem sdiff_insert_erase {T : Finset V} {x v : V} (hx : x ∉ T) :
    insert x (T.erase v) \ T = {x} := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | ⟨_, hy⟩, hn⟩
    · rfl
    · exact (hn hy).elim
  · rintro rfl
    exact ⟨Or.inl rfl, hx⟩

theorem firstDifference_insert_erase {α : Type*} [LT α]
    {rank : V → α} {T : Finset V} {x v : V}
    (hx : x ∉ T) (hlt : rank x < rank v) :
    FirstDifference rank (insert x (T.erase v)) T := by
  refine ⟨x, by rw [sdiff_insert_erase hx]; simp, ?_⟩
  intro y hy
  obtain ⟨hyT, hyU⟩ := Finset.mem_sdiff.mp hy
  have hyv : y = v := by
    by_contra hn
    exact hyU (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hn, hyT⟩))
  rwa [hyv]

theorem singleton_sdiff_of_card_inter {S T : Finset V}
    (hcard : S.card = T.card) (hne : S ≠ T)
    (hinter : S.card ≤ (S ∩ T).card + 1) :
    ∃ x ∈ S \ T, S \ T = {x} := by
  have hn : (S \ T).Nonempty := Finset.sdiff_nonempty.mpr
    (fun hsub => hne (Finset.eq_of_subset_of_card_le hsub hcard.ge))
  have hp := Finset.card_pos.mpr hn
  have hdiff : (S \ T).card = 1 := by
    have hsum := Finset.card_inter_add_card_sdiff S T
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
  exact ⟨x, by rw [hx]; simp, hx⟩

/-- The tail order in a one-neighbor block. -/
noncomputable def oneNeighborRank (b x : V) : ℕ ×ₗ V := by
  classical
  exact toLex (if G.Adj b x then 1 else 0, x)

/-- The two edge patterns connecting the two tail vertices to the sole neighbor. -/
def ForbiddenTailPair (b x y : V) : Prop :=
  (G.Adj b x ∧ G.Adj b y) ∨ (G.Adj x y ∧ (G.Adj b x ∨ G.Adj b y))

private theorem later_forbidden_partner_adj {b x y : V}
    (hxy : oneNeighborRank G b x < oneNeighborRank G b y)
    (hforbid : ForbiddenTailPair G b x y) : G.Adj b y := by
  classical
  by_contra hy
  have hx : G.Adj b x := by
    rcases hforbid with ⟨_, h⟩ | ⟨_, h | h⟩
    · exact (hy h).elim
    · exact h
    · exact (hy h).elim
  have hnot : ¬ (toLex (1, x) : ℕ ×ₗ V) < toLex (0, y) := by
    rw [Prod.Lex.toLex_lt_toLex]
    omega
  exact hnot (by simpa [oneNeighborRank, hx, hy] using hxy)

/-- An eligible pair has no forbidden edge pattern between its distinct entries. -/
def EligibleTail (b : V) (P : Finset V) : Prop :=
  ∀ ⦃x y⦄, x ∈ P → y ∈ P → x ≠ y → ¬ ForbiddenTailPair G b x y

/-- The one-neighbor tail exchange. Overlapping pairs use the earlier pair.
For disjoint pairs, both later partners cannot be forbidden. -/
theorem eligibleTail_exchange {b : V} {P Q : Finset V}
    (hP : P.card = 2) (hQ : Q.card = 2)
    (hPE : EligibleTail G b P) (hQE : EligibleTail G b Q)
    (hBefore : FirstDifference (oneNeighborRank G b) P Q) :
    ∃ R : Finset V, R.card = 2 ∧ R ⊆ P ∪ Q ∧ EligibleTail G b R ∧
      FirstDifference (oneNeighborRank G b) R Q ∧
      ∃ x ∈ P \ Q, R \ Q = {x} := by
  classical
  by_cases hinter : (P ∩ Q).Nonempty
  · have hcard := Finset.card_pos.mpr hinter
    obtain ⟨x, hx, hr⟩ :=
      singleton_sdiff_of_card_inter (hP.trans hQ.symm) hBefore.ne (by omega)
    exact ⟨P, hP, Finset.subset_union_left, hPE, hBefore, x, hx, hr⟩
  obtain ⟨x, hx, hsmall⟩ := hBefore
  obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp hQ
  have hnew {v : V} (hv : v ∈ ({y, z} : Finset V)) : v ∉ P := by
    intro hvP
    exact hinter ⟨v, Finset.mem_inter.mpr ⟨hvP, hv⟩⟩
  have hlater {v : V} (hv : v ∈ ({y, z} : Finset V)) :
      oneNeighborRank G b x < oneNeighborRank G b v :=
    hsmall v (Finset.mem_sdiff.mpr ⟨hv, hnew hv⟩)
  have hchoose : ∃ v ∈ ({y, z} : Finset V), ¬ ForbiddenTailPair G b x v := by
    by_cases hy : ForbiddenTailPair G b x y
    · refine ⟨z, by simp, ?_⟩
      intro hz
      exact hQE (by simp) (by simp) hyz
        (Or.inl ⟨later_forbidden_partner_adj G (hlater (by simp)) hy,
          later_forbidden_partner_adj G (hlater (by simp)) hz⟩)
    · exact ⟨y, by simp, hy⟩
  obtain ⟨v, hv, hvAllowed⟩ := hchoose
  obtain ⟨w, hw⟩ := Finset.nonempty_of_ne_empty (s := ({y, z} : Finset V).erase v) (by
    intro h
    have hcard := Finset.card_erase_add_one hv
    rw [h, Finset.card_empty, Finset.card_pair hyz] at hcard
    omega)
  obtain ⟨hwv, hwQ⟩ := Finset.mem_erase.mp hw
  have hQEq : ({y, z} : Finset V) = {w, v} :=
    (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hwQ, hv])
      (by rw [Finset.card_pair hyz, Finset.card_pair hwv])).symm
  have herase : ({y, z} : Finset V).erase w = {v} := by
    rw [hQEq]
    simp [hwv]
  have hxQ := (Finset.mem_sdiff.mp hx).2
  have hxP := (Finset.mem_sdiff.mp hx).1
  have hxv : x ≠ v := fun h => hxQ (h ▸ hv)
  refine ⟨{x, v}, Finset.card_pair hxv, ?_, ?_, ?_, x, hx, ?_⟩
  · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hxP,
      Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hv)⟩
  · intro a c ha hc hac
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
    · exact (hac rfl).elim
    · exact hvAllowed
    · rintro (⟨ha, hc⟩ | ⟨hac, ha | hc⟩)
      · exact hvAllowed (Or.inl ⟨hc, ha⟩)
      · exact hvAllowed (Or.inr ⟨hac.symm, Or.inr ha⟩)
      · exact hvAllowed (Or.inr ⟨hac.symm, Or.inl hc⟩)
    · exact (hac rfl).elim
  · simpa only [herase] using firstDifference_insert_erase hxQ (hlater hwQ)
  · simpa only [herase] using sdiff_insert_erase (v := w) hxQ

omit [LinearOrder V] in
theorem disconnected_of_separation {T : Finset V} {p : V → Prop}
    {a b : V} (ha : a ∈ T) (hb : b ∈ T) (hpa : p a) (hpb : ¬ p b)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, p x → ¬ p y → ¬ G.Adj x y) :
    ¬ (G.induce (↑T : Set V)).Connected := by
  classical
  intro hConn
  let H := G.induce (↑T : Set V)
  have stays {x y : (↑T : Set V)} (h : Relation.ReflTransGen H.Adj x y) :
      p x.val → p y.val := by
    induction h with
    | refl => exact id
    | @tail x y _ hxy ih =>
      intro hstart
      by_contra hy
      exact hsep x.val x.property y.val y.property (ih hstart) hy hxy
  exact hpb (stays ((SimpleGraph.reachable_iff_reflTransGen (G := H) ⟨a, ha⟩ ⟨b, hb⟩).mp
    (hConn ⟨a, ha⟩ ⟨b, hb⟩)) hpa)

omit [LinearOrder V] in
theorem disconnected_of_isolated {T : Finset V} {a b : V}
    (ha : a ∈ T) (hb : b ∈ T) (hba : b ≠ a)
    (hisolated : ∀ y ∈ T, ¬ G.Adj a y) :
    ¬ (G.induce (↑T : Set V)).Connected :=
  disconnected_of_separation G (p := (· = a)) ha hb rfl hba (by
    intro x _ y hy hx _
    subst x
    exact hisolated y hy)

omit [LinearOrder V] in
private theorem induced_edge {T : Finset V} {a b : V}
    (ha : a ∈ T) (hb : b ∈ T) (hab : G.Adj a b) :
    (G.induce (↑T : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  (show (G.induce (↑T : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab).reachable

private theorem connected_insert_insert_pair {u b x y : V}
    (h₁ : (G.induce (↑({u, b, x, y} : Finset V) : Set V)).Reachable
      ⟨u, by simp⟩ ⟨b, by simp⟩)
    (h₂ : (G.induce (↑({u, b, x, y} : Finset V) : Set V)).Reachable
      ⟨u, by simp⟩ ⟨x, by simp⟩)
    (h₃ : (G.induce (↑({u, b, x, y} : Finset V) : Set V)).Reachable
      ⟨u, by simp⟩ ⟨y, by simp⟩) :
    (G.induce (↑({u, b, x, y} : Finset V) : Set V)).Connected := by
  let root : (↑({u, b, x, y} : Finset V) : Set V) := ⟨u, by simp⟩
  have reach (v : (↑({u, b, x, y} : Finset V) : Set V)) :
      (G.induce (↑({u, b, x, y} : Finset V) : Set V)).Reachable root v := by
    rcases v with ⟨z, hz⟩
    change z ∈ ({u, b, x, y} : Finset V) at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact h₁
    · exact h₂
    · exact h₃
  exact { preconnected := fun a b => (reach a).symm.trans (reach b)
          nonempty := ⟨root⟩ }

/-- With one neighbor of the minimum, the forbidden patterns are exactly
the connected four-vertex configurations. -/
theorem connected_oneNeighbor_iff_forbidden {u b x y : V}
    (hub : G.Adj u b) (hxu : x ≠ u) (hyu : y ≠ u)
    (hux : ¬ G.Adj u x) (huy : ¬ G.Adj u y) :
    (G.induce (↑({u, b, x, y} : Finset V) : Set V)).Connected ↔
      ForbiddenTailPair G b x y := by
  classical
  constructor
  · intro hconn
    by_contra hforbid
    by_cases hxy : G.Adj x y
    · have hbx : ¬ G.Adj b x := fun h => hforbid (Or.inr ⟨hxy, Or.inl h⟩)
      have hby : ¬ G.Adj b y := fun h => hforbid (Or.inr ⟨hxy, Or.inr h⟩)
      apply disconnected_of_separation G (p := fun z => z = u ∨ z = b)
        (a := u) (b := x) (by simp) (by simp) (Or.inl rfl)
          (fun h => h.elim hxu (fun h => hux (h ▸ hub))) ?_ hconn
      intro a _ z hz ha hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (hn (Or.inl rfl)).elim
      · exact (hn (Or.inr rfl)).elim
      · rcases ha with rfl | rfl
        · exact hux
        · exact hbx
      · rcases ha with rfl | rfl
        · exact huy
        · exact hby
    · by_cases hbx : G.Adj b x
      · have hby : ¬ G.Adj b y := fun h => hforbid (Or.inl ⟨hbx, h⟩)
        apply disconnected_of_isolated G (a := y) (b := u)
          (by simp) (by simp) hyu.symm ?_ hconn
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact fun h => huy h.symm
        · exact fun h => hby h.symm
        · exact fun h => hxy h.symm
        · exact SimpleGraph.irrefl G
      · apply disconnected_of_isolated G (a := x) (b := u)
          (by simp) (by simp) hxu.symm ?_ hconn
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact fun h => hux h.symm
        · exact fun h => hbx h.symm
        · exact SimpleGraph.irrefl G
        · exact hxy
  · intro hforbid
    let T : Finset V := {u, b, x, y}
    have hu : u ∈ T := by simp [T]
    have hb : b ∈ T := by simp [T]
    have hx : x ∈ T := by simp [T]
    have hy : y ∈ T := by simp [T]
    have rb := induced_edge G hu hb hub
    rcases hforbid with ⟨hbx, hby⟩ | ⟨hxy, hbx | hby⟩
    · exact connected_insert_insert_pair G rb
        (rb.trans (induced_edge G hb hx hbx)) (rb.trans (induced_edge G hb hy hby))
    · have rx := rb.trans (induced_edge G hb hx hbx)
      exact connected_insert_insert_pair G rb rx (rx.trans (induced_edge G hx hy hxy))
    · have ry := rb.trans (induced_edge G hb hy hby)
      exact connected_insert_insert_pair G rb (ry.trans (induced_edge G hy hx hxy.symm)) ry

/-- The neighbors of the minimum in a deleted set. -/
noncomputable def minimumNeighbors (u : V) (T : Finset V) : Finset V := by
  classical
  exact T.filter (G.Adj u)

/-- The nonneighbors of the minimum, with the minimum removed. -/
noncomputable def minimumTail (u : V) (T : Finset V) : Finset V := by
  classical
  exact (T.erase u).filter (fun x => ¬ G.Adj u x)

omit [LinearOrder V] in
@[simp] theorem mem_minimumNeighbors {u x : V} {T : Finset V} :
    x ∈ minimumNeighbors G u T ↔ x ∈ T ∧ G.Adj u x := by
  classical
  simp [minimumNeighbors]

@[simp] theorem mem_minimumTail {u x : V} {T : Finset V} :
    x ∈ minimumTail G u T ↔ x ∈ T ∧ x ≠ u ∧ ¬ G.Adj u x := by
  classical
  simp only [minimumTail, Finset.mem_filter, Finset.mem_erase]
  tauto

theorem reconstruct {u : V} {T : Finset V} (hu : u ∈ T) :
    T = insert u (minimumNeighbors G u T ∪ minimumTail G u T) := by
  classical
  ext x
  by_cases hxu : x = u
  · simp [hxu, hu]
  · by_cases hux : G.Adj u x <;> simp [hxu, hux]

theorem card_neighbors_add_tail {u : V} {T : Finset V} (hu : u ∈ T) :
    (minimumNeighbors G u T).card + (minimumTail G u T).card + 1 = T.card := by
  classical
  have h : minimumNeighbors G u T = (T.erase u).filter (G.Adj u) := by
    ext x
    simp only [mem_minimumNeighbors, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hx, ha⟩ => ⟨⟨ha.ne.symm, hx⟩, ha⟩, fun ⟨⟨_, hx⟩, ha⟩ => ⟨hx, ha⟩⟩
  rw [h, minimumTail, Finset.card_filter_add_card_filter_not, Finset.card_erase_add_one hu]

theorem neighbor_count_le_two {u : V} {T : DisconnectedSet G 4} (hu : u ∈ T.val) :
    (minimumNeighbors G u T.val).card ≤ 2 := by
  classical
  by_contra! h
  have hsum := card_neighbors_add_tail G hu
  have hc := T.property.1
  have hzero : (minimumTail G u T.val).card = 0 := by omega
  have ht : minimumTail G u T.val = ∅ := Finset.card_eq_zero.mp hzero
  have root_adj {x : V} (hx : x ∈ T.val) (hxu : x ≠ u) : G.Adj u x := by
    by_contra hux
    have hm := (mem_minimumTail G).mpr ⟨hx, hxu, hux⟩
    simp [ht] at hm
  have hreaches (v : (↑T.val : Set V)) :
      (G.induce (↑T.val : Set V)).Reachable ⟨u, hu⟩ v := by
    rcases v with ⟨x, hx⟩
    by_cases hxu : x = u
    · subst x
      exact SimpleGraph.Reachable.refl _
    · exact induced_edge G hu hx (root_adj hx hxu)
  exact T.property.2 { preconnected := fun a b => (hreaches a).symm.trans (hreaches b)
                       nonempty := ⟨⟨u, hu⟩⟩ }

/-- Comparison of the tails within a fixed neighbor subset. -/
def TailBefore (C P Q : Finset V) : Prop :=
  (C.card ≠ 1 ∧ FirstDifference id P Q) ∨
    ∃ b, C = {b} ∧ FirstDifference (oneNeighborRank G b) P Q

/-- Compare four-sets within the block with minimum `u` by neighbor count,
neighbor set, and tail. -/
def SameMinimumBefore (u : V) (S T : Finset V) : Prop :=
  (minimumNeighbors G u S).card < (minimumNeighbors G u T).card ∨
  ((minimumNeighbors G u S).card = (minimumNeighbors G u T).card ∧
    FirstDifference id (minimumNeighbors G u S) (minimumNeighbors G u T)) ∨
  (minimumNeighbors G u S = minimumNeighbors G u T ∧
    TailBefore G (minimumNeighbors G u T) (minimumTail G u S) (minimumTail G u T))

/-- A witness in the same block whose new vertex comes from the earlier set.
Containment in the input union lets the lower bound on the minimum pass to it. -/
def SameMinimumExchange (u : V) (S T : DisconnectedSet G 4) : Prop :=
  ∃ U : DisconnectedSet G 4, u ∈ U.val ∧ U.val ⊆ S.val ∪ T.val ∧
    SameMinimumBefore G u U.val T.val ∧ ∃ x ∈ S.val \ T.val, U.val \ T.val = {x}

theorem neighbors_tail_of_insert_union {u : V} {C A : Finset V}
    (hc : ∀ b ∈ C, G.Adj u b) (ha : ∀ x ∈ A, x ≠ u ∧ ¬ G.Adj u x) :
    minimumNeighbors G u (insert u (C ∪ A)) = C ∧
      minimumTail G u (insert u (C ∪ A)) = A := by
  constructor <;> ext x
  · simp only [mem_minimumNeighbors, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hm | hm, hadj⟩
      · exact (hadj.ne rfl).elim
      · exact hm
      · exact ((ha x hm).2 hadj).elim
    · exact fun hx => ⟨Or.inr (Or.inl hx), hc x hx⟩
  · simp only [mem_minimumTail, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hm | hm, hne, hmiss⟩
      · exact (hne rfl).elim
      · exact (hmiss (hc x hm)).elim
      · exact hm
    · exact fun hx => ⟨Or.inr (Or.inr hx), ha x hx⟩

theorem card_insert_union {u : V} {C A : Finset V}
    (hc : ∀ b ∈ C, G.Adj u b) (ha : ∀ x ∈ A, x ≠ u ∧ ¬ G.Adj u x) :
    (insert u (C ∪ A)).card = C.card + A.card + 1 := by
  have h := card_neighbors_add_tail G (T := insert u (C ∪ A)) (Finset.mem_insert_self _ _)
  obtain ⟨hC, hA⟩ := neighbors_tail_of_insert_union G hc ha
  rwa [hC, hA, eq_comm] at h

theorem sdiff_eq_of_neighbors_eq {u : V} {S T : Finset V}
    (_huS : u ∈ S) (huT : u ∈ T) (hC : minimumNeighbors G u S = minimumNeighbors G u T) :
    S \ T = minimumTail G u S \ minimumTail G u T := by
  ext x
  simp only [Finset.mem_sdiff, mem_minimumTail]
  constructor
  · rintro ⟨hxS, hxT⟩
    have hne : x ≠ u := fun h => hxT (h ▸ huT)
    have hmiss : ¬ G.Adj u x := by
      intro hadj
      have hm := (mem_minimumNeighbors G).mpr ⟨hxS, hadj⟩
      rw [hC] at hm
      exact hxT ((mem_minimumNeighbors G).mp hm).1
    exact ⟨⟨hxS, hne, hmiss⟩, fun h => hxT h.1⟩
  · rintro ⟨⟨hxS, hne, hmiss⟩, hxT⟩
    exact ⟨hxS, fun h => hxT ⟨h, hne, hmiss⟩⟩

theorem eligible_of_one_neighbor {u b : V} {T : DisconnectedSet G 4}
    (hu : u ∈ T.val) (hC : minimumNeighbors G u T.val = {b}) :
    EligibleTail G b (minimumTail G u T.val) := by
  have hcard := card_neighbors_add_tail G hu
  rw [hC, Finset.card_singleton, T.property.1] at hcard
  have hb : G.Adj u b := (mem_minimumNeighbors G).mp (by rw [hC]; simp) |>.2
  intro x y hx hy hxy hforbid
  have hA : minimumTail G u T.val = {x, y} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)
      (by rw [Finset.card_pair hxy]; omega)).symm
  have hT : T.val = {u, b, x, y} := by
    rw [reconstruct G hu, hC, hA, Finset.singleton_union]
  have hxm := (mem_minimumTail G).mp hx
  have hym := (mem_minimumTail G).mp hy
  apply T.property.2
  rw [hT]
  exact (connected_oneNeighbor_iff_forbidden G hb hxm.2.1 hym.2.1 hxm.2.2 hym.2.2).mpr hforbid

/-- The same-minimum tail exchange preserves the neighbor set. -/
theorem exchange_same_neighbors_witness {u : V} {S T : DisconnectedSet G 4}
    (huS : u ∈ S.val) (huT : u ∈ T.val)
    (hC : minimumNeighbors G u S.val = minimumNeighbors G u T.val)
    (hbefore : TailBefore G (minimumNeighbors G u T.val)
      (minimumTail G u S.val) (minimumTail G u T.val)) :
    ∃ U : DisconnectedSet G 4, u ∈ U.val ∧ U.val ⊆ S.val ∪ T.val ∧
      minimumNeighbors G u U.val = minimumNeighbors G u T.val ∧
      SameMinimumBefore G u U.val T.val ∧ ∃ x ∈ S.val \ T.val, U.val \ T.val = {x} := by
  classical
  let C := minimumNeighbors G u T.val
  let P := minimumTail G u S.val
  let Q := minimumTail G u T.val
  have hsumS : C.card + P.card + 1 = 4 := by
    simpa only [C, P, hC, S.property.1] using card_neighbors_add_tail G huS
  have hsumT : C.card + Q.card + 1 = 4 := by
    simpa only [C, Q, T.property.1] using card_neighbors_add_tail G huT
  have hcount : C.card ≤ 2 := neighbor_count_le_two G huT
  have hST : S.val \ T.val = P \ Q := sdiff_eq_of_neighbors_eq G huS huT hC
  have p_mem {x : V} (hx : x ∈ P) : x ∈ S.val ∧ x ≠ u ∧ ¬ G.Adj u x :=
    (mem_minimumTail G).mp hx
  have q_mem {x : V} (hx : x ∈ Q) : x ∈ T.val ∧ x ≠ u ∧ ¬ G.Adj u x :=
    (mem_minimumTail G).mp hx
  rcases hbefore with ⟨hnotOne, hpq⟩ | ⟨b, hb, hpq⟩
  · change C.card ≠ 1 at hnotOne
    change FirstDifference id P Q at hpq
    by_cases hz : C.card = 0
    · obtain ⟨x, hx, hsmall⟩ := hpq
      have hqDiff : (Q \ P).Nonempty := Finset.sdiff_nonempty.mpr (fun h => by
        have heq : Q = P := Finset.eq_of_subset_of_card_le h (by omega)
        have hxP : x ∈ P := (Finset.mem_sdiff.mp hx).1
        exact (Finset.mem_sdiff.mp hx).2 (by rwa [heq]))
      obtain ⟨v, hv⟩ := hqDiff
      let R := insert x (Q.erase v)
      have hxQ := (Finset.mem_sdiff.mp hx).2
      have hvQ := (Finset.mem_sdiff.mp hv).1
      have hr : R.card = 3 := by
        change (insert x (Q.erase v)).card = 3
        rw [Finset.card_insert_of_notMem (fun h => hxQ (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hvQ]
        omega
      have hrMem {y : V} (hy : y ∈ R) :
          (y ∈ S.val ∪ T.val) ∧ y ≠ u ∧ ¬ G.Adj u y := by
        rcases Finset.mem_insert.mp hy with rfl | he
        · have hm := p_mem (Finset.mem_sdiff.mp hx).1
          exact ⟨Finset.mem_union_left _ hm.1, hm.2⟩
        · have hm := q_mem (Finset.mem_of_mem_erase he)
          exact ⟨Finset.mem_union_right _ hm.1, hm.2⟩
      have hn : u ∉ R := fun h => (hrMem h).2.1 rfl
      have hcEmpty : C = ∅ := Finset.card_eq_zero.mp hz
      let U : DisconnectedSet G 4 := ⟨insert u R,
        (by rw [Finset.card_insert_of_notMem hn, hr]),
        disconnected_of_isolated G (a := u) (b := x) (by simp) (by simp [R])
          (p_mem (Finset.mem_sdiff.mp hx).1).2.1 (by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hyR
            · exact SimpleGraph.irrefl G
            · exact (hrMem hyR).2.2)⟩
      have hparts := neighbors_tail_of_insert_union G (u := u) (C := ∅) (A := R)
        (by simp) (fun _ h => (hrMem h).2)
      rw [Finset.empty_union] at hparts
      have hUC : minimumNeighbors G u U.val = C := hparts.1.trans hcEmpty.symm
      have hUR : minimumTail G u U.val = R := hparts.2
      refine ⟨U, Finset.mem_insert_self _ _, ?_, hUC, Or.inr (Or.inr ⟨hUC, ?_⟩), x, ?_, ?_⟩
      · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ huT, fun _ hy => (hrMem hy).1⟩
      · rw [hUR]
        exact Or.inl ⟨hnotOne, firstDifference_insert_erase hxQ (hsmall v hv)⟩
      · rwa [hST]
      · rw [sdiff_eq_of_neighbors_eq G (Finset.mem_insert_self _ _) huT hUC, hUR]
        exact sdiff_insert_erase hxQ
    · have htail : P.card = 1 := by omega
      obtain ⟨x, hx, hdiff⟩ := singleton_sdiff_of_card_inter (S := P) (T := Q)
        (by omega) hpq.ne (by omega)
      exact ⟨S, huS, Finset.subset_union_left, hC,
        Or.inr (Or.inr ⟨hC, Or.inl ⟨hnotOne, hpq⟩⟩),
        x, by rwa [hST], hST.trans hdiff⟩
  · change C = {b} at hb
    change FirstDifference (oneNeighborRank G b) P Q at hpq
    have hcOne : C.card = 1 := by rw [hb, Finset.card_singleton]
    have heP : EligibleTail G b P := eligible_of_one_neighbor G huS (hC.trans hb)
    have heQ : EligibleTail G b Q := eligible_of_one_neighbor G huT hb
    obtain ⟨R, hr, hsub, hE, hRQ, x, hx, hdiff⟩ :=
      eligibleTail_exchange G (by omega) (by omega) heP heQ hpq
    have hrMem {y : V} (hy : y ∈ R) :
        (y ∈ S.val ∪ T.val) ∧ y ≠ u ∧ ¬ G.Adj u y := by
      rcases Finset.mem_union.mp (hsub hy) with hP | hQ
      · exact ⟨Finset.mem_union_left _ (p_mem hP).1, (p_mem hP).2⟩
      · exact ⟨Finset.mem_union_right _ (q_mem hQ).1, (q_mem hQ).2⟩
    have hbC : b ∈ C := by rw [hb]; simp
    have hbT := (mem_minimumNeighbors G).mp hbC
    let W := insert u ({b} ∪ R)
    have hW : W.card = 4 := by
      change (insert u ({b} ∪ R)).card = 4
      rw [card_insert_union G (by simpa using hbT.2) (fun _ h => (hrMem h).2),
        Finset.card_singleton, hr]
    have hdisc : ¬ (G.induce (↑W : Set V)).Connected := by
      obtain ⟨y, z, hyz, hR⟩ := Finset.card_eq_two.mp hr
      have hy : y ∈ R := by simp [hR]
      have hz : z ∈ R := by simp [hR]
      dsimp only [W]
      rw [hR, Finset.singleton_union]
      intro hconn
      exact hE hy hz hyz ((connected_oneNeighbor_iff_forbidden G hbT.2
        (hrMem hy).2.1 (hrMem hz).2.1 (hrMem hy).2.2 (hrMem hz).2.2).mp hconn)
    let U : DisconnectedSet G 4 := ⟨W, hW, hdisc⟩
    obtain ⟨hUC', hUR⟩ := neighbors_tail_of_insert_union G (u := u) (C := {b}) (A := R)
      (by simpa using hbT.2) (fun _ h => (hrMem h).2)
    have hUC : minimumNeighbors G u U.val = C := hUC'.trans hb.symm
    refine ⟨U, Finset.mem_insert_self _ _, ?_, hUC, Or.inr (Or.inr ⟨hUC, ?_⟩), x, ?_, ?_⟩
    · refine Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ huT, ?_⟩
      exact Finset.union_subset (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hbT.1))
        (fun _ h => (hrMem h).1)
    · rw [show minimumTail G u U.val = R from hUR]
      exact Or.inr ⟨b, hb, hRQ⟩
    · rwa [hST]
    · rw [sdiff_eq_of_neighbors_eq G (Finset.mem_insert_self _ _) huT hUC, hUR]
      exact hdiff

private theorem exchange_same_neighbors {u : V} {S T : DisconnectedSet G 4}
    (huS : u ∈ S.val) (huT : u ∈ T.val)
    (hC : minimumNeighbors G u S.val = minimumNeighbors G u T.val)
    (hbefore : TailBefore G (minimumNeighbors G u T.val)
      (minimumTail G u S.val) (minimumTail G u T.val)) :
    SameMinimumExchange G u S T := by
  obtain ⟨U, huU, hSub, _, hBefore, x, hx, hDiff⟩ :=
    exchange_same_neighbors_witness G huS huT hC hbefore
  exact ⟨U, huU, hSub, hBefore, x, hx, hDiff⟩

private theorem exchange_insert_tail {u x v : V} {S T : DisconnectedSet G 4}
    (huT : u ∈ T.val) (hx : x ∈ S.val \ T.val) (hux : ¬ G.Adj u x)
    (hv : v ∈ minimumNeighbors G u T.val)
    (hdisc : ¬ (G.induce (↑(insert x (T.val.erase v)) : Set V)).Connected) :
    SameMinimumExchange G u S T := by
  classical
  obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hvT, huv⟩ := (mem_minimumNeighbors G).mp hv
  let U : DisconnectedSet G 4 := ⟨insert x (T.val.erase v), by
    rw [Finset.card_insert_of_notMem (fun h => hxT (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hvT, T.property.1], hdisc⟩
  have hNeighbors : minimumNeighbors G u U.val = (minimumNeighbors G u T.val).erase v := by
    change minimumNeighbors G u (insert x (T.val.erase v)) = _
    simp [minimumNeighbors, Finset.filter_insert, Finset.filter_erase, hux]
  have hEarlier : SameMinimumBefore G u U.val T.val :=
    Or.inl (hNeighbors ▸ Finset.card_erase_lt_of_mem hv)
  refine ⟨U, by exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv.ne, huT⟩),
    ?_, hEarlier, x, hx, ?_⟩
  · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hxS,
      fun _ hy => Finset.mem_union_right _ (Finset.mem_of_mem_erase hy)⟩
  · change insert x (T.val.erase v) \ T.val = {x}
    rw [Finset.insert_sdiff_of_notMem _ hxT,
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset _ _)]
    simp

/-- When the later set has one neighbor of the minimum, a fresh tail vertex
can replace that neighbor and leave the minimum isolated. -/
private theorem exchange_one_neighbor_of_new_tail {u x : V} {S T : DisconnectedSet G 4}
    (huT : u ∈ T.val) (hOne : (minimumNeighbors G u T.val).card = 1)
    (hx : x ∈ minimumTail G u S.val \ minimumTail G u T.val) :
    SameMinimumExchange G u S T := by
  classical
  obtain ⟨v, hSingle⟩ := Finset.card_eq_one.mp hOne
  have hv : v ∈ minimumNeighbors G u T.val := by simp [hSingle]
  have ⟨hxS, hxu, hux⟩ := (mem_minimumTail G).mp (Finset.mem_sdiff.mp hx).1
  have hxT : x ∉ T.val := fun h => (Finset.mem_sdiff.mp hx).2
    ((mem_minimumTail G).mpr ⟨h, hxu, hux⟩)
  apply exchange_insert_tail G huT (Finset.mem_sdiff.mpr ⟨hxS, hxT⟩) hux hv
  let W := insert x (T.val.erase v)
  have huW : u ∈ W := Finset.mem_insert_of_mem (Finset.mem_erase.mpr
    ⟨((mem_minimumNeighbors G).mp hv).2.ne, huT⟩)
  let a : (↑W : Set V) := ⟨u, huW⟩
  let b : (↑W : Set V) := ⟨x, Finset.mem_insert_self _ _⟩
  intro hConn
  have hab : a ≠ b := fun h => hxu (congrArg Subtype.val h).symm
  obtain ⟨y, hy⟩ := (hConn a b).nonempty_neighborSet_left hab
  have huy : G.Adj u y.val := hy
  rcases Finset.mem_insert.mp y.property with hyx | hyErase
  · exact hux (hyx ▸ huy)
  · have hyN := (mem_minimumNeighbors G).mpr
      ⟨Finset.mem_of_mem_erase hyErase, huy⟩
    exact (Finset.mem_erase.mp hyErase).1 (by simpa [hSingle] using hyN)

theorem minimum_part_cards {u : V} {T : DisconnectedSet G 4} (hu : u ∈ T.val) :
    (minimumNeighbors G u T.val).card + (minimumTail G u T.val).card + 1 = 4 := by
  classical
  have hNeighbors : minimumNeighbors G u T.val = (T.val.erase u).filter (G.Adj u) := by
    ext x
    simp only [mem_minimumNeighbors, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hx, hadj⟩ => ⟨⟨hadj.ne.symm, hx⟩, hadj⟩,
      fun ⟨⟨_, hx⟩, hadj⟩ => ⟨hx, hadj⟩⟩
  rw [hNeighbors, minimumTail, Finset.card_filter_add_card_filter_not,
    Finset.card_erase_add_one hu, T.property.1]

theorem mixed_neighbor_count_le_two {u : V} {T : DisconnectedSet G 4}
    (hu : u ∈ T.val) : (minimumNeighbors G u T.val).card ≤ 2 := by
  classical
  by_contra! hMany
  have hCards := minimum_part_cards G hu
  have hEmpty : minimumTail G u T.val = ∅ := Finset.card_eq_zero.mp (by omega)
  apply T.property.2
  refine (G.induce (↑T.val : Set V)).connected_iff_exists_forall_reachable.mpr ⟨⟨u, hu⟩, ?_⟩
  rintro ⟨y, hy⟩
  by_cases hyu : y = u
  · subst y
    exact SimpleGraph.Reachable.refl _
  · have hadj : G.Adj u y := by
      by_contra hMiss
      have hyTail := (mem_minimumTail G).mpr ⟨hy, hyu, hMiss⟩
      simp [hEmpty] at hyTail
    exact (show (G.induce (↑T.val : Set V)).Adj ⟨u, hu⟩ ⟨y, hy⟩ from hadj).reachable

theorem tail_misses_two_neighbors {u b c y : V}
    (hub : G.Adj u b) (huc : G.Adj u c)
    (hdisc : ¬ (G.induce (↑({u, b, c, y} : Finset V) : Set V)).Connected) :
    ¬ G.Adj b y ∧ ¬ G.Adj c y := by
  let W : Finset V := {u, b, c, y}
  let H := G.induce (↑W : Set V)
  let u' : (↑W : Set V) := ⟨u, by simp [W]⟩
  let b' : (↑W : Set V) := ⟨b, by simp [W]⟩
  let c' : (↑W : Set V) := ⟨c, by simp [W]⟩
  let y' : (↑W : Set V) := ⟨y, by simp [W]⟩
  have hb : H.Reachable u' b' := (show H.Adj u' b' from hub).reachable
  have hc : H.Reachable u' c' := (show H.Adj u' c' from huc).reachable
  have connected (hy : H.Reachable u' y') : H.Connected := by
    refine H.connected_iff_exists_forall_reachable.mpr ⟨u', ?_⟩
    rintro ⟨z, hz⟩
    simp only [W, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hb
    · exact hc
    · exact hy
  exact ⟨fun h => hdisc (connected (hb.trans (show H.Adj b' y' from h).reachable)),
    fun h => hdisc (connected (hc.trans (show H.Adj c' y' from h).reachable))⟩

/-- The two-neighbor exchange needs only a local condition on the two
neighbors and the two tail vertices. -/
theorem swap_two_neighbors_of_local {u x : V} {S T : DisconnectedSet G 4}
    (huT : u ∈ T.val) (hTwo : (minimumNeighbors G u T.val).card = 2)
    (hx : x ∈ minimumTail G u S.val \ minimumTail G u T.val)
    (hLocal : ∀ b c y, b ∈ minimumNeighbors G u T.val →
      c ∈ minimumNeighbors G u T.val → b ≠ c → y ∈ minimumTail G u T.val →
      ¬ (G.Adj b x ∧ G.Adj c x ∧ G.Adj x y)) :
    ∃ v ∈ minimumNeighbors G u T.val,
      ¬ (G.induce (↑(insert x (T.val.erase v)) : Set V)).Connected := by
  classical
  obtain ⟨b, c, hbc, hPair⟩ := Finset.card_eq_two.mp hTwo
  have hb : b ∈ minimumNeighbors G u T.val := by simp [hPair]
  have hc : c ∈ minimumNeighbors G u T.val := by simp [hPair]
  obtain ⟨_, hub⟩ := (mem_minimumNeighbors G).mp hb
  obtain ⟨_, huc⟩ := (mem_minimumNeighbors G).mp hc
  have hCards := minimum_part_cards G huT
  obtain ⟨y, hTail⟩ := Finset.card_eq_one.mp
    (show (minimumTail G u T.val).card = 1 by omega)
  have hy : y ∈ minimumTail G u T.val := by simp [hTail]
  obtain ⟨_, hyu, huy⟩ := (mem_minimumTail G).mp hy
  obtain ⟨_, hxu, hux⟩ := (mem_minimumTail G).mp (Finset.mem_sdiff.mp hx).1
  have hby : b ≠ y := fun h => huy (h ▸ hub)
  have hcy : c ≠ y := fun h => huy (h ▸ huc)
  have hShape : T.val = {u, b, c, y} := by
    rw [reconstruct G huT, hPair, hTail]
    ext z
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, or_assoc]
  have ⟨hMissB, hMissC⟩ := tail_misses_two_neighbors G hub huc (hShape ▸ T.property.2)
  have replace {drop keep : V} (hdrop : drop ∈ minimumNeighbors G u T.val)
      (hkeep : G.Adj u keep) (hdropKeep : drop ≠ keep) (hdropY : drop ≠ y)
      (hSet : T.val = {u, drop, keep, y})
      (hMiss : ¬ (G.Adj keep x ∧ G.Adj x y)) (hMissY : ¬ G.Adj keep y) :
      ¬ (G.induce (↑(insert x (T.val.erase drop)) : Set V)).Connected := by
    have huDrop := (mem_minimumNeighbors G).mp hdrop |>.2.ne
    have hErase : T.val.erase drop = {u, keep, y} := by
      rw [hSet, Finset.erase_insert_of_ne huDrop, Finset.erase_insert (by simp [hdropKeep, hdropY])]
    rw [hErase, Finset.insert_comm x u, Finset.insert_comm x keep]
    intro hConn
    have hForbidden := (connected_oneNeighbor_iff_forbidden G hkeep hxu hyu hux huy).mp hConn
    rcases hForbidden with ⟨_, h⟩ | ⟨hxy, h | h⟩
    · exact hMissY h
    · exact hMiss ⟨h, hxy⟩
    · exact hMissY h
  by_cases hbx : G.Adj b x
  · exact ⟨b, hb, replace hb huc hbc hby hShape
        (fun h => hLocal b c y hb hc hbc hy ⟨hbx, h⟩) hMissC⟩
  · exact ⟨c, hc, replace hc hub hbc.symm hcy
        (hShape.trans (by rw [Finset.insert_comm b c])) (fun h => hbx h.1) hMissB⟩

/-- When the later set has two neighbors of the minimum, the absence of
four-cycles lets a fresh tail vertex replace a neighbor while preserving
disconnectedness. -/
private theorem exchange_two_neighbors_of_new_tail {u x : V} {S T : DisconnectedSet G 4}
    (huT : u ∈ T.val) (hTwo : (minimumNeighbors G u T.val).card = 2)
    (hx : x ∈ minimumTail G u S.val \ minimumTail G u T.val) (hNoFour : NoFourCycle G) :
    SameMinimumExchange G u S T := by
  obtain ⟨hxS, hxu, hux⟩ := (mem_minimumTail G).mp (Finset.mem_sdiff.mp hx).1
  have hxT : x ∉ T.val := fun h => (Finset.mem_sdiff.mp hx).2
    ((mem_minimumTail G).mpr ⟨h, hxu, hux⟩)
  obtain ⟨v, hv, hdisc⟩ := swap_two_neighbors_of_local G huT hTwo hx (by
    intro b c y hb hc hbc _ h
    exact hNoFour hxu.symm hbc ((mem_minimumNeighbors G).mp hb).2 h.1.symm
      ((mem_minimumNeighbors G).mp hc).2 h.2.1.symm)
  exact exchange_insert_tail G huT (Finset.mem_sdiff.mpr ⟨hxS, hxT⟩) hux hv hdisc

private theorem exchange_of_same_tail {u : V} {S T : DisconnectedSet G 4}
    [Fintype (G.neighborSet u)] (huS : u ∈ S.val) (huT : u ∈ T.val)
    (hTail : minimumTail G u S.val = minimumTail G u T.val)
    (hBefore : FirstDifference id (minimumNeighbors G u S.val) (minimumNeighbors G u T.val))
    (hDegree : G.degree u ≤ 3) : SameMinimumExchange G u S T := by
  classical
  let C := minimumNeighbors G u S.val
  let D := minimumNeighbors G u T.val
  have hSumS := minimum_part_cards G huS
  have hSumT := minimum_part_cards G huT
  rw [hTail] at hSumS
  have hCount : C.card = D.card := by dsimp [C, D]; omega
  have hEarlier : SameMinimumBefore G u S.val T.val := Or.inr (Or.inl ⟨hCount, hBefore⟩)
  have hUnion : C ∪ D ⊆ G.neighborFinset u := by
    intro z hz
    apply (G.mem_neighborFinset u z).mpr
    rcases Finset.mem_union.mp hz with hz | hz
    · exact ((mem_minimumNeighbors G).mp hz).2
    · exact ((mem_minimumNeighbors G).mp hz).2
  have hUnionDegree : (C ∪ D).card ≤ 3 := by
    have h := Finset.card_le_card hUnion
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h
    exact h.trans hDegree
  have hUnionCards := Finset.card_union_le C D
  have hInter := Finset.card_inter_add_card_union C D
  have hDiff := Finset.card_inter_add_card_sdiff C D
  obtain ⟨x, hx, _⟩ := hBefore
  have hPos : 0 < (C \ D).card := Finset.card_pos.mpr ⟨x, hx⟩
  have hOne : (C \ D).card = 1 := by
    by_cases hSmall : D.card ≤ 1 <;> omega
  have hSingle : C \ D = {x} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
      (by rw [hOne, Finset.card_singleton])).symm
  have hDifference : S.val \ T.val = C \ D := by
    ext z
    simp only [C, D, Finset.mem_sdiff, mem_minimumNeighbors]
    constructor
    · rintro ⟨hzS, hzT⟩
      have hzu : z ≠ u := fun h => hzT (h ▸ huT)
      have huz : G.Adj u z := by
        by_contra hMiss
        have hzTail := (mem_minimumTail G).mpr ⟨hzS, hzu, hMiss⟩
        rw [hTail] at hzTail
        exact hzT ((mem_minimumTail G).mp hzTail).1
      exact ⟨⟨hzS, huz⟩, fun h => hzT h.1⟩
    · rintro ⟨⟨hzS, huz⟩, hzD⟩
      exact ⟨hzS, fun hzT => hzD ⟨hzT, huz⟩⟩
  exact ⟨S, huS, Finset.subset_union_left, hEarlier, x, by rwa [hDifference],
    hDifference.trans hSingle⟩

/-- All exchanges with different neighbor subsets of the common minimum. -/
private theorem exchange_mixed_neighbors {u : V} {S T : DisconnectedSet G 4}
    [Fintype (G.neighborSet u)] (huS : u ∈ S.val) (huT : u ∈ T.val)
    (hDifferent : minimumNeighbors G u S.val ≠ minimumNeighbors G u T.val)
    (hBefore : SameMinimumBefore G u S.val T.val)
    (hDegree : G.degree u ≤ 3) (hNoFour : NoFourCycle G) :
    SameMinimumExchange G u S T := by
  classical
  let C := minimumNeighbors G u S.val
  let D := minimumNeighbors G u T.val
  let P := minimumTail G u S.val
  let Q := minimumTail G u T.val
  have hOrdered : C.card < D.card ∨ C.card = D.card ∧ FirstDifference id C D :=
    hBefore.elim Or.inl (fun h => Or.inr (h.resolve_right (fun heq => hDifferent heq.1)))
  have hCount : C.card ≤ D.card :=
    hOrdered.elim Nat.le_of_lt (fun h => h.1.le)
  have hSumS : C.card + P.card + 1 = 4 := minimum_part_cards G huS
  have hSumT : D.card + Q.card + 1 = 4 := minimum_part_cards G huT
  by_cases hSub : P ⊆ Q
  · have hTail : P = Q := by
      exact Finset.eq_of_subset_of_card_le hSub (by omega)
    have hFirst : FirstDifference id C D :=
      (hOrdered.resolve_left (fun h => by rw [hTail] at hSumS; omega)).2
    exact exchange_of_same_tail G huS huT hTail hFirst hDegree
  · obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr hSub
    have hMax : D.card ≤ 2 := mixed_neighbor_count_le_two G huT
    have hPos : 0 < D.card := by
      by_contra! hZero
      have hEmptyC : C = ∅ := Finset.card_eq_zero.mp (by omega)
      have hEmptyD : D = ∅ := Finset.card_eq_zero.mp (by omega)
      exact hDifferent (hEmptyC.trans hEmptyD.symm)
    by_cases hOne : D.card = 1
    · exact exchange_one_neighbor_of_new_tail G huT hOne hx
    · exact exchange_two_neighbors_of_new_tail G huT (by omega : D.card = 2) hx hNoFour

/-- All exchanges within a common minimum block in the four-set order. -/
theorem exchange_same_minimum {u : V} {S T : DisconnectedSet G 4}
    [Fintype (G.neighborSet u)] (huS : u ∈ S.val) (huT : u ∈ T.val)
    (hBefore : SameMinimumBefore G u S.val T.val)
    (hDegree : G.degree u ≤ 3) (hNoFour : NoFourCycle G) :
    SameMinimumExchange G u S T := by
  classical
  by_cases hEqual : minimumNeighbors G u S.val = minimumNeighbors G u T.val
  · rcases hBefore with hLt | ⟨_, x, hx, _⟩ | ⟨_, hTail⟩
    · rw [hEqual] at hLt
      exact (lt_irrefl _ hLt).elim
    · rw [hEqual, Finset.sdiff_self] at hx
      exact (Finset.notMem_empty x hx).elim
    · exact exchange_same_neighbors G huS huT hEqual hTail
  · exact exchange_mixed_neighbors G huS huT hEqual hBefore hDegree hNoFour

end HexFour
