/- GID: D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.CameronQuestion12; result=D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.cameron_question12_false; claim=D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.CameronQuestion12
   digest: An induced four-cycle refutes Cameron's Question 12 about cograph power graphs. -/

module

public import D5.S3.Combinatorics.Graph.Cographs.CographSeinsche
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Cameron's Question 12 on cograph power graphs

The four-cycle is a cograph. An induced four-cycle in a finite group's power graph
forces an induced four-vertex path, so the four-cycle answers Question 12 negatively.

Peter J. Cameron, *Graphs defined on groups*, arXiv:2102.11177v3, §8.1, Question 12.
-/

@[expose] public section

namespace Cameron

open SimpleGraph Subgroup

universe u v

/-- The undirected power graph on all elements of a group. -/
def powerGraph (G : Type u) [Group G] : SimpleGraph G where
  Adj a b := a ≠ b ∧ ((∃ n : ℤ, a ^ n = b) ∨ (∃ n : ℤ, b ^ n = a))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem powerGraph_adj_iff {G : Type u} [Group G] {a b : G} :
    (powerGraph G).Adj a b ↔ a ≠ b ∧ (zpowers a ≤ zpowers b ∨ zpowers b ≤ zpowers a) := by
  change (a ≠ b ∧ ((∃ n : ℤ, a ^ n = b) ∨ (∃ n : ℤ, b ^ n = a))) ↔ _
  simp only [zpowers_le, mem_zpowers_iff, or_comm]

private theorem powerGraph_adj_of_lt {G : Type u} [Group G] {a b : G}
    (h : zpowers a < zpowers b) : (powerGraph G).Adj a b :=
  powerGraph_adj_iff.mpr ⟨fun heq => h.ne (congrArg zpowers heq), .inl h.le⟩

/-- In a comparability four-cycle, the two pairs of opposite vertices alternate as
strict lower and upper elements. -/
private theorem cycle_alternates {A : Type*} [PartialOrder A] {a b c d : A}
    (hab : a ≤ b ∨ b ≤ a) (hbc : b ≤ c ∨ c ≤ b)
    (hcd : c ≤ d ∨ d ≤ c) (hda : d ≤ a ∨ a ≤ d)
    (hac : ¬ (a ≤ c ∨ c ≤ a)) (hbd : ¬ (b ≤ d ∨ d ≤ b)) :
    (a < b ∧ c < b ∧ c < d ∧ a < d) ∨ (b < a ∧ d < a ∧ d < c ∧ b < c) := by
  rcases hab with hab | hba
  · have hcb := hbc.resolve_left (fun h => hac (.inl (hab.trans h)))
    have hcd := hcd.resolve_right (fun h => hbd (.inr (h.trans hcb)))
    have had := hda.resolve_left (fun h => hbd (.inr (h.trans hab)))
    exact .inl ⟨lt_of_le_not_ge hab (fun h => hac (.inr (hcb.trans h))),
      lt_of_le_not_ge hcb (fun h => hac (.inl (hab.trans h))),
      lt_of_le_not_ge hcd (fun h => hbd (.inr (h.trans hcb))),
      lt_of_le_not_ge had (fun h => hbd (.inr (h.trans hab)))⟩
  · have had := hda.resolve_right (fun h => hbd (.inl (hba.trans h)))
    have hdc := hcd.resolve_left (fun h => hac (.inr (h.trans had)))
    have hbc := hbc.resolve_right (fun h => hac (.inr (h.trans hba)))
    exact .inr ⟨lt_of_le_not_ge hba (fun h => hbd (.inr (had.trans h))),
      lt_of_le_not_ge had (fun h => hbd (.inl (hba.trans h))),
      lt_of_le_not_ge hdc (fun h => hac (.inr (h.trans had))),
      lt_of_le_not_ge hbc (fun h => hac (.inr (h.trans hba)))⟩

section Group

variable {G : Type u} [Group G] [Finite G]

private theorem le_iff_card_dvd_in_cyclic {H L C : Subgroup G}
    (hH : H ≤ C) (hL : L ≤ C) [IsCyclic C] : H ≤ L ↔ Nat.card H ∣ Nat.card L := by
  have hCardH := Nat.card_congr (subgroupOfEquivOfLe hH).toEquiv
  have hCardL := Nat.card_congr (subgroupOfEquivOfLe hL).toEquiv
  rw [← hCardH, ← hCardL, ← IsCyclic.subgroup_le_iff_card_dvd]
  exact ⟨subgroupOf_mono C, fun h _ hx => h (show ⟨_, hH hx⟩ ∈ H.subgroupOf C from hx)⟩

private theorem exists_prime_factorization_lt {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : ¬ m ∣ n) : ∃ p, p.Prime ∧ n.factorization p < m.factorization p := by
  have h' : ¬ ∀ p, m.factorization p ≤ n.factorization p := by
    simpa only [← Finsupp.le_def, Nat.factorization_le_iff_dvd hm hn] using h
  obtain ⟨p, hp⟩ := not_forall.mp h'
  have hlt := lt_of_not_ge hp
  exact ⟨p, by
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_prime m hnp] at hlt
    exact (Nat.not_lt_zero _) hlt, hlt⟩

private theorem exists_distinct_prime_divisors {A B K : Subgroup G} [IsCyclic K]
    (hAK : A ≤ K) (hBK : B ≤ K) (hAB : ¬ (A ≤ B ∨ B ≤ A)) :
    ∃ r s, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r ∣ Nat.card K ∧ s ∣ Nat.card K := by
  have hA : Nat.card A ≠ 0 := Nat.card_pos.ne'
  have hB : Nat.card B ≠ 0 := Nat.card_pos.ne'
  obtain ⟨r, hr, hrlt⟩ := exists_prime_factorization_lt hA hB
    (fun h => hAB (.inl ((le_iff_card_dvd_in_cyclic hAK hBK).2 h)))
  obtain ⟨s, hs, hslt⟩ := exists_prime_factorization_lt hB hA
    (fun h => hAB (.inr ((le_iff_card_dvd_in_cyclic hBK hAK).2 h)))
  refine ⟨r, s, hr, hs, ?_, ?_, ?_⟩
  · rintro rfl
    exact lt_asymm hrlt hslt
  · exact (Nat.dvd_of_factorization_pos (Nat.zero_le _ |>.trans_lt hrlt).ne').trans
      (Subgroup.card_dvd_of_le hAK)
  · exact (Nat.dvd_of_factorization_pos (Nat.zero_le _ |>.trans_lt hslt).ne').trans
      (Subgroup.card_dvd_of_le hBK)

/-- Two incomparable cyclic subgroups above two incomparable common subgroups
give an induced path via a full primary subgroup and a subgroup of a different prime order. -/
private theorem induced_path_of_cyclic_subgroups (x y : G) {A B : Subgroup G}
    (hAX : A ≤ zpowers x) (hAY : A ≤ zpowers y)
    (hBX : B ≤ zpowers x) (hBY : B ≤ zpowers y)
    (hAB : ¬ (A ≤ B ∨ B ≤ A))
    (hXY : ¬ (zpowers x ≤ zpowers y ∨ zpowers y ≤ zpowers x)) :
    (pathGraph 4).IsIndContained (powerGraph G) := by
  let X := zpowers x
  let Y := zpowers y
  let K := X ⊓ Y
  have hKX : K ≤ X := inf_le_left
  have hKY : K ≤ Y := inf_le_right
  have : IsCyclic X := inferInstanceAs (IsCyclic (zpowers x))
  have : IsCyclic K := Subgroup.isCyclic_of_le hKX
  have hX : Nat.card X ≠ 0 := Nat.card_pos.ne'
  have hK : Nat.card K ≠ 0 := Nat.card_pos.ne'
  obtain ⟨p, hp, hpK⟩ := exists_prime_factorization_lt hX hK
    (fun h => hXY (.inl (((le_iff_card_dvd_in_cyclic (le_refl X) hKX).2 h).trans hKY)))
  obtain ⟨r, s, hr, hs, hrs, hrK, hsK⟩ :=
    exists_distinct_prime_divisors (le_inf hAX hAY : A ≤ K) (le_inf hBX hBY) hAB
  obtain ⟨q, hq, hqp, hqK⟩ : ∃ q, q.Prime ∧ q ≠ p ∧ q ∣ Nat.card K := by
    by_cases hrp : r = p
    · exact ⟨s, hs, fun hsp => hrs (hrp.trans hsp.symm), hsK⟩
    · exact ⟨r, hr, hrp, hrK⟩
  -- Choose generators of the full p-primary subgroup of X and an order-q subgroup of K.
  let pPart := p ^ (Nat.card X).factorization p
  have hpPartX : pPart ∣ Nat.card X := (hp.pow_dvd_iff_le_factorization hX).2 le_rfl
  have hpPartK : ¬ pPart ∣ Nat.card K :=
    fun h => (not_le_of_gt hpK) ((hp.pow_dvd_iff_le_factorization hK).1 h)
  obtain ⟨n, hk⟩ := (Subgroup.le_zpowers_iff x K).mp hKX
  let k := x ^ n
  have hkK : zpowers k = K := hk.symm
  have hxCard : orderOf x = Nat.card X := (Nat.card_zpowers x).symm
  have hkCard : orderOf k = Nat.card K := by rw [← hkK, Nat.card_zpowers]
  let a := x ^ (orderOf x / pPart)
  let c := k ^ (orderOf k / q)
  let P := zpowers a
  let Q := zpowers c
  have hPCard : Nat.card P = pPart :=
    (Nat.card_zpowers a).trans
      (orderOf_pow_orderOf_div (hxCard.symm ▸ hX) (hxCard.symm ▸ hpPartX))
  have hQCard : Nat.card Q = q :=
    (Nat.card_zpowers c).trans
      (orderOf_pow_orderOf_div (hkCard.symm ▸ hK) (hkCard.symm ▸ hqK))
  have hPX : P ≤ X := zpowers_le_of_mem (npow_mem_zpowers x _)
  have hQK : Q ≤ K := hkK ▸ zpowers_le_of_mem (npow_mem_zpowers k _)
  have hQX := hQK.trans hKX
  have hQY := hQK.trans hKY
  have hPK : ¬ P ≤ K := by
    intro h
    apply hpPartK
    rw [← hPCard]
    exact Subgroup.card_dvd_of_le h
  have hPY : ¬ P ≤ Y := fun h => hPK (le_inf hPX h)
  have hqP : ¬ q ∣ Nat.card P := by
    rw [hPCard]
    intro h
    exact hqp ((hp.dvd_iff_eq hq.ne_one).1 (hq.dvd_of_dvd_pow h)).symm
  have hQP : ¬ Q ≤ P := fun h => hqP (hQCard ▸ Subgroup.card_dvd_of_le h)
  have hPQ : ¬ P ≤ Q := fun h => hPK (h.trans hQK)
  have hXP : ¬ X ≤ P := fun h => hQP (hQX.trans h)
  have hXQ : ¬ X ≤ Q := fun h => hXY (.inl (h.trans hQY))
  have hYQ : ¬ Y ≤ Q := fun h => hXY (.inr (h.trans hQX))
  have hYP : ¬ Y ≤ P := fun h => hQP (hQY.trans h)
  -- The three strict inclusions and three incomparable pairs give the induced path.
  exact pathGraph_four_isIndContained_of_adj
    (powerGraph_adj_of_lt (lt_of_le_not_ge hPX hXP))
    (powerGraph_adj_of_lt (lt_of_le_not_ge hQX hXQ)).symm
    (powerGraph_adj_of_lt (lt_of_le_not_ge hQY hYQ))
    (fun h => (powerGraph_adj_iff.mp h).2.elim hPQ hQP)
    (fun h => (powerGraph_adj_iff.mp h).2.elim hPY hYP)
    (fun h => hXY (powerGraph_adj_iff.mp h).2)

/-- Every induced four-cycle in a finite group's power graph forces an induced four-vertex path. -/
theorem induced_path_of_induced_cycle (h : (cycleGraph 4).IsIndContained (powerGraph G)) :
    (pathGraph 4).IsIndContained (powerGraph G) := by
  obtain ⟨e⟩ := h
  have edge {i j : Fin 4} (hij : (cycleGraph 4).Adj i j) :
      zpowers (e i) ≤ zpowers (e j) ∨ zpowers (e j) ≤ zpowers (e i) :=
    (powerGraph_adj_iff.mp (e.map_adj_iff.mpr hij)).2
  have diagonal {i j : Fin 4} (hne : i ≠ j) (hij : ¬ (cycleGraph 4).Adj i j) :
      ¬ (zpowers (e i) ≤ zpowers (e j) ∨ zpowers (e j) ≤ zpowers (e i)) :=
    fun hcomp => hij (e.map_adj_iff.mp
      (powerGraph_adj_iff.mpr ⟨fun h => hne (e.injective h), hcomp⟩))
  have h02 := diagonal (i := 0) (j := 2) (by decide) (by decide)
  have h13 := diagonal (i := 1) (j := 3) (by decide) (by decide)
  rcases cycle_alternates (edge (i := 0) (j := 1) (by decide)) (edge (j := 2) (by decide))
      (edge (j := 3) (by decide)) (edge (j := 0) (by decide)) h02 h13 with
    ⟨h01, h21, h23, h03⟩ | ⟨h10, h30, h32, h12⟩
  · exact induced_path_of_cyclic_subgroups (e 1) (e 3) h01.le h03.le h21.le h23.le h02 h13
  · exact induced_path_of_cyclic_subgroups (e 0) (e 2) h10.le h12.le h30.le h32.le h13 h02

/-- A finite group with a cograph power graph excludes induced four-cycles. -/
private theorem not_induced_cycle_of_isP4Free (h : (powerGraph G).IsP4Free) :
    ¬ (cycleGraph 4).IsIndContained (powerGraph G) :=
  fun hc => h.not_pathGraph_four_isIndContained (induced_path_of_induced_cycle hc)

end Group

/-- The four-cycle is a cograph. -/
private theorem cycleGraph_four_isP4Free : (cycleGraph 4).IsP4Free := by
  unfold IsP4Free
  decide

/-- The universal induced-embedding assertion of Cameron's Question 12. -/
private def CameronQuestion12InUniverses : Prop :=
  ∀ (V : Type u) (Γ : SimpleGraph V), Γ.IsP4Free →
    ∃ (G : Type v) (_ : Group G) (_ : Finite G),
      (powerGraph G).IsP4Free ∧ Γ.IsIndContained (powerGraph G)

/-- The four-cycle refutes Cameron's Question 12 in every pair of universes. -/
private theorem cameron_question12_false_in_universes : ¬ CameronQuestion12InUniverses.{u, v} := by
  intro h
  let Γ := (cycleGraph 4).comap (ULift.down : ULift.{u} (Fin 4) → Fin 4)
  obtain ⟨G, groupG, finiteG, hG, ⟨e⟩⟩ :=
    h (ULift.{u} (Fin 4)) Γ (cycleGraph_four_isP4Free.comap ULift.down)
  apply not_induced_cycle_of_isP4Free hG
  refine ⟨⟨⟨fun i => e (ULift.up i), fun _ _ hEq => congrArg ULift.down (e.injective hEq)⟩, ?_⟩⟩
  exact e.map_adj_iff

/-- Cameron's embedding assertion on graph and group carriers in `Type 0`.
Every finite graph and group has a representative in this universe. -/
def CameronQuestion12 : Prop :=
  ∀ (V : Type) (Γ : SimpleGraph V), Γ.IsP4Free →
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      (powerGraph G).IsP4Free ∧ Γ.IsIndContained (powerGraph G)

/-- The four-cycle refutes Cameron's embedding assertion, already in `Type 0`. -/
theorem cameron_question12_false : ¬ CameronQuestion12 :=
  cameron_question12_false_in_universes.{0, 0}

end Cameron

-- The canonical utility header requires a single line.
set_option linter.style.longLine false
