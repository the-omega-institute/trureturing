/- GID: D5/S3/Combinatorics/CleanHandshake/CubicRepair
   generality: G
   mirror-B: D5/B/S3/Combinatorics/CleanHandshake/CubicRepair
   mirror-E: none(waiver:no-independent-evidence-module)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Matching]
   utility: none
   digest: A finite clean schedule from a bisection and a chosen crossing matching. -/

import D5.S3.Combinatorics.CleanHandshake.Model
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Sort
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Lean.Elab.Tactic.Omega

/-! The finite repair bound for clean handshakes in the model of Byrne, Sherwood and Wilmarth. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.CleanHandshake

open SimpleGraph

universe u
variable {P : Type u} {G : SimpleGraph P} [Fintype G.edgeSet]

/-- The costs of clean schedules, counting distinct physical gloves actually used. -/
def gloveCosts (G : SimpleGraph P) [Fintype G.edgeSet] : Set ℕ :=
  {k | ∃ (A : Type u) (S : Schedule G A), Nonempty S.CleanTrace ∧ S.cost = k}

/-- The least cost of a clean handshake schedule. -/
noncomputable def gloveNumber (G : SimpleGraph P) [Fintype G.edgeSet] : ℕ :=
  sInf (gloveCosts G)

/-- Whether an unordered pair crosses the cut between `X` and its complement. -/
def Crosses (X : Set P) : Sym2 P → Prop :=
  Sym2.lift ⟨fun x y => ¬ (x ∈ X ↔ y ∈ X), fun _ _ => propext (not_congr Iff.comm)⟩

/-- The edges of the original graph that cross the cut and lie outside the matching. -/
noncomputable def repairEdges (G : SimpleGraph P) [Fintype G.edgeSet]
    (X : Set P) (M : G.Subgraph) : Finset (Sym2 P) := by
  classical
  exact G.edgeFinset.filter (fun e => Crosses X e ∧ e ∉ M.edgeSet)

private theorem mem_repairEdges {X : Set P} {M : G.Subgraph} {e : Sym2 P} :
    e ∈ repairEdges G X M ↔ e ∈ G.edgeSet ∧ Crosses X e ∧ e ∉ M.edgeSet := by
  classical
  simp [repairEdges]

private theorem exists_oriented (X : Set P) (e : Sym2 P) :
    ∃ xy : P × P, s(xy.1, xy.2) = e ∧ (xy.2 ∈ X → xy.1 ∈ X) := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    by_cases hx : x ∈ X
    · exact ⟨(x, y), rfl, fun _ => hx⟩
    by_cases hy : y ∈ X
    · exact ⟨(y, x), Sym2.eq_swap, fun _ => hy⟩
    · exact ⟨(x, y), rfl, fun h => (hy h).elim⟩

private noncomputable def endpoints (X : Set P) (e : Sym2 P) : P × P :=
  (exists_oriented X e).choose

private theorem endpoints_edge (X : Set P) (e : Sym2 P) :
    s((endpoints X e).1, (endpoints X e).2) = e :=
  (exists_oriented X e).choose_spec.1

private theorem endpoints_cross (X : Set P) {e : Sym2 P} (h : Crosses X e) :
    (endpoints X e).1 ∈ X ∧ (endpoints X e).2 ∉ X := by
  have ho := (exists_oriented X e).choose_spec.2
  rw [← endpoints_edge X e] at h
  change ¬ ((endpoints X e).1 ∈ X ↔ (endpoints X e).2 ∈ X) at h
  by_cases hx : (endpoints X e).1 ∈ X
  · exact ⟨hx, fun hy => h ⟨fun _ => hy, ho⟩⟩
  · exact (h ⟨fun hp => (hx hp).elim, ho⟩).elim

private theorem exists_pairing {X : Set P} [Fintype X] [Fintype (↥Xᶜ : Type u)]
    (M : G.Subgraph) (balance : Fintype.card X = Fintype.card (↥Xᶜ : Type u))
    (matching : M.IsMatching) (crossing : ∀ e ∈ M.edgeSet, Crosses X e) :
    ∃ E : X ≃ (↥Xᶜ : Type u),
      ∀ (x : X) (y : (↥Xᶜ : Type u)), M.Adj x y → E x = y := by
  classical
  let left (e : M.edgeSet) : X := ⟨(endpoints X e).1, (endpoints_cross X (crossing e e.2)).1⟩
  let right (e : M.edgeSet) : (↥Xᶜ : Type u) :=
    ⟨(endpoints X e).2, (endpoints_cross X (crossing e e.2)).2⟩
  have he (e : M.edgeSet) : s((left e : P), (right e : P)) = e.val := endpoints_edge _ _
  have ha (e : M.edgeSet) : M.Adj (left e) (right e) := by
    change s((left e : P), (right e : P)) ∈ M.edgeSet
    exact he e ▸ e.2
  have hl : Function.Injective left := by
    intro e f h
    have hr := matching.eq_of_adj_left (ha e) (h.symm ▸ ha f)
    apply Subtype.ext
    rw [← he e, ← he f, h, hr]
  have hr : Function.Injective right := by
    intro e f h
    have hl := matching.eq_of_adj_right (ha e) (h.symm ▸ ha f)
    apply Subtype.ext
    rw [← he e, ← he f, h, hl]
  let : Finite M.edgeSet := Finite.of_injective
    (fun e : M.edgeSet => (⟨e.val, M.edgeSet_subset e.2⟩ : G.edgeSet))
    (fun _ _ h => Subtype.ext (congrArg (fun e : G.edgeSet => e.val) h))
  let E₀ : X ≃ (↥Xᶜ : Type u) := (Fintype.card_eq.mp balance).some
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (E₀ ∘ left) right
    (E₀.injective.comp hl) hr
  refine ⟨E₀.trans σ, ?_⟩
  intro x y hxy
  let e : M.edgeSet := ⟨s((x : P), (y : P)), hxy⟩
  have hends : s((left e : P), (right e : P)) = s((x : P), (y : P)) := he e
  rcases Sym2.eq_iff.mp hends with ⟨hx, hy⟩ | ⟨hx, _⟩
  · rw [← Subtype.ext hx, ← Subtype.ext hy]
    exact hσ e
  · exact (y.2 (hx ▸ (left e).2)).elim

namespace Construction

variable {L R : Type u}

/-- Within-half handshakes, matched crossings and fresh-glove repair handshakes. -/
private inductive Action (P L R : Type u)
  | inside (side : Bool) (a b : L) (distinct : a ≠ b)
  | matched (a : L)
  | repair (g : R) (x y : P)

private def Action.phase : Action P L R → ℕ
  | .inside false .. => 0
  | .matched _ => 1
  | .inside true .. => 2
  | .repair .. => 3

private def Action.freshKey : Action P L R → Option R
  | .repair g _ _ => some g
  | _ => none

private def player (left right : L → P) (g : L) (side : Bool) : P :=
  if side then right g else left g

private def Action.move (left right : L → P) : Action P L R → Move P (L ⊕ R)
  | .inside side a b h =>
    .two (player left right a side) (player left right b side)
      (.inl a, side) (.inl b, side) (fun he => h (Sum.inl.inj (congrArg Prod.fst he)))
  | .matched a => .one (left a) (right a) (.inl a, false)
  | .repair g x y => .one x y (.inr g, false)

private noncomputable def Action.update (left right : L → P) (a : Action P L R)
    (before : Side (L ⊕ R) → Set P) (s : Side (L ⊕ R)) : Set P := by
  classical
  exact match a, s with
  | .inside side x y _, (.inl g, t) =>
    if g = x ∨ g = y then
      if t = side then before s ∪ {player left right g t}
      else before (.inl x, t) ∪ before (.inl y, t)
    else before s
  | .matched x, (.inl g, t) =>
    if g = x then before s ∪ {player left right g t} else before s
  | .repair g x y, (.inr h, t) =>
    if h = g then before s ∪ {if t then y else x} else before s
  | _, _ => before s

private theorem Action.transition (left right : L → P) (a : Action P L R)
    (before : Side (L ⊕ R) → Set P) :
    (a.move left right).Transition before (a.update left right before) := by
  classical
  cases a with
  | inside side x y h =>
    simp only [Action.move, Move.Transition]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [Action.update]
    · simp [Action.update]
    · cases side <;> simp [flip, Action.update]
    · cases side <;> simp [flip, Action.update]
    · rintro ⟨g, t⟩ ha hb hfa hfb
      cases g with
      | inl g => cases side <;> cases t <;> simp_all [flip, Action.update]
      | inr g => simp [Action.update]
  | matched x =>
    simp only [Action.move, Move.Transition]
    refine ⟨by simp [Action.update, player], by simp [Action.update, player, flip], ?_⟩
    rintro ⟨g, t⟩ ha hb
    cases g with
    | inl g => cases t <;> simp_all [flip, Action.update]
    | inr g => simp [Action.update]
  | repair g x y =>
    simp only [Action.move, Move.Transition]
    refine ⟨by simp [Action.update], by simp [Action.update, flip], ?_⟩
    rintro ⟨h, t⟩ ha hb
    cases h with
    | inl h => simp [Action.update]
    | inr h => cases t <;> simp_all [flip, Action.update]

-- Until the matched crossings, the second sides remain empty. The first sides
-- can acquire other labels only during the second-half handshakes.
private def Safe (left right : L → P) (phase : ℕ)
    (before : Side (L ⊕ R) → Set P) : Prop :=
  (∀ g, phase < 2 → before (.inl g, false) ⊆ {left g}) ∧
  (∀ g, before (.inl g, true) ⊆ {right g}) ∧
  (∀ g, phase = 0 → before (.inl g, true) = ∅)

private theorem Action.safe_update {left right : L → P} {a : Action P L R}
    {before : Side (L ⊕ R) → Set P} {phase : ℕ}
    (hphase : a.phase ≤ phase) (h : Safe left right a.phase before) :
    Safe left right phase (a.update left right before) := by
  classical
  rcases h with ⟨hleft, hright, hempty⟩
  cases a with
  | inside side x y hxy =>
    cases side
    · have empty (g : L) : before (.inl g, true) = ∅ := hempty g rfl
      refine ⟨fun g _ => ?_, fun g => ?_, fun g _ => ?_⟩
      · by_cases hg : g = x ∨ g = y
        · simpa [Action.update, hg, player] using hleft g (Nat.zero_lt_succ 1)
        · simpa [Action.update, hg] using hleft g (Nat.zero_lt_succ 1)
      · simp [Action.update, empty]
      · simp [Action.update, empty]
    · refine ⟨fun g hk => ?_, fun g => ?_, fun g hk => ?_⟩
      · exact (by change 2 ≤ phase at hphase; omega : False).elim
      · by_cases hg : g = x ∨ g = y <;>
          simpa [Action.update, hg, player] using hright g
      · exact (by change 2 ≤ phase at hphase; omega : False).elim
  | matched x =>
    refine ⟨fun g _ => ?_, fun g => ?_, fun g hk => ?_⟩
    · by_cases hg : g = x <;>
        simpa [Action.update, hg, player] using hleft g (Nat.lt_succ_self 1)
    · by_cases hg : g = x <;>
        simpa [Action.update, hg, player] using hright g
    · exact (by change 1 ≤ phase at hphase; omega : False).elim
  | repair g x y =>
    refine ⟨fun a hk => ?_, fun a => ?_, fun a hk => ?_⟩
    · exact (by change 3 ≤ phase at hphase; omega : False).elim
    · simpa [Action.update] using hright a
    · exact (by change 3 ≤ phase at hphase; omega : False).elim

private theorem Action.fresh_update {left right : L → P} {a : Action P L R}
    {before : Side (L ⊕ R) → Set P} {g : R} (t : Bool) (h : a.freshKey ≠ some g) :
    a.update left right before (.inr g, t) = before (.inr g, t) := by
  classical
  cases a with
  | inside side x y hxy => rfl
  | matched x => rfl
  | repair f x y =>
    have hgf : g ≠ f := fun he => h (he ▸ rfl)
    simp [Action.update, hgf]

private def labels {n : ℕ} (left right : L → P) (actions : Fin n → Action P L R) :
    Fin (n + 1) → Side (L ⊕ R) → Set P :=
  Fin.induction (fun _ => ∅) (fun i before => (actions i).update left right before)

private theorem labels_safe {n : ℕ} (left right : L → P) (actions : Fin n → Action P L R)
    (ordered : Monotone fun i => (actions i).phase)
    (t : Fin (n + 1)) (phase : ℕ)
    (bound : ∀ j : Fin n, j.val < t.val → (actions j).phase ≤ phase) :
    Safe left right phase (labels left right actions t) := by
  induction t using Fin.induction generalizing phase with
  | zero => exact ⟨by simp [labels], by simp [labels], by simp [labels]⟩
  | succ i ih =>
    change Safe left right phase ((actions i).update left right (labels left right actions i.castSucc))
    apply Action.safe_update (bound i (Nat.lt_succ_self _))
    exact ih _ (fun j hj => ordered (Nat.le_of_lt hj))

private theorem labels_fresh {n : ℕ} (left right : L → P) (actions : Fin n → Action P L R)
    (t : Fin (n + 1)) (g : R) (side : Bool)
    (unused : ∀ j : Fin n, j.val < t.val → (actions j).freshKey ≠ some g) :
    labels left right actions t (.inr g, side) = ∅ := by
  induction t using Fin.induction with
  | zero => rfl
  | succ i ih =>
    change (actions i).update left right (labels left right actions i.castSucc) (.inr g, side) = ∅
    rw [Action.fresh_update side (unused i (Nat.lt_succ_self _))]
    exact ih (fun j hj => unused j (Nat.lt_succ_of_lt hj))

private theorem actions_clean {n : ℕ} (left right : L → P) (actions : Fin n → Action P L R)
    (ordered : Monotone fun i => (actions i).phase)
    (fresh : ∀ (i j : Fin n) (g : R),
      (actions i).freshKey = some g → (actions j).freshKey = some g → i = j)
    (i : Fin n) :
    ((actions i).move left right).Clean (labels left right actions i.castSucc) := by
  have hs := labels_safe left right actions ordered i.castSucc (actions i).phase
    (fun j hj => ordered (Nat.le_of_lt hj))
  cases he : actions i with
  | inside side a b hab =>
    rw [he] at hs
    intro s p ht
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases side
    · exact hs.1 a (Nat.zero_lt_succ 1)
    · exact hs.2.1 a
    · exact hs.1 b (Nat.zero_lt_succ 1)
    · exact hs.2.1 b
  | matched a =>
    rw [he] at hs
    intro s p ht
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs.1 a (Nat.lt_succ_self 1)
    · exact hs.2.1 a
  | repair g x y =>
    have hempty (t : Bool) : labels left right actions i.castSucc (.inr g, t) = ∅ :=
      labels_fresh left right actions _ g t (fun j hj h =>
        (Nat.ne_of_lt hj) (congrArg Fin.val (fresh j i g h (by rw [he]; rfl))))
    intro s p ht
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hempty false ▸ Set.empty_subset _
    · exact hempty true ▸ Set.empty_subset _

private noncomputable def phaseRank {E : Type u} [Fintype E] (phase : E → ℕ) (e : E) :
    ℕ ×ₗ Fin (Fintype.card E) :=
  toLex (phase e, Fintype.equivFin E e)

@[instance_reducible] private noncomputable def phaseOrder {E : Type u} [Fintype E] (phase : E → ℕ) :
    LinearOrder E :=
  LinearOrder.lift' (phaseRank phase) (fun _ _ h =>
    (Fintype.equivFin E).injective (congrArg (fun p => (ofLex p).2) h))

private noncomputable def orderedIndex {E : Type u} [Fintype E] (phase : E → ℕ) :
    Fin (Fintype.card E) ≃ E :=
  letI := phaseOrder phase
  (monoEquivOfFin E rfl).toEquiv

private theorem orderedIndex_phase {E : Type u} [Fintype E] (phase : E → ℕ) :
    Monotone fun i => phase (orderedIndex phase i) := by
  let order := phaseOrder phase
  intro i j hij
  have h := (monoEquivOfFin E rfl).monotone hij
  exact (Prod.Lex.le_iff'.mp h).1

variable {X : Set P} {M : G.Subgraph}

private abbrev Removed (X : Set P) (M : G.Subgraph) :=
  ↥(repairEdges G X M)

private noncomputable def plan (E : X ≃ (↥Xᶜ : Type u)) (e : G.edgeSet) :
    Action P X (Removed X M) := by
  classical
  let x := (endpoints X e).1
  let y := (endpoints X e).2
  have hedge : s(x, y) = e.val := endpoints_edge _ _
  have hadj : G.Adj x y := show s(x, y) ∈ G.edgeSet from hedge ▸ e.2
  have hne : x ≠ y := hadj.ne
  exact if hx : x ∈ X then
    if hy : y ∈ X then
      .inside false ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hne (congrArg Subtype.val h))
    else if hm : e.val ∈ M.edgeSet then
      .matched ⟨x, hx⟩
    else
      .repair ⟨e.val, mem_repairEdges.mpr ⟨e.2, hedge ▸
        (show Crosses X s(x, y) from fun h => hy (h.mp hx)), hm⟩⟩ x y
  else
    have hy : y ∉ X := fun hy => hx ((exists_oriented X e).choose_spec.2 hy)
    .inside true (E.symm ⟨x, hx⟩) (E.symm ⟨y, hy⟩)
      (fun h => hne (congrArg Subtype.val (E.symm.injective h)))

private theorem plan_spec (E : X ≃ (↥Xᶜ : Type u))
    (pairing : ∀ (x : X) (y : (↥Xᶜ : Type u)), M.Adj x y → E x = y)
    (e : G.edgeSet) :
    let a := plan (M := M) E e
    (a.move Subtype.val (fun g => (E g).val)).edge = e.val ∧
    (a.phase = 3 ↔ e.val ∈ repairEdges G X M) ∧
    (∀ g, a.freshKey = some g → g.val = e.val) := by
  classical
  let x := (endpoints X e).1
  let y := (endpoints X e).2
  have hedge : s(x, y) = e.val := endpoints_edge _ _
  have hr : e.val ∈ repairEdges G X M ↔ ¬ (x ∈ X ↔ y ∈ X) ∧ e.val ∉ M.edgeSet := by
    rw [mem_repairEdges, and_iff_right e.2, ← hedge]
    rfl
  dsimp only [plan]
  split
  · rename_i hx
    split
    · rename_i hy
      change x ∈ X at hx
      change y ∈ X at hy
      refine ⟨hedge, ?_, ?_⟩
      · simp [Action.phase, hr, hx, hy]
      · simp [Action.freshKey]
    · rename_i hy
      change x ∈ X at hx
      change y ∉ X at hy
      split
      · rename_i hm
        have hxy : E ⟨x, hx⟩ = ⟨y, hy⟩ :=
          pairing _ _ (show s(x, y) ∈ M.edgeSet from hedge ▸ hm)
        refine ⟨?_, ?_, ?_⟩
        · change s(x, (E ⟨x, hx⟩).val) = e.val
          rw [hxy]
          exact hedge
        · simp [Action.phase, hr, hm]
        · simp [Action.freshKey]
      · rename_i hm
        refine ⟨hedge, ?_, ?_⟩
        · simp [Action.phase, hr, hx, hy, hm]
        · intro g h
          exact (congrArg Subtype.val (Option.some.inj h)).symm
  · rename_i hx
    change x ∉ X at hx
    have hy : y ∉ X := fun hy => hx ((exists_oriented X e).choose_spec.2 hy)
    refine ⟨?_, ?_, ?_⟩
    · change s((E (E.symm ⟨x, hx⟩)).val, (E (E.symm ⟨y, hy⟩)).val) = e.val
      simpa using hedge
    · simp [Action.phase, hr, hx, hy]
    · simp [Action.freshKey]

private theorem retained_iff (e : G.edgeSet) :
    e.val ∈ (G.deleteEdges (repairEdges G X M)).edgeSet ↔
      e.val ∉ repairEdges G X M := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.inductionOn with
  | hf x y =>
    change G.Adj x y at hz
    simp [mem_edgeSet, hz]

end Construction

open Construction in
/-- A clean schedule for the full graph. The retained edges precede the repair edges. -/
theorem exists_clean_schedule_bisection_repair {X : Set P}
    [Fintype X] [Fintype (↥Xᶜ : Type u)]
    (balance : Fintype.card X = Fintype.card (↥Xᶜ : Type u))
    (M : G.Subgraph) (matching : M.IsMatching) (crossing : ∀ e ∈ M.edgeSet, Crosses X e) :
    ∃ S : Schedule G (X ⊕ ↥(repairEdges G X M)), Nonempty S.CleanTrace ∧
      S.cost ≤ Fintype.card X + (repairEdges G X M).card ∧
      ∀ i j, (S.move i).edge ∈ (G.deleteEdges (repairEdges G X M)).edgeSet →
        (S.move j).edge ∈ repairEdges G X M → i < j := by
  classical
  obtain ⟨E, pairing⟩ := exists_pairing M balance matching crossing
  let phase (e : G.edgeSet) := (plan (M := M) E e).phase
  let index := orderedIndex phase
  let actions (i : Fin (Fintype.card G.edgeSet)) := plan (M := M) E (index i)
  let right (g : X) : P := (E g).val
  have spec (i : Fin (Fintype.card G.edgeSet)) := plan_spec E pairing (index i)
  let S : Schedule G (X ⊕ ↥(repairEdges G X M)) :=
    { move := fun i => (actions i).move Subtype.val right
      covers := by
        intro e
        refine ⟨index.symm e, ?_, ?_⟩
        · exact (spec (index.symm e)).1.trans (congrArg Subtype.val (index.apply_symm_apply e))
        · intro i hi
          apply index.injective
          exact (Subtype.ext ((spec i).1.symm.trans hi)).trans (index.apply_symm_apply e).symm }
  have ordered : Monotone fun i => (actions i).phase := orderedIndex_phase phase
  refine ⟨S, ⟨{
    labels := labels Subtype.val right actions
    initial := rfl
    step := fun i => (actions i).transition Subtype.val right _
    clean := actions_clean Subtype.val right actions ordered (fun i j g hi hj =>
      index.injective (Subtype.ext (((spec i).2.2 g hi).symm.trans ((spec j).2.2 g hj)))) }⟩,
    ?_, ?_⟩
  · simpa [Schedule.cost, Fintype.card_sum] using Finset.card_le_univ S.used
  · intro i j hi hj
    change ((actions i).move Subtype.val right).edge ∈ _ at hi
    change ((actions j).move Subtype.val right).edge ∈ _ at hj
    rw [(spec i).1] at hi
    rw [(spec j).1] at hj
    have hni : (actions i).phase ≠ 3 := fun h => (retained_iff (index i)).mp hi ((spec i).2.1.mp h)
    have hlt : (actions i).phase < 3 := by
      have hle : (actions i).phase ≤ 3 := by
        cases actions i with
        | inside side _ _ _ => cases side <;> simp [Action.phase]
        | matched _ => simp [Action.phase]
        | repair _ _ _ => simp [Action.phase]
      omega
    exact lt_of_not_ge (fun h => (not_le_of_gt hlt) (((spec j).2.1.mpr hj) ▸ ordered h))

/-- Every bisection and chosen crossing matching gives the finite repair bound.
The construction works for all finite simple graphs, including cubic graphs. -/
theorem gloveNumber_le_bisection_repair [Fintype P] {X : Set P}
    [Fintype X] [Fintype (↥Xᶜ : Type u)]
    (balance : Fintype.card X = Fintype.card (↥Xᶜ : Type u))
    (M : G.Subgraph) (matching : M.IsMatching) (crossing : ∀ e ∈ M.edgeSet, Crosses X e) :
    gloveNumber G ≤ Fintype.card P / 2 + (repairEdges G X M).card := by
  classical
  obtain ⟨S, clean, cost, _⟩ := exists_clean_schedule_bisection_repair balance M matching crossing
  have hcard := Fintype.card_congr (Equiv.Set.sumCompl X)
  rw [Fintype.card_sum] at hcard
  have half : Fintype.card P / 2 = Fintype.card X := by omega
  rw [half]
  have hc : S.cost ∈ gloveCosts G := ⟨_, S, clean, rfl⟩
  exact ((isLeast_csInf ⟨_, hc⟩).2 hc).trans cost

end D5.S3.Combinatorics.CleanHandshake
