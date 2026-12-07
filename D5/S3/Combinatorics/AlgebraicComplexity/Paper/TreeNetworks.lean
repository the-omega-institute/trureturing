/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Paper/TreeNetworks
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Paper/TreeNetworks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Paper.Tree. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Tree.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import D5.S3.Combinatorics.AlgebraicComplexity.Paper.Tower
import D5.S3.Combinatorics.AlgebraicComplexity.Paper.Laws

set_option autoImplicit false

/-!
# The paper, section "Networks are sums of thin trees": Theorem thm:tree

A network is given by numbers of units between pairs of nodes and, at every node, a table of the bits of the units at
it. The moves of the tower plan rewrite its value as a sum, over good outcomes, of values of networks on trees.
-/

set_option linter.unusedSectionVars false

namespace Paper

open Finset Nc Nc.G Nc.Tow Nc.Vp Unc
open Nc.Tower (U x NN ee JJ tower SL2 gen XX npair npair_sym)
open NS1 (lg)

/-- The units of a network with n a c units from a to c. -/
abbrev NetUnit {AA : ℕ} (n : Fin AA → Fin AA → ℕ) := Σ a c : Fin AA, Fin (n a c)

/-- A table of the node a, with values in R, of the contents of the units at a. -/
abbrev NodeTable (R : Type) {AA : ℕ} (n : Fin AA → Fin AA → ℕ) (ℓ : ℕ) (a : Fin AA) :=
  ({u : NetUnit n // u.1 = a ∨ u.2.1 = a} → Fin ℓ → Bool) → R

/-- The value of a network: the sum over all contents of the units of the product of the tables. -/
def netValue {R : Type} [CommRing R] {AA ℓ : ℕ} {n : Fin AA → Fin AA → ℕ} (tab : ∀ a, NodeTable R n ℓ a) : R :=
  ∑ w : NetUnit n → Fin ℓ → Bool, ∏ a, tab a fun u => w u.1

/-- A law over A is a law over every A-algebra. -/
noncomputable def lawMap {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) (L : G.Law A) : G.Law R where
  Ro := L.Ro
  Sl := L.Sl
  Cn := L.Cn
  I := L.I
  a := L.a
  b := L.b
  ab := L.ab
  c := L.c
  d := L.d
  cd := L.cd
  lam := L.lam
  lab := L.lab
  lab_inj := L.lab_inj
  len := L.len
  tab p i s y := f (L.tab p i s y)
  law X := @laws_over_algebras A _ L R _ f.toAlgebra X
  conn := L.conn

/-- The laws at the vertices of a tower, over an A-algebra. -/
noncomputable def flagMap {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) {h b D J r : ℕ} {T : Tower h b D J r}
    (FL : FlagLaws A T) : FlagLaws R T where
  Di := FL.Di
  L d := lawMap f (FL.L d)
  ro := FL.ro
  cn := FL.cn
  ends := FL.ends
  lam_pos := FL.lam_pos
  nonempty := FL.nonempty
  a₁ := FL.a₁
  a₁_pos := FL.a₁_pos
  C₁ := FL.C₁
  C₁_nonneg := FL.C₁_nonneg
  G₁ := FL.G₁
  G₁_le := FL.G₁_le
  L1 := FL.L1
  L2 := FL.L2

theorem TCst_map {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) {h b D J r : ℕ} {T : Tower h b D J r}
    {FL : FlagLaws A T} {laws : List (G.Law A)} {c p q : ℕ} {ρ : ℝ} (hC : TCst FL laws c ρ p q) :
    TCst (flagMap f FL) (laws.map (lawMap f)) c ρ p q where
  r_pos := hC.r_pos
  b_pos := hC.b_pos
  h_pos := hC.h_pos
  bD := hC.bD
  ρ_pos := hC.ρ_pos
  ρ_lt := hC.ρ_lt
  gain := hC.gain
  two := hC.two
  near := hC.near
  h_le := hC.h_le
  b_le := hC.b_le
  r_le := hC.r_le
  nr_le := hC.nr_le
  g_le := hC.g_le
  di_le := hC.di_le
  fl_le := hC.fl_le
  sl_le := hC.sl_le
  bot := hC.bot
  bot_pos := hC.bot_pos
  cst := hC.cst
  inv := hC.inv
  pq := hC.pq
  pow := hC.pow
  mem d := List.mem_map.2 ⟨_, hC.mem d, rfl⟩
  len L hL := by
    obtain ⟨L', h1, rfl⟩ := List.mem_map.1 hL
    exact ⟨⟨(hC.len L' h1).1.len_le⟩, (hC.len L' h1).2⟩

section Start

variable {R : Type} [CommRing R] {AA A' E N U1 ℓ : ℕ} {S : Sys R (AA + A') E} {n : Fin AA → Fin AA → Fin (N + 1)}

/-- The tables with which the moves start: every node of the network has its table, applied to the units at it, and
every other node the table 1. -/
noncomputable def startTab (S : Sys R (AA + A') E) (U1 : ℕ) (n : Fin AA → Fin AA → Fin (N + 1))
    (tab : ∀ a, NodeTable R (fun a c => (n a c).1) ℓ a) : Fin (AA + A') → (Uid AA N S.N U1 → UW ℓ) → R :=
  Fin.addCases (motive := fun _ => (Uid AA N S.N U1 → UW ℓ) → R)
    (fun a y => if ∀ u : {u : NetUnit (fun a c => (n a c).1) // u.1 = a ∨ u.2.1 = a},
        y (.init u.1.1 u.1.2.1 (Fin.castLE (Nat.le_of_lt_succ (n u.1.1 u.1.2.1).2) u.1.2.2)) ≠ none then
        tab a fun u => (y (.init u.1.1 u.1.2.1 (Fin.castLE (Nat.le_of_lt_succ (n u.1.1 u.1.2.1).2) u.1.2.2))).getD
          fun _ => false
      else 0)
    (fun _ _ => 1)

theorem startTab_congr (tab : ∀ a, NodeTable R (fun a c => (n a c).1) ℓ a) (p : Fin (AA + A'))
    {y y' : Uid AA N S.N U1 → UW ℓ} (h : ∀ b c k, y (.init b c k) = y' (.init b c k)) :
    startTab S U1 n tab p y = startTab S U1 n tab p y' := by
  refine Fin.addCases (fun a => ?_) (fun e => ?_) p
  · simp only [startTab, Fin.addCases_left, h]
  · simp only [startTab, Fin.addCases_right]

theorem startTab_ne_none (tab : ∀ a, NodeTable R (fun a c => (n a c).1) ℓ a) (p : Fin (AA + A'))
    (y : Uid AA N S.N U1 → UW ℓ) (h : startTab S U1 n tab p y ≠ 0) :
    ∀ id ∈ seen0 (N := S.N) (U1 := U1) n, Holds (hold0 S.np) (hold1 S.np) p id → y id ≠ none := by
  intro id hid hh
  rcases id with ⟨b, c, k⟩ | ⟨ν, k⟩
  swap
  · simp [seen0] at hid
  have hk : k.1 < (n b c).1 := by simpa [seen0] using hid
  revert h hh
  refine Fin.addCases (fun a => ?_) (fun e => ?_) p
  · intro h hh
    simp only [startTab, Fin.addCases_left] at h
    split_ifs at h with hc
    swap
    · exact absurd rfl h
    have ha : b = a ∨ c = a := by
      rcases hh with hh | hh
      · exact Or.inl (Fin.castAdd_injective _ _ hh).symm
      · exact Or.inr (Fin.castAdd_injective _ _ hh).symm
    exact hc ⟨⟨b, c, ⟨k.1, hk⟩⟩, ha⟩
  · intro h hh
    rcases hh with hh | hh <;> exact absurd (congrArg Fin.val hh) (by simp [hold0, hold1, cparty]; omega)

open Classical in
/-- The position with which the moves start has the value of the network. -/
theorem posVal_start (tab : ∀ a, NodeTable R (fun a c => (n a c).1) ℓ a) :
    posVal (hold0 S.np) (hold1 S.np) (none : UW ℓ) (seen0 (N := S.N) (U1 := U1) n) (seen0 n)
      (fun y => ∏ p, startTab S U1 n tab p (y p)) = netValue tab := by
  have e0 : posVal (hold0 S.np) (hold1 S.np) (none : UW ℓ) (seen0 (N := S.N) (U1 := U1) n) (seen0 n)
      (fun y => ∏ p, startTab S U1 n tab p (y p)) = ∑ z ∈ Common (none : UW ℓ) (seen0 (N := S.N) (U1 := U1) n),
        ∏ p, startTab S U1 n tab p (ext (hold0 S.np) (hold1 S.np) (seen0 n) (fun _ _ => none) z p) := by
    have h1 := sum_contents_union (hold0 S.np) (hold1 S.np) (none : UW ℓ) ∅ (seen0 (N := S.N) (U1 := U1) n)
      (disjoint_empty_left _) (fun y => ∏ p, startTab S U1 n tab p (y p))
    rw [empty_union] at h1
    rw [posVal, h1]
    have h2 : Contents (hold0 S.np) (hold1 S.np) (none : UW ℓ) (∅ : Finset (Uid AA N S.N U1)) = {fun _ _ => none} := by
      ext y
      simp [Contents, funext_iff]
    rw [h2, Finset.sum_singleton]
  rw [e0]
  have hne : ∀ z, (∏ p, startTab S U1 n tab p (ext (hold0 S.np) (hold1 S.np) (seen0 n) (fun _ _ => none) z p)) ≠ 0 →
      ∀ id ∈ seen0 (N := S.N) (U1 := U1) n, z id ≠ none := by
    intro z hz id hid
    have h1 : startTab S U1 n tab (hold0 S.np id) (ext (hold0 S.np) (hold1 S.np) (seen0 n) (fun _ _ => none) z
        (hold0 S.np id)) ≠ 0 := fun h => hz (Finset.prod_eq_zero (mem_univ _) h)
    have h2 := startTab_ne_none tab _ _ h1 id hid (Or.inl rfl)
    rwa [ext_self hid (Or.inl rfl)] at h2
  let un : NetUnit (fun a c => (n a c).1) → Uid AA N S.N U1 := fun u =>
    .init u.1 u.2.1 (Fin.castLE (Nat.le_of_lt_succ (n u.1 u.2.1).2) u.2.2)
  have hun : ∀ u, un u ∈ seen0 (N := S.N) (U1 := U1) n := fun u => by
    simp [un, seen0]
  let W : (NetUnit (fun a c => (n a c).1) → Fin ℓ → Bool) → Uid AA N S.N U1 → UW ℓ := fun w id => match id with
    | .init a c k => if hk : k.1 < (n a c).1 then some (w ⟨a, c, ⟨k.1, hk⟩⟩) else none
    | .new _ _ => none
  have hW : ∀ w u, W w (un u) = some (w u) := by
    rintro w ⟨a, c, k⟩
    simp [W, un]
  rw [← Finset.sum_filter_of_ne (p := fun z => ∀ id ∈ seen0 (N := S.N) (U1 := U1) n, z id ≠ none) fun z _ hz => hne z hz]
  symm
  unfold netValue
  refine Finset.sum_bij' (fun w _ => W w) (fun z _ u => (z (un u)).getD fun _ => false) ?_ ?_ ?_ ?_ ?_
  · intro w _
    simp only [Finset.mem_filter, mem_common_iff]
    constructor
    · intro id hid
      rcases id with ⟨a, c, k⟩ | ⟨ν, k⟩
      · simp only [W]
        rw [dif_neg]
        simpa [seen0] using hid
      · rfl
    · intro id hid
      rcases id with ⟨a, c, k⟩ | ⟨ν, k⟩
      · simp only [W]
        rw [dif_pos (by simpa [seen0] using hid)]
        exact Option.some_ne_none _
      · simp [seen0] at hid
  · intro z _
    exact mem_univ _
  · intro w _
    funext u
    simp [hW]
  · intro z hz
    simp only [Finset.mem_filter, mem_common_iff] at hz
    funext id
    rcases id with ⟨a, c, k⟩ | ⟨ν, k⟩
    · simp only [W]
      split_ifs with hk
      · have h1 := hz.2 (.init a c k) (by simp [seen0, hk])
        have e : un ⟨a, c, ⟨k.1, hk⟩⟩ = .init a c k := rfl
        rw [e]
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h1
        rw [hv]
        rfl
      · exact (hz.1 _ (by simp [seen0, hk])).symm
    · exact (hz.1 _ (by simp [seen0])).symm
  · intro w _
    rw [Fin.prod_univ_add]
    have e2 : ∀ e : Fin A', startTab S U1 n tab (Fin.natAdd AA e)
        (ext (hold0 S.np) (hold1 S.np) (seen0 n) (fun _ _ => none) (W w) (Fin.natAdd AA e)) = 1 := fun e => by
      simp only [startTab, Fin.addCases_right]
    rw [Finset.prod_congr rfl (fun e _ => e2 e), Finset.prod_const_one, mul_one]
    refine Finset.prod_congr rfl fun a _ => ?_
    have e3 : ∀ u : {u : NetUnit (fun a c => (n a c).1) // u.1 = a ∨ u.2.1 = a},
        ext (hold0 S.np) (hold1 S.np) (seen0 n) (fun _ _ => none) (W w) (Fin.castAdd A' a) (un u.1) = some (w u.1) := by
      rintro ⟨u, hu⟩
      rw [ext_self (hun u), hW]
      rcases hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    simp only [startTab, Fin.addCases_left, un] at e3 ⊢
    simp [e3]

end Start

open Classical in
/-- The networks on trees of Theorem thm:tree, for networks on AA nodes with units of ℓ bits, at most N units at a
node and at most M nodes, over R, with the exponent C, the gain γ and the integer G₁ of the test for good outcomes.
The nodes are the parties 0, ..., AA + A' − 1. For numbers n of units and outcomes o the units of the tree are those
that are current at the end, plan.cur. A unit from a node to itself is allowed; it stays at its node, whose value sums
over it. -/
structure ThinTrees (R : Type) [CommRing R] (laws : List (G.Law R)) (AA N ℓ M b G₁ C : ℕ) (γ : ℝ) where
  /-- the number of further nodes -/
  A' : ℕ
  /-- the number of moves -/
  E : ℕ
  /-- a bound for outcomes -/
  U1 : ℕ
  U1_pos : 0 < U1
  /-- the moves -/
  sys : Sys R (AA + A') E
  /-- the units given in the moves, their numbers, and the good outcomes -/
  plan : Plan sys N U1
  /-- a bound for the units of one move -/
  cap : ℕ
  /-- the plan is causal and gives only current units between the ends of their slots -/
  ok : plan.Ok cap
  /-- the stage of a node -/
  stage : Fin (AA + A') → ℕ
  /-- the depth of the tree -/
  depth : ℕ
  /-- the root -/
  root : Fin (AA + A')
  /-- the parent of a node -/
  par : (Fin AA → Fin AA → Fin (N + 1)) → (sys.N → Fin U1) → Fin (AA + A') → Fin (AA + A')
  /-- the number of units between a node and its parent, as the program bounds it: the load at the node -/
  up : (Fin AA → Fin AA → Fin (N + 1)) → (sys.N → Fin U1) → Fin (AA + A') → ℕ
  /-- the dead units -/
  dead : (sys.N → Fin U1) → Finset (Uid AA N sys.N U1)
  /-- is the move a law move? -/
  isLaw : Fin E → Bool
  depth_le : depth ≤ lg M ^ C
  stage_le : ∀ p, stage p ≤ depth
  stage_given : ∀ a, stage (Fin.castAdd A' a) = 0
  stage_root : ∀ p, stage p = depth ↔ p = root
  stage_par : ∀ n o p, p ≠ root → stage (par n o p) = stage p + 1
  children_le : ∀ n o q, q ≠ root → (univ.filter fun p => p ≠ root ∧ par n o p = q).card ≤ b
  root_children_le : ∀ n o, (univ.filter fun p => p ≠ root ∧ par n o p = root).card ≤ C
  dead_le : ∀ o, (dead o).card ≤ M ^ C
  kinds : ∀ x, if isLaw x then sys.kind x ∈ laws else sys.kind x = relay R
  law_stage : ∀ r : sys.R, isLaw r.1 = true → 0 < stage (sys.rp r)
  /-- what good means -/
  good_iff : ∀ n o x, plan.good n o x ↔ if isLaw x then
      b * ∑ ν : (sys.kind x).Cn, (o ⟨x, ν⟩).val ^ 2 ≤ G₁ * plan.num n o x ^ 2 ∧
        ∀ ν : (sys.kind x).Cn, plan.num n o x ≤ o ⟨x, ν⟩
    else ∀ ν : (sys.kind x).Cn, (o ⟨x, ν⟩).val = plan.num n o x
  /-- every possible outcome is good -/
  poss_good : ∀ n o x, plan.Poss n o ℓ x → plan.good n o x
  edge : ∀ n, (∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ N) → ∀ o, (∀ x, plan.good n o x) →
    ∀ u ∈ cutUnits (hold0 sys.np) (hold1 sys.np) id (plan.cur n o E \ dead o),
      ∃ p, p ≠ root ∧ s(hold0 sys.np u, hold1 sys.np u) = s(p, par n o p)
  node_le : ∀ n, (∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ N) → ∀ o, (∀ x, plan.good n o x) →
    ∀ p, (((cutUnits (hold0 sys.np) (hold1 sys.np) id (plan.cur n o E \ dead o)).filter
        (Holds (hold0 sys.np) (hold1 sys.np) p)).card : ℝ) ≤
      (lg M ^ C : ℕ) * (M : ℝ) ^ (1 - γ) * (N + (M : ℝ) ^ 2)
  total_le : ∀ n, (∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ N) → ∀ o, (∀ x, plan.good n o x) →
    (cutUnits (hold0 sys.np) (hold1 sys.np) id (plan.cur n o E \ dead o)).card ≤ lg M ^ C * M * (N + M ^ 2)
  between_le : ∀ n, (∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ N) → ∀ o, (∀ x, plan.good n o x) → ∀ p, p ≠ root →
    ((cutUnits (hold0 sys.np) (hold1 sys.np) id (plan.cur n o E \ dead o)).filter
      (fun u => s(hold0 sys.np u, hold1 sys.np u) = s(p, par n o p))).card ≤ up n o p
  up_node : ∀ n, (∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ N) → ∀ o, (∀ x, plan.good n o x) →
    ∀ p, ((up n o p + ∑ q ∈ univ.filter (fun q => q ≠ root ∧ par n o q = p), up n o q : ℕ) : ℝ) ≤
      (lg M ^ C : ℕ) * (M : ℝ) ^ (1 - γ) * (N + (M : ℝ) ^ 2)
  up_total : ∀ n, (∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ N) → ∀ o, (∀ x, plan.good n o x) →
    ∑ p, up n o p ≤ lg M ^ C * M * (N + M ^ 2)
  layers_le : ∀ n o, (∀ x, plan.good n o x) → ∀ p,
    ∑ r ∈ univ.filter (fun r : sys.R => sys.rp r = p ∧ isLaw r.1 = true), plan.num n o r.1 ≤
      ((Plan.seenAt n o E).filter (Holds (hold0 sys.np) (hold1 sys.np) p)).card
  /-- copies: what a node ever holds, with the zeros in slots and the counts of the moves, against the units that it
  has in the end -/
  copies_le : ∀ n, (∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ N) → ∀ o, (∀ x, plan.good n o x) → ∀ p,
    ((Plan.seenAt n o E).filter (Holds (hold0 sys.np) (hold1 sys.np) p)).card +
        ∑ r ∈ univ.filter (fun r : sys.R => sys.rp r = p),
          (1 + Fintype.card ((sys.kind r.1).SlAt r.2)) * plan.num n o r.1 ≤
      C * (up n o p + ∑ q ∈ univ.filter (fun q => q ≠ root ∧ par n o q = p), up n o q) +
        (if (p : ℕ) < AA then lg M ^ C * N else 0) +
        C * ((dead o).filter (Holds (hold0 sys.np) (hold1 sys.np) p)).card
  value : ∀ n, (∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ N) →
    ∀ tab : ∀ a, NodeTable R (fun a c => (n a c).1) ℓ a,
      netValue tab = ∑ o : sys.N → Fin U1, if ∀ x, plan.good n o x then
        ∑ w ∈ Common (none : UW ℓ) (cutUnits (hold0 sys.np) (hold1 sys.np) id (plan.cur n o E)), ∏ p,
          groupVal (hold0 sys.np) (hold1 sys.np) none (Plan.seenAt n o E) (plan.cur n o E) id
            (fun a => partyTab plan n o (startTab sys U1 n tab a) a) p w
        else 0
  computed : ∃ (D steps : ℕ) (inp : (Fin AA × Fin AA) ⊕ sys.N → (Fin AA → Fin AA → Fin (N + 1)) × (sys.N → Fin U1) → Fin D)
      (H : Set ((Fin AA → Fin AA → Fin (N + 1)) × (sys.N → Fin U1) → ℕ)),
    D ≤ (M * N) ^ C ∧ steps ≤ (M * N) ^ C ∧ AA + A' ≤ (M * N) ^ C ∧ E ≤ (M * N) ^ C ∧ U1 ≤ (M * N) ^ C ∧
    Fintype.card (Uid AA N sys.N U1) ≤ (M * N) ^ C ∧
    (∀ a c x, (inp (.inl (a, c)) x : ℕ) = x.1 a c) ∧ (∀ ν x, (inp (.inr ν) x : ℕ) = x.2 ν) ∧ SlpN inp steps H ∧
    (∀ p q, (ind fun x => par x.1 x.2 p = q) ∈ H) ∧ (∀ u, (ind fun x => u ∈ plan.cur x.1 x.2 E) ∈ H) ∧
    (∀ z u, (ind fun x => u ∈ plan.cons x.1 x.2 z) ∈ H) ∧ (∀ y, (fun x => plan.num x.1 x.2 y) ∈ H) ∧
    (∀ p, (fun x => up x.1 x.2 p) ∈ H) ∧ ∀ y, (ind fun x => plan.good x.1 x.2 y) ∈ H

/-- The integer of the test for good outcomes: "the test for good outcomes compare[s] integers, as C₀ is an integer". -/
noncomputable def goodBound (C₁ : ℝ) (a₁ : ℕ) : ℕ := ⌊2 * C₁ * (a₁ : ℝ) ^ 2⌋₊

/-- Without units from a node to itself every current unit joins two nodes: thin trees give the printed formula. -/
theorem cutUnits_id_cur {R : Type} [CommRing R] {AA A' E N U1 : ℕ} {S : Sys R (AA + A') E} (P : Plan S N U1)
    {n : Fin AA → Fin AA → Fin (N + 1)} (hn : ∀ a, n a a = 0) (o : S.N → Fin U1) :
    cutUnits (hold0 S.np) (hold1 S.np) id (P.cur n o E) = P.cur n o E := by
  unfold cutUnits
  rw [filter_true_of_mem]
  intro u hu he
  have hseen := (Plan.mem_cur.1 hu).1
  cases u with
  | init a b k =>
    have hk := Plan.init_mem_seenAt.1 hseen
    have hab : a = b := Fin.castAdd_injective _ _ he
    subst hab
    rw [hn a] at hk
    exact Nat.not_lt_zero _ hk
  | new ν k => exact (S.kind ν.1).cd ν.2 (S.inj ν.1 he)

/-- **Paper: the paragraph before Theorem thm:tree.** "An outcome is good if ‖o‖_* ≤ √C₁a₁t and o_e ≥ t for all e":
at a law move the integer test of the trees of thm_tree implies this, and is equivalent to it when 2C₁a₁² is an
integer, as it is for C₁ = 4C₀ with the integer C₀ of the laws. -/
theorem thm_tree_good {R : Type} [CommRing R] {laws : List (G.Law R)} {AA N ℓ M b C a₁ : ℕ} {γ C₁ : ℝ}
    (T : ThinTrees R laws AA N ℓ M b (goodBound C₁ a₁) C γ) (hC : 0 ≤ C₁) {n o x} (hlaw : T.isLaw x = true) :
    let printed := √((b : ℝ) / 2 * ∑ ν : (T.sys.kind x).Cn, ((o ⟨x, ν⟩).val : ℝ) ^ 2) ≤ √C₁ * a₁ * T.plan.num n o x ∧
      ∀ ν : (T.sys.kind x).Cn, T.plan.num n o x ≤ o ⟨x, ν⟩
    (T.plan.good n o x → printed) ∧
      ((∃ g : ℕ, 2 * C₁ * (a₁ : ℝ) ^ 2 = g) → printed → T.plan.good n o x) := by
  intro printed
  have h3 : 0 ≤ √C₁ * (a₁ : ℝ) * (T.plan.num n o x : ℝ) := by positivity
  have e : printed ↔ (b : ℝ) * ∑ ν : (T.sys.kind x).Cn, ((o ⟨x, ν⟩).val : ℝ) ^ 2 ≤
      2 * C₁ * (a₁ : ℝ) ^ 2 * (T.plan.num n o x : ℝ) ^ 2 ∧ ∀ ν : (T.sys.kind x).Cn, T.plan.num n o x ≤ o ⟨x, ν⟩ := by
    refine and_congr_left fun _ => ?_
    rw [Real.sqrt_le_left h3, mul_pow, mul_pow, Real.sq_sqrt hC]
    constructor <;> intro h <;> linarith
  rw [e, T.good_iff n o x, if_pos hlaw]
  refine ⟨fun h => ⟨?_, h.2⟩, fun ⟨g, hg⟩ h => ⟨?_, h.2⟩⟩
  · have h2 : (b : ℝ) * ∑ ν : (T.sys.kind x).Cn, ((o ⟨x, ν⟩).val : ℝ) ^ 2 ≤
        goodBound C₁ a₁ * (T.plan.num n o x : ℝ) ^ 2 := by exact_mod_cast h.1
    exact h2.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (sq_nonneg _))
  · have h2 := h.1
    rw [hg] at h2
    have h4 : goodBound C₁ a₁ = g := by rw [goodBound, hg, Nat.floor_natCast]
    calc b * ∑ ν : (T.sys.kind x).Cn, (o ⟨x, ν⟩).val ^ 2 ≤ g * T.plan.num n o x ^ 2 := by exact_mod_cast h2
      _ = _ := by simp only [h4]

section Build

variable {F : Type} [CommRing F] {h b D J r m Uu AA A' N U1 : ℕ} {T : Tower h b D J r} (R : Routes T m Uu)
  {ch : Fin AA ↪ T.X 0} (FL : FlagLaws F T) (Pl : Place T ch A') {ρ : ℝ} {lhat : ℕ}

/-- The stage of a node of the tree. -/
def ndStage : Nd T → ℕ
  | none => J + 1
  | some s => s.1.1

/-- The parent of a node of the tree. -/
noncomputable def ndPar (hh : 0 < h) (Lf : ∀ j, T.Ed j → ℕ) : Nd T → Nd T
  | none => none
  | some s => parN hh Lf s.1.1 s.2

theorem ndStage_par (hh : 0 < h) (Lf : ∀ j, T.Ed j → ℕ) {ν : Nd T} (hν : ν ≠ none) :
    ndStage (ndPar hh Lf ν) = ndStage ν + 1 := by
  rcases ν with _ | ⟨j, c⟩
  · exact absurd rfl hν
  · show ndStage (parN hh Lf j.1 c) = j.1 + 1
    unfold parN
    split_ifs with hj
    · rfl
    · have := j.2
      show J + 1 = j.1 + 1
      omega

theorem card_ndChildren (hh : 0 < h) (Lf : ∀ j, T.Ed j → ℕ) [DecidableEq (Nd T)] {ν : Nd T} (hν : ν ≠ none) :
    (univ.filter fun μ : Nd T => μ ≠ none ∧ ndPar hh Lf μ = ν).card ≤ b := by
  rcases nd_cases ν with rfl | ⟨i, hi, c', rfl⟩
  · exact absurd rfl hν
  rcases i with _ | j
  · refine le_of_eq_of_le (card_eq_zero.2 (filter_false_of_mem fun μ _ hμ => ?_)) (Nat.zero_le _)
    have := ndStage_par hh Lf hμ.1
    rw [hμ.2] at this
    exact absurd this.symm (Nat.succ_ne_zero _)
  · refine le_trans ?_ (card_children (hh := hh) (Lf := Lf) (j := j) (by omega) c')
    refine le_trans (card_le_card ?_) (card_image_le (f := fun c : T.X j => nd T j (by omega) c))
    intro μ hμ
    obtain ⟨-, hμ1, hμ2⟩ := mem_filter.1 hμ
    have hs := ndStage_par hh Lf hμ1
    rw [hμ2] at hs
    rcases nd_cases μ with rfl | ⟨i, hi', c, rfl⟩
    · exact absurd rfl hμ1
    have e : i = j := by
      simp only [ndStage, nd] at hs
      omega
    subst e
    refine mem_image.2 ⟨c, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    have h2 : parN hh Lf i c = nd T (i + 1) hi c' := hμ2
    unfold parN at h2
    rw [dif_pos hi, nd_inj] at h2
    exact h2

theorem card_ndRoot (hh : 0 < h) (Lf : ∀ j, T.Ed j → ℕ) [DecidableEq (Nd T)] :
    (univ.filter fun μ : Nd T => μ ≠ none ∧ ndPar hh Lf μ = none).card ≤ Fintype.card (T.X J) := by
  rw [← card_univ (α := T.X J)]
  refine le_trans (card_le_card ?_) (card_image_le (f := fun c : T.X J => nd T J le_rfl c))
  intro μ hμ
  obtain ⟨-, hμ1, hμ2⟩ := mem_filter.1 hμ
  rcases nd_cases μ with rfl | ⟨i, hi', c, rfl⟩
  · exact absurd rfl hμ1
  have h2 : parN hh Lf i c = none := hμ2
  unfold parN at h2
  split_ifs at h2 with hi
  · exact absurd h2 nd_ne_none
  · have e : i = J := by omega
    subst e
    exact mem_image.2 ⟨c, mem_univ _, rfl⟩

theorem ndStage_eq_top {ν : Nd T} : ndStage ν = J + 1 ↔ ν = none := by
  rcases ν with _ | ⟨j, c⟩
  · simp [ndStage]
  · have := j.2
    simp [ndStage]
    omega

/-- The parent of a party. -/
noncomputable def treePar (hh : 0 < h) (n : Fin AA → Fin AA → Fin (N + 1)) (o : (sys R FL Pl).N → Fin U1)
    (p : Fin (AA + A')) : Fin (AA + A') :=
  Pl.pt (ndPar hh (lev (load R ch FL N (nn n) (oo R FL Pl o))) (Pl.pt.symm p))

/-- The load at a party: the number of units between it and its parent. -/
noncomputable def treeUp (n : Fin AA → Fin AA → Fin (N + 1)) (o : (sys R FL Pl).N → Fin U1) (p : Fin (AA + A')) : ℕ :=
  onN (fb (lev (load R ch FL N (nn n) (oo R FL Pl o)))) 0 (Pl.pt.symm p)

variable {R FL Pl}

theorem valid_of (n : Fin AA → Fin AA → Fin (N + 1)) (h : ∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ N) : Valid N (nn n) := by
  intro a
  refine le_trans (Finset.sum_le_sum fun c _ => ?_) (h a)
  split_ifs
  · exact Nat.zero_le _
  · exact le_rfl

/-- Every unit of the end is dead or lies between a chamber and its parent. -/
theorem cur_tree (hH : THypR FL ρ) {n : Fin AA → Fin AA → Fin (N + 1)}
    (hv : Valid N (nn n)) {o : (sys R FL Pl).N → Fin U1} (hg : ∀ x, (plan R FL Pl N N U1).good n o x)
    {u : Un R FL Pl N U1} (hu : u ∈ (plan R FL Pl N N U1).cur n o (Fintype.card (Mv T R ch FL)))
    (hd : u ∉ deadU R FL Pl N o) (hloop : hold0 (sys R FL Pl).np u ≠ hold1 (sys R FL Pl).np u) :
    ∃ s : Σ j : Fin (J + 1), T.X j, u ∈ AsU R FL Pl N n o s ∧
      s(hold0 (sys R FL Pl).np u, hold1 (sys R FL Pl).np u) =
        s(Pl.pt (some s), treePar R FL Pl hH.h_pos n o (Pl.pt (some s))) := by
  classical
  have hr := hH.r_pos
  have hb := hH.b_pos
  have hh := hH.h_pos
  have hp : ∀ mv, GoodMv R ch FL N (nn n) (oo R FL Pl o) mv := fun mv => by
    have h1 : GoodMv R ch FL N (nn n) (oo R FL Pl o) (eE R FL ((eE R FL).symm mv)) := hg ((eE R FL).symm mv)
    rwa [Equiv.apply_symm_apply] at h1
  obtain ⟨hseen, hal⟩ := cur_end hr hb hh hu
  cases u with
  | init a c kk =>
    exfalso
    have hkn := mem_seen_init.1 hseen
    have hdone : tgB T R ch a c kk = .done := hal ⟨hv, hkn⟩
    have hne : a ≠ c := fun e => by
      subst e
      exact hloop rfl
    unfold tgB at hdone
    rw [if_neg hne] at hdone
    split_ifs at hdone with hs
    exact (edgeO_hold (R := R) (ch := ch) (AA := AA) (m := m) (c := ch a) (c' := ch c) (γ := gam T ch a kk) (s := 0)
      (R.pl_pos (fun e => hne (ch.injective e)) _)).1 hdone
  | new ν kk =>
    have hko := mem_seen_new.1 hseen
    have halv : alv R ch FL N (nn n) (oo R FL Pl o) (eN R FL Pl ν) = (o ν).1 := by
      rw [alv_good _ (hp _)]
      unfold oo
      rw [Equiv.symm_apply_apply]
    have hlt : kk.1 < (o ν).1 := by
      by_contra hge
      refine hd (mem_image.2 ⟨ν, mem_univ _, ?_⟩)
      rw [Fin.le_def] at hko
      have e : kk = o ν := Fin.ext (by omega)
      rw [e]
    have hA : AlU R FL Pl N n o (Uid.new ν kk : Un R FL Pl N U1) := by
      change kk.1 < alv R ch FL N (nn n) (oo R FL Pl o) (eN R FL Pl ν)
      rw [halv]
      exact hlt
    have hdone : tgM R ch FL (eN R FL Pl ν).1 (eN R FL Pl ν).2 = .done := hal hA
    have e0 : hold0 (sys R FL Pl).np (Uid.new ν kk : Un R FL Pl N U1) =
        Pl.pt (partM R ch FL (eN R FL Pl ν).1 ((kindM R ch FL (eN R FL Pl ν).1).cnEnd (eN R FL Pl ν).2 false)) :=
      np_eq R FL Pl ν false
    have e1 : hold1 (sys R FL Pl).np (Uid.new ν kk : Un R FL Pl N U1) =
        Pl.pt (partM R ch FL (eN R FL Pl ν).1 ((kindM R ch FL (eN R FL Pl ν).1).cnEnd (eN R FL Pl ν).2 true)) :=
      np_eq R FL Pl ν true
    rw [e0, e1]
    have hmem : ∀ s, IsCh R ch FL (eN R FL Pl ν) s → (Uid.new ν kk : Un R FL Pl N U1) ∈ AsU R FL Pl N n o s :=
      fun s hs => mem_AsU_new.2 ⟨hA, hs⟩
    have hal' : alv R ch FL N (nn n) (oo R FL Pl o) (eN R FL Pl ν) ≠ 0 := by omega
    revert hdone hal' hmem
    generalize eN R FL Pl ν = w
    intro hdone hmem hal'
    rcases w with ⟨⟨x, hx⟩ | l, β⟩
    · have hnum : num R ch FL N (nn n) (oo R FL Pl o) (.inl ⟨x, hx⟩) ≠ 0 := by
        have := alv_le_num (lhat := N) (n := nn n) (o := oo R FL Pl o) (FL := FL) hr hb ⟨x, hx⟩ β
        omega
      obtain ⟨j, hj, c, h1, h2⟩ := done_hold hr hb hh hx (β := β) hdone hnum
      refine ⟨⟨⟨j, Nat.lt_succ_of_le hj⟩, c⟩, hmem _ ⟨⟨x, hx⟩, β, rfl, hdone, h1⟩, ?_⟩
      have h3 : s(partM R ch FL (.inl ⟨x, hx⟩) ((kindM R ch FL (.inl ⟨x, hx⟩)).cnEnd β false),
          partM R ch FL (.inl ⟨x, hx⟩) ((kindM R ch FL (.inl ⟨x, hx⟩)).cnEnd β true)) =
          s(nd T j hj c, parN hh (lev (load R ch FL N (nn n) (oo R FL Pl o))) j c) := h2
      have h4 := congrArg (Sym2.map Pl.pt) h3
      simp only [Sym2.map_mk] at h4
      rw [h4, treePar, Equiv.symm_apply_apply]
      rfl
    · simp [tgM] at hdone

/-- The law moves at a node have no more layers than the node has units. -/
theorem layers_le_seen (hH : THypR FL ρ) (n : Fin AA → Fin AA → Fin (N + 1)) (o : (sys R FL Pl).N → Fin U1)
    (hg : ∀ x, (plan R FL Pl N N U1).good n o x) (p : Fin (AA + A')) :
    ∑ r' ∈ univ.filter (fun r' : (sys R FL Pl).R => (sys R FL Pl).rp r' = p ∧ (eE R FL r'.1).isRight = true),
      (plan R FL Pl N N U1).num n o r'.1 ≤
    ((Plan.seenAt n o (Fintype.card (Mv T R ch FL))).filter
      (Holds (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np) p)).card := by
  classical
  have key : ∀ r' ∈ univ.filter (fun r' : (sys R FL Pl).R => (sys R FL Pl).rp r' = p ∧ (eE R FL r'.1).isRight = true),
      ∃ ν : (sys R FL Pl).N, ν.1 = r'.1 ∧ (∃ d, (sys R FL Pl).np ν d = p) ∧
        (plan R FL Pl N N U1).num n o r'.1 ≤ (o ν).1 := by
    rintro ⟨x, ro⟩ hr'
    obtain ⟨-, hrp, hlaw⟩ := mem_filter.1 hr'
    have hch : ∀ mv : Mv T R ch FL, mv.isRight = true → ∀ ro : (kindM R ch FL mv).Ro,
        GoodMv R ch FL N (nn n) (oo R FL Pl o) mv →
        ∃ ν : (kindM R ch FL mv).Cn, (∃ d, (kindM R ch FL mv).cnEnd ν d = ro) ∧
          num R ch FL N (nn n) (oo R FL Pl o) mv ≤ oo R FL Pl o ⟨mv, ν⟩ := by
      rintro (y | l) hl ro hgood
      · simp at hl
      obtain ⟨ν, hν⟩ := hH.near (FL.ro l.2.2.2 ro)
      refine ⟨(FL.cn l.2.2.2).symm ν, ?_, hgood.2 _⟩
      have h1 := FL.ends l.2.2.2 ((FL.cn l.2.2.2).symm ν)
      rw [Equiv.apply_symm_apply] at h1
      have h2 : FL.ro l.2.2.2 ro ∈ s(T.cN ν, T.dN ν) := by
        rcases hν with hν | hν <;> simp [hν]
      rw [← h1, Sym2.mem_iff] at h2
      rcases h2 with h2 | h2
      · exact ⟨false, ((FL.ro l.2.2.2).injective h2).symm⟩
      · exact ⟨true, ((FL.ro l.2.2.2).injective h2).symm⟩
    obtain ⟨ν, ⟨d, hd⟩, hle⟩ := hch (eE R FL x) hlaw ro (hg x)
    refine ⟨⟨x, ν⟩, rfl, ⟨d, ?_⟩, ?_⟩
    · rw [← hrp]
      exact congrArg (fun z => (sys R FL Pl).rp ⟨x, z⟩) hd
    · have e : (eN R FL Pl).symm ⟨eE R FL x, ν⟩ = ⟨x, ν⟩ := by
        rw [Equiv.symm_apply_eq]
        rfl
      unfold oo at hle
      rw [e] at hle
      exact hle
  choose ν hν1 hν2 hν3 using key
  let Fr : ∀ r' ∈ univ.filter (fun r' : (sys R FL Pl).R => (sys R FL Pl).rp r' = p ∧ (eE R FL r'.1).isRight = true),
      Finset (Un R FL Pl N U1) := fun r' hr' =>
    (univ.filter fun k : Fin U1 => k.1 < (plan R FL Pl N N U1).num n o r'.1).image (Uid.new (ν r' hr'))
  rw [← Finset.sum_attach]
  calc _ = ∑ q ∈ (univ.filter fun r' : (sys R FL Pl).R =>
        (sys R FL Pl).rp r' = p ∧ (eE R FL r'.1).isRight = true).attach, (Fr q.1 q.2).card := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [card_image_of_injective _ (fun k k' e => (Uid.new.inj e).2), card_fin_lt']
        exact (hν3 q.1 q.2).trans (o _).2.le
    _ = ((univ.filter fun r' : (sys R FL Pl).R =>
        (sys R FL Pl).rp r' = p ∧ (eE R FL r'.1).isRight = true).attach.biUnion fun q => Fr q.1 q.2).card := by
        rw [card_biUnion]
        intro q _ q' _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu hu'
        obtain ⟨k, -, rfl⟩ := mem_image.1 hu
        obtain ⟨k', -, e⟩ := mem_image.1 hu'
        apply hne
        have e1 : (ν q'.1 q'.2).1 = (ν q.1 q.2).1 := congrArg Sigma.fst (Uid.new.inj e).1
        rw [hν1, hν1] at e1
        obtain ⟨⟨x, ro⟩, hq⟩ := q
        obtain ⟨⟨x', ro'⟩, hq'⟩ := q'
        simp only at e1
        subst e1
        have a1 := (mem_filter.1 hq).2.1
        have a2 := (mem_filter.1 hq').2.1
        obtain rfl : ro = ro' := (sys R FL Pl).inj x' (a1.trans a2.symm)
        rfl
    _ ≤ _ := by
        refine card_le_card fun u hu => ?_
        obtain ⟨q, -, hu⟩ := mem_biUnion.1 hu
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hu
        refine mem_filter.2 ⟨mem_seen_new.2 ?_, ?_⟩
        · rw [Fin.le_def]
          have := (mem_filter.1 hk).2
          have := hν3 q.1 q.2
          omega
        · obtain ⟨d, hd⟩ := hν2 q.1 q.2
          cases d
          · exact Or.inl hd.symm
          · exact Or.inr hd.symm

end Build

section Good

variable {F : Type} [CommRing F] {h b D J r m Uu AA A' N U1 ℓ : ℕ} {T : Tower h b D J r} {R : Routes T m Uu}
  {ch : Fin AA ↪ T.X 0} {FL : FlagLaws F T} {Pl : Place T ch A'}

/-- "Every possible outcome is good, by Theorem thm:laws(b), the triangle inequality over the tℓ layers, and λ ≥ 1." -/
theorem thm_tree_poss_good (hℓ : 0 < ℓ) (n : Fin AA → Fin AA → Fin (N + 1)) (o : (sys R FL Pl).N → Fin U1)
    (x : Fin (Fintype.card (Mv T R ch FL))) (hp : (Tow.plan R FL Pl N N U1).Poss n o ℓ x) :
    (Tow.plan R FL Pl N N U1).good n o x := by
  refine poss_good hℓ ?_
  obtain ⟨ι, hι⟩ := hp
  refine ⟨ι, fun ν => ?_⟩
  have h1 : (eN R FL Pl).symm ⟨eE R FL x, ν⟩ = ⟨x, ν⟩ := by
    rw [Equiv.symm_apply_eq]
    rfl
  unfold oo
  rw [h1]
  exact hι ν

end Good

section Program

variable {F : Type} [CommRing F] {h b D J r m Uu AA A' U0 U1 : ℕ} {T : Tower h b D J r}
variable {R : Routes T m Uu} {ch : Fin AA ↪ T.X 0} {FL : FlagLaws F T} {Pl : Place T ch A'} {lhat : ℕ}
variable {Inp ι : Type} {Dd Y p TM : ℕ} {inp : ι → Inp → Fin Dd} {H : Set (Inp → ℕ)}
variable {nI : Inp → Fin AA → Fin AA → Fin (U0 + 1)} {oI : Inp → (sys R FL Pl).N → Fin U1}

/-- The program of the tower plan, with the parents and the loads. -/
theorem tree_slp (hA : Alph Dd Y) (hB : Bnd R ch FL U0 U1 Y) (hB2 : Bnd2 R FL Pl U0 U1 Y TM) (hh : 0 < h) (hb : 0 < b)
    (hS : SlpN inp p H) (hn : ∀ a c, (fun x => ((nI x a c : Fin (U0 + 1)) : ℕ)) ∈ H)
    (ho : ∀ ν, (fun x => ((oI x ν : Fin U1) : ℕ)) ∈ H) (lhat : ℕ) :
    ∃ H', SlpN inp (p + Y ^ 16) H' ∧ Units nI oI lhat TM H' ∧
      HostOk hh (fun x => load R ch FL lhat (nn (nI x)) (oo R FL Pl (oI x))) H' ∧
      ∀ (j : ℕ) (_ : j ≤ J) (c : T.X j), (fun x => fb (lev (load R ch FL lhat (nn (nI x)) (oo R FL Pl (oI x)))) j c) ∈ H' := by
  have hR : Rng (nX nI) (oX oI : Inp → NM R FL (ch := ch) → ℕ) U0 U1 := rng
  have hS0 : SY inp Y p 0 H := by
    unfold SY
    rw [Nat.zero_mul, Nat.add_zero]
    exact hS
  have hb0 : Base (nX nI) (oX oI : Inp → NM R FL (ch := ch) → ℕ) H := ⟨hn, fun ν => ho _⟩
  obtain ⟨H1, s1, u1, f1⟩ := after_stage hA hB hR hb hS0 hb0 (lhat := lhat)
  obtain ⟨H2, s2, u2, f2⟩ := units_stage hA hB hB2 s1 f1
  obtain ⟨H3, s3, u3, f3⟩ := host_stage hh (L := fun x => load R ch FL lhat (nX nI x) (oX oI x)) hA hB s2
    (fun j i => u2 (f1.isMin j i))
  obtain ⟨H4, s4, u4, f4⟩ := fb_stage (L := fun x => load R ch FL lhat (nX nI x) (oX oI x)) hA hB
    (fun x τ => ld_le (hR.n x) (hR.o x) _ τ) s3 (fun τ => u3 (u2 (f1.load τ)))
  refine ⟨H4, ?_, (f2.weaken u3).weaken u4, fun j hj c c' => u4 (f3 j hj c c'), f4⟩
  refine SlpN.le hA.zero_lt ?_ s4
  have h3 := hA.three
  have h4 : 0 + 11 + 8 * Y + 9 + 1 + 1 ≤ Y ^ 4 := by
    have e1 : Y ^ 4 = Y ^ 3 * Y := by ring
    have e2 : 3 ^ 3 ≤ Y ^ 3 := Nat.pow_le_pow_left h3 3
    have e3 : 3 ^ 3 * Y ≤ Y ^ 3 * Y := Nat.mul_le_mul_right _ e2
    omega
  have h5 : (0 + 11 + 8 * Y + 9 + 1 + 1) * Y ^ 12 ≤ Y ^ 16 := by
    calc _ ≤ Y ^ 4 * Y ^ 12 := Nat.mul_le_mul_right _ h4
      _ = Y ^ 16 := by ring
  exact Nat.add_le_add_left h5 p

/-- Parents are computed: the indicator of "q is the parent of p". -/
theorem par_computed {U0' : ℕ} {n' : Inp → Fin AA → Fin AA → Fin (U0' + 1)} {o' : Inp → (sys R FL Pl).N → Fin U1}
    (hh : 0 < h) (hH : HostOk hh (fun x => load R ch FL U0' (nn (n' x)) (oo R FL Pl (o' x))) H) (a q : Fin (AA + A')) :
    (ind fun x => treePar R FL Pl hh (n' x) (o' x) a = q) ∈ H ∪ {(fun _ => 0), (fun _ => 1)} := by
  classical
  have hconst : ∀ P : Prop, (ind fun _ : Inp => P) ∈ H ∪ {(fun _ => 0), (fun _ => 1)} := by
    intro P
    by_cases hP : P
    · refine Or.inr (Or.inr (funext fun x => ?_))
      exact ind_true (P := fun _ : Inp => P) hP
    · refine Or.inr (Or.inl (funext fun x => ?_))
      exact ind_false (P := fun _ : Inp => P) hP
  rcases nd_cases (Pl.pt.symm a) with e | ⟨j, hj, c, e⟩
  · simp only [treePar, e, ndPar]
    exact hconst _
  simp only [treePar, e]
  by_cases hjJ : j < J
  · rcases nd_cases (Pl.pt.symm q) with eq | ⟨i, hi, c', eq⟩
    · have : ∀ x, ¬ (Pl.pt (ndPar hh (lev (load R ch FL U0' (nn (n' x)) (oo R FL Pl (o' x)))) (nd T j hj c)) = q) := by
        intro x hx
        have := congrArg Pl.pt.symm hx
        rw [Equiv.symm_apply_apply, eq] at this
        simp only [ndPar, nd, parN, dif_pos (show j + 1 ≤ J by omega)] at this
        exact absurd this (Option.some_ne_none _)
      rw [show (fun x => Pl.pt (ndPar hh (lev (load R ch FL U0' (nn (n' x)) (oo R FL Pl (o' x)))) (nd T j hj c)) = q) =
        fun _ => False from funext fun x => eq_false (this x)]
      exact hconst _
    · by_cases hij : i = j + 1
      · subst hij
        refine Or.inl ?_
        have e2 : (fun x => Pl.pt (ndPar hh (lev (load R ch FL U0' (nn (n' x)) (oo R FL Pl (o' x)))) (nd T j hj c)) = q) =
            fun x => hostj hh (lev (load R ch FL U0' (nn (n' x)) (oo R FL Pl (o' x)))) c = c' := by
          funext x
          rw [← Equiv.eq_symm_apply, eq]
          simp only [ndPar, nd, parN, dif_pos (show j + 1 ≤ J by omega)]
          simp
        rw [e2]
        exact hH j hjJ c c'
      · have : ∀ x, ¬ (Pl.pt (ndPar hh (lev (load R ch FL U0' (nn (n' x)) (oo R FL Pl (o' x)))) (nd T j hj c)) = q) := by
          intro x hx
          have := congrArg Pl.pt.symm hx
          rw [Equiv.symm_apply_apply, eq] at this
          have h1 := congrArg ndStage this
          rw [ndStage_par hh _ nd_ne_none] at h1
          exact hij h1.symm
        rw [show (fun x => Pl.pt (ndPar hh (lev (load R ch FL U0' (nn (n' x)) (oo R FL Pl (o' x)))) (nd T j hj c)) = q) =
          fun _ => False from funext fun x => eq_false (this x)]
        exact hconst _
  · have e2 : (fun x => Pl.pt (ndPar hh (lev (load R ch FL U0' (nn (n' x)) (oo R FL Pl (o' x)))) (nd T j hj c)) = q) =
        fun _ => Pl.pt none = q := by
      funext x
      simp only [ndPar, nd, parN, dif_neg (show ¬ j + 1 ≤ J by omega)]
    rw [e2]
    exact hconst _

end Program

section Numbers

theorem lg_two {M : ℕ} (hM : 2 ≤ M) : 2 ≤ lg M := by
  unfold lg
  have := Nat.log_pos (b := 2) (n := M) (by norm_num) hM
  omega

/-- A constant times a power is a higher power. -/
theorem const_mul_pow_le {L : ℕ} (hL : 2 ≤ L) {k e C : ℕ} (h : k + e ≤ C) : k * L ^ e ≤ L ^ C := by
  calc k * L ^ e ≤ L ^ k * L ^ e :=
        Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hL k))
    _ = L ^ (k + e) := (pow_add _ _ _).symm
    _ ≤ L ^ C := Nat.pow_le_pow_right (by omega) h

/-- The constant in front of the bounds for loads. -/
def cKap (c : ℕ) : ℕ := 2 * c * (c * (c * (2 * c + 1) ^ 7 * c * (1 + 2 * c ^ 2)))

theorem kapB_tree {c m X M J N : ℕ} (hX : X ≤ c * M) (hm : m ≤ c * (J + 1) ^ 7) (hJ : J + 1 ≤ (2 * c + 1) * lg M) :
    2 * c * kapB c m X N ≤ cKap c * (lg M ^ 7 * M * (N + M ^ 2)) := by
  have h1 : N + 2 * X ^ 2 ≤ (1 + 2 * c ^ 2) * (N + M ^ 2) := by
    have : X ^ 2 ≤ (c * M) ^ 2 := Nat.pow_le_pow_left hX 2
    nlinarith
  unfold kapB
  calc 2 * c * (c * (m * X * (N + 2 * X ^ 2))) ≤
      2 * c * (c * (c * ((2 * c + 1) ^ 7 * lg M ^ 7) * (c * M) * ((1 + 2 * c ^ 2) * (N + M ^ 2)))) := by
        have := m_le hm hJ
        gcongr
    _ = _ := by unfold cKap; ring

/-- The gain, as a power of M. -/
theorem gain_rpow {B A M X q : ℕ} (hq : 0 < q) (hM : 0 < M) (hX : M ≤ X) (h : B ^ q * X ^ 1 ≤ A ^ q) :
    (B : ℝ) ≤ (A : ℝ) * (M : ℝ) ^ (-(1 / (q : ℝ))) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ((B : ℝ) * (M : ℝ) ^ (1 / (q : ℝ))) ^ q ≤ (A : ℝ) ^ q := by
    rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / (q : ℝ))) q, ← Real.rpow_mul hM0.le,
      one_div_mul_cancel (by exact_mod_cast hq.ne'), Real.rpow_one]
    have h2 : B ^ q * M ≤ A ^ q := (Nat.mul_le_mul_left _ (by rwa [pow_one])).trans h
    exact_mod_cast h2
  have h3 := le_of_pow_le_pow_left₀ hq.ne' (Nat.cast_nonneg A) h1
  rw [Real.rpow_neg hM0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h3

/-- Powers of a constant times Z are powers of Z. -/
theorem const_pow_le {c Z a C : ℕ} (hZ : 2 ≤ Z) (h : (c + 4) * a ≤ C) : ((c + 3) * Z) ^ a ≤ Z ^ C := by
  calc ((c + 3) * Z) ^ a ≤ (Z ^ (c + 3) * Z) ^ a := by
        gcongr
        exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hZ _)
    _ = Z ^ ((c + 4) * a) := by rw [← pow_succ, ← pow_mul]
    _ ≤ Z ^ C := Nat.pow_le_pow_right (by omega) h

end Numbers

end Paper
