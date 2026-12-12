/- GID: D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Order
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/LadderCut4Order
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An order on disconnected ladder four-sets and exchanges at the two blocked targets. -/

import D5.S3.Combinatorics.Graph.LadderCut.LadderCut4Obstructions
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex

/-!
# An order on disconnected ladder four-sets

Compare the least vertex, then put the seam target last in its minimum block.
Compare the remaining four-sets in each block by their neighbors of the
minimum and the corresponding tail order. The two blocked targets admit
earlier exchanges using a vertex other than the blocked insertion.
-/

set_option autoImplicit false

namespace LadderBlockedFour

open HexFour (HasCut)

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- If the only possible insertion from an equal-sized cut were a blocked vertex,
the source cut itself would be one of the prohibited replacements. -/
private theorem exists_insertion_ne_of_blocked {S T : Finset V} {o : V}
    (hcard : S.card = T.card) (hne : S ≠ T) (hcut : HasCut G S) (hblocked : Blocked G T o) :
    ∃ w ∈ S \ T, w ≠ o := by
  classical
  by_contra! h
  have hST : ¬ S ⊆ T := fun hs => hne (Finset.eq_of_subset_of_card_le hs hcard.ge)
  have hTS : ¬ T ⊆ S := fun hs => hne (Finset.eq_of_subset_of_card_le hs hcard.le).symm
  obtain ⟨w, hwS, hwT⟩ := Finset.not_subset.mp hST
  obtain ⟨v, hvT, hvS⟩ := Finset.not_subset.mp hTS
  have hwo := h w (Finset.mem_sdiff.mpr ⟨hwS, hwT⟩)
  subst w
  have hsub : S ⊆ insert o (T.erase v) := by
    intro x hx
    by_cases hm : x ∈ T
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun he => hvS (he ▸ hx), hm⟩)
    · exact Finset.mem_insert.mpr (Or.inl (h x (Finset.mem_sdiff.mpr ⟨hx, hm⟩)))
  have hreplacement : (insert o (T.erase v)).card ≤ S.card := by
    rw [Finset.card_insert_of_notMem (fun hm => hwT (Finset.mem_of_mem_erase hm)),
      Finset.card_erase_of_mem hvT, hcard, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨v, hvT⟩)]
  have he := Finset.eq_of_subset_of_card_le hsub hreplacement
  exact hblocked v hvT (he ▸ hcut)

end LadderBlockedFour

namespace LadderRowFacts

section

open BipartiteLadder LadderBlockedFour

open HexFour (HasCut)

variable {n : ℕ} [NeZero n] (hn : 5 ≤ n) (twisted : Bool)

omit [NeZero n] in
theorem a1_lt_of_ne_initial {w : Vertex n} (ho : w ≠ a0 hn) (hp : w ≠ a1 hn) :
    snakeRank (a1 hn) < snakeRank w := by
  rw [snakeRank_a1]
  have h0 : snakeRank w ≠ 0 := fun h => ho (snakeRank_injective (h.trans (snakeRank_a0 hn).symm))
  have h1 : snakeRank w ≠ 1 := fun h => hp (snakeRank_injective (h.trans (snakeRank_a1 hn).symm))
  omega

private theorem a1_lt_seamMate : snakeRank (a1 hn) < snakeRank (seamMate hn twisted) := by
  cases twisted <;> simp [seamMate, rung, q_eq, snakeRank, a1] <;> omega

omit [NeZero n] in
theorem a1_lt_b0 : snakeRank (a1 hn) < snakeRank (b0 hn) := by
  change 1 < 2 * n - 1
  omega

private theorem b1_not_adj_seamMate : ¬ (rows hn twisted).Adj (b1 hn) (seamMate hn twisted) := by
  intro h
  have hc := columnsClose_of_adj hn twisted h.symm
  change columnsClose (q hn twisted).1 (b1 hn).1 at hc
  have hq := q_column hn twisted
  simp only [columnsClose] at hc
  change 1 = (q hn twisted).1.val ∨ 1 = (q hn twisted).1.val + 1 ∨
    (q hn twisted).1.val = 2 ∨ (1 = 0 ∧ (q hn twisted).1.val + 1 = n) ∨
    ((q hn twisted).1.val = 0 ∧ 1 + 1 = n) at hc
  omega

private theorem erase_b0_seamBlockedTarget :
    (seamBlockedTarget hn twisted).erase (b0 hn) = {a1 hn, q hn twisted, seamMate hn twisted} := by
  have hp : b0 hn ≠ a1 hn := by
    intro h
    have hc := congrArg (fun v : Vertex n => v.1) h
    exact a0_a1_col_ne hn hc
  have hq : b0 hn ≠ q hn twisted := by
    intro h
    have hc := congrArg (fun v : Vertex n => v.1) h
    exact a0_q_col_ne hn twisted hc
  have he : b0 hn ≠ seamMate hn twisted := by
    intro h
    have hc := congrArg (fun v : Vertex n => v.1) h
    exact a0_q_col_ne hn twisted hc
  ext x
  simp only [seamBlockedTarget, initialNeighbors, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_singleton]
  grind

private theorem pair_pair_hasCut {p w q e : Vertex n}
    (hqp : q ≠ p) (hqw : q ≠ w)
    (hpq : ¬ (rows hn twisted).Adj p q) (hpe : ¬ (rows hn twisted).Adj p e)
    (hwq : ¬ (rows hn twisted).Adj w q) (hwe : ¬ (rows hn twisted).Adj w e) :
    HasCut (rows hn twisted) {p, w, q, e} := by
  refine ⟨{p, w}, by simp [Finset.insert_subset_iff],
    ⟨p, by simp⟩, ⟨q, by simp [hqp, hqw]⟩, ?_⟩
  intro u hu v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hu with rfl | rfl <;> rcases hv.1 with he | he | he | he <;>
    first
    | exact (hv.2 (Or.inl he)).elim
    | exact (hv.2 (Or.inr he)).elim
    | simpa only [he] using hpq
    | simpa only [he] using hpe
    | simpa only [he] using hwq
    | simpa only [he] using hwe

/-- The minimum and the flag that places `E` last within its minimum block. -/
def exceptionalBlockKey (E T : Finset (Vertex n)) (hT : T.Nonempty) : ℕ ×ₗ ℕ :=
  toLex (Finset.min' (T.image snakeRank) (hT.image _), if T = E then 1 else 0)

omit [NeZero n] in
private theorem exceptionalBlockKey_eq (E T : Finset (Vertex n)) {p : Vertex n}
    (hp : p ∈ T) (hle : ∀ v ∈ T, snakeRank p ≤ snakeRank v) :
    exceptionalBlockKey E T ⟨p, hp⟩ = toLex (snakeRank p, if T = E then 1 else 0) := by
  have hnonempty : T.Nonempty := ⟨p, hp⟩
  have hmin : Finset.min' (T.image snakeRank) (hnonempty.image _) = snakeRank p := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
    · apply Finset.le_min'
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      exact hle v hv
  unfold exceptionalBlockKey
  rw [hmin]

private theorem repair_seam_target {w : Vertex n}
    (hw : w ∉ seamBlockedTarget hn twisted) (ho : w ≠ a0 hn) :
    let E := seamBlockedTarget hn twisted
    let U := insert w (E.erase (b0 hn))
    U.card = 4 ∧ ¬ ((rows hn twisted).induce (↑U : Set (Vertex n))).Connected ∧
      U \ E = {w} ∧
      ∃ hu : U.Nonempty, ∃ he : E.Nonempty,
        exceptionalBlockKey E U hu < exceptionalBlockKey E E he := by
  let E := seamBlockedTarget hn twisted
  let U := insert w (E.erase (b0 hn))
  let p := a1 hn
  let q' := q hn twisted
  let e := seamMate hn twisted
  have hu : U = {p, w, q', e} := by
    change insert w (E.erase (b0 hn)) = _
    rw [erase_b0_seamBlockedTarget, Finset.insert_comm]
  have hpE : p ∈ E := by simp [p, E, seamBlockedTarget, initialNeighbors]
  have hqE : q' ∈ E := by simp [q', E, seamBlockedTarget, initialNeighbors]
  have hrE : b0 hn ∈ E := by simp [E, seamBlockedTarget, initialNeighbors]
  have hwU : w ∈ U := Finset.mem_insert_self _ _
  have hpU : p ∈ U := by simp [hu]
  have hwp : w ≠ p := fun he => hw (he ▸ hpE)
  have hwq : w ≠ q' := fun he => hw (he ▸ hqE)
  have hqp : q' ≠ p := (a1_lt_q hn twisted).ne.symm ∘ congrArg snakeRank
  have hpq : ¬ (rows hn twisted).Adj p q' :=
    initialNeighbors_independent hn twisted (by simp [p, initialNeighbors]) (by simp [q', initialNeighbors])
  have hpe : ¬ (rows hn twisted).Adj p e := a1_not_adj_seamMate hn twisted
  have hpw : snakeRank p < snakeRank w := a1_lt_of_ne_initial hn ho hwp
  have hCut : HasCut (rows hn twisted) U := by
    rw [hu]
    by_cases ha : (rows hn twisted).Adj p w
    · rcases (later_adj_a1_iff hn twisted).mp ⟨hpw, ha⟩ with hc | hd
      · exact pair_pair_hasCut hn twisted hqp hwq.symm hpq hpe
          (hc ▸ a2_not_adj_exceptional_tail hn twisted (Or.inl rfl))
          (hc ▸ a2_not_adj_exceptional_tail hn twisted (Or.inr (Or.inl rfl)))
      · exact pair_pair_hasCut hn twisted hqp hwq.symm hpq hpe
          (hd ▸ fun h => q_not_adj_b1 hn twisted h.symm) (hd ▸ b1_not_adj_seamMate hn twisted)
    · refine isolated_hasCut hn twisted (by simp) (by simp) hwp ?_
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (rows hn twisted).loopless.irrefl _
      · exact ha
      · exact hpq
      · exact hpe
  have hcardE := (exceptional_targets hn twisted E (Or.inr rfl)).1
  have hcardU : U.card = 4 := by
    change (insert w (E.erase (b0 hn))).card = 4
    rw [Finset.card_insert_of_notMem (fun h => hw (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hrE, hcardE]
  have hdiff : U \ E = {w} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxU, hxE⟩ := Finset.mem_sdiff.mp hx
      rcases Finset.mem_insert.mp hxU with rfl | hr
      · exact Finset.mem_singleton_self _
      · exact (hxE (Finset.mem_of_mem_erase hr)).elim
    · intro hx
      rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_sdiff.mpr ⟨hwU, hw⟩
  have hUNE : U ≠ E := fun he => hw (show w ∈ E from he ▸ hwU)
  have hleE (v : Vertex n) (hv : v ∈ E) : snakeRank p ≤ snakeRank v := by
    simp only [E, seamBlockedTarget, initialNeighbors, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact (a1_lt_seamMate hn twisted).le
    · exact le_rfl
    · exact (a1_lt_q hn twisted).le
    · exact (a1_lt_b0 hn).le
  have hleU (v : Vertex n) (hv : v ∈ U) : snakeRank p ≤ snakeRank v := by
    rcases Finset.mem_insert.mp hv with rfl | he
    · exact hpw.le
    · exact hleE _ (Finset.mem_of_mem_erase he)
  refine ⟨hcardU, (hasCut_iff_induce_disconnected _ ⟨p, hpU⟩).mp hCut,
    hdiff, ⟨p, hpU⟩, ⟨p, hpE⟩, ?_⟩
  rw [exceptionalBlockKey_eq E U hpU hleU, exceptionalBlockKey_eq E E hpE hleE,
    ite_eq_right hUNE, ite_eq_left rfl, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, Nat.zero_lt_succ 0⟩

/-- Every other disconnected four-set supplies an exchange into the seam target.
The replacement keeps its minimum and precedes it by the block's last-set flag. -/
private theorem exchange_into_seam_target {S : Finset (Vertex n)}
    (hS : S.card = 4) (hne : S ≠ seamBlockedTarget hn twisted)
    (hdis : ¬ ((rows hn twisted).induce (↑S : Set (Vertex n))).Connected) :
    let E := seamBlockedTarget hn twisted
    ∃ w ∈ S \ E,
      let U := insert w (E.erase (b0 hn))
      U.card = 4 ∧ ¬ ((rows hn twisted).induce (↑U : Set (Vertex n))).Connected ∧
        U \ E = {w} ∧
        ∃ hu : U.Nonempty, ∃ he : E.Nonempty,
          exceptionalBlockKey E U hu < exceptionalBlockKey E E he := by
  let E := seamBlockedTarget hn twisted
  obtain ⟨hE, _, ho, hOnly⟩ := exceptional_targets hn twisted E (Or.inr rfl)
  have hNonempty : S.Nonempty := Finset.card_pos.mp (by rw [hS]; decide)
  have hCut := (hasCut_iff_induce_disconnected _ hNonempty).mpr hdis
  obtain ⟨w, hw, hwo⟩ :=
    exists_insertion_ne_of_blocked _ (hS.trans hE.symm) hne hCut ((hOnly _ ho).mpr rfl)
  exact ⟨w, hw, repair_seam_target hn twisted (Finset.mem_sdiff.mp hw).2 hwo⟩

end

end LadderRowFacts

namespace LadderBlockedFour

open HexFour (minimumNeighbors)

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- Tail vertices with an edge to the neighbors of the minimum. -/
noncomputable def blockContacts (u : V) (T : Finset V) : Finset V := by
  classical
  let C := minimumNeighbors G u T
  exact (T.erase u \ C).filter fun v => ∃ b ∈ C, G.Adj b v

/-- The neighbor count, sorted neighbor ranks, and contact count in a block.
The four-cut order compares these before comparing the individual tail ranks. -/
noncomputable def neighborContactKey (rank : V → ℕ) (u : V) (T : Finset V) :
    ℕ ×ₗ (List ℕ ×ₗ ℕ) :=
  let C := minimumNeighbors G u T
  toLex (C.card, toLex ((C.image rank).sort, (blockContacts G u T).card))

open Classical in
theorem blockContacts_of_singleton {u b : V} {T : Finset V}
    (h : minimumNeighbors G u T = {b}) :
    blockContacts G u T = T.filter (fun v => v ≠ u ∧ v ≠ b ∧ G.Adj b v) := by
  classical
  ext x
  simp only [blockContacts, h, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase,
    Finset.mem_singleton]
  grind

end LadderBlockedFour

namespace LadderRowFacts

section

open BipartiteLadder LadderBlockedFour
open HexFour (minimumNeighbors)

open HexFour (HasCut)

variable {n : ℕ} [NeZero n] (hn : 5 ≤ n) (twisted : Bool)

local notation "G" => rows hn twisted
local notation "o" => a0 hn
local notation "p" => a1 hn
local notation "c" => a2 hn
local notation "d" => b1 hn
local notation "r" => b0 hn
local notation "s" => q hn twisted
local notation "e" => seamMate hn twisted
local notation "D" => firstBlockedTarget hn twisted
local notation "E" => seamBlockedTarget hn twisted

omit [NeZero n] in
def snakeMinimum (T : Finset (Vertex n)) (hT : T.Nonempty) : Vertex n :=
  letI := LinearOrder.lift' (snakeRank (n := n)) snakeRank_injective
  T.min' hT

omit [NeZero n] in
theorem snakeMinimum_eq {T : Finset (Vertex n)} {u : Vertex n} (hu : u ∈ T)
    (hle : ∀ y ∈ T, snakeRank u ≤ snakeRank y) : snakeMinimum T ⟨u, hu⟩ = u := by
  let := LinearOrder.lift' (snakeRank (n := n)) snakeRank_injective
  exact (Finset.min'_eq_iff _ _ _).mpr ⟨hu, hle⟩

/-- The minimum and the last-set flag take priority over the local comparison
by neighbor count, sorted neighbors, and contact count. -/
noncomputable def fourCutOrderPrefix (T : Finset (Vertex n)) (hT : T.Nonempty) :
    (ℕ ×ₗ ℕ) ×ₗ (ℕ ×ₗ (List ℕ ×ₗ ℕ)) :=
  toLex (exceptionalBlockKey E T hT, neighborContactKey G snakeRank (snakeMinimum T hT) T)

theorem replacement_card_and_sdiff {V : Type*} [DecidableEq V] {T : Finset V}
    {w v : V} (hw : w ∉ T) (hv : v ∈ T) :
    let U := insert w (T.erase v)
    U.card = T.card ∧ U \ T = {w} := by
  dsimp only
  constructor
  · rw [Finset.card_insert_of_notMem (fun hm => hw (Finset.mem_of_mem_erase hm)),
      Finset.card_erase_of_mem hv, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨v, hv⟩)]
  · rw [Finset.insert_sdiff_of_notMem _ hw, Finset.sdiff_eq_empty_iff_subset.mpr
      (Finset.erase_subset _ _)]
    simp

/-- Every outside insertion except the first ladder vertex can be repaired
at the first blocked target by a swap that preserves its minimum. -/
private theorem exchange_into_first_target_of_vertex {w : Vertex n} (hw : w ∉ D) (hwo : w ≠ o) :
    ∃ v ∈ D,
      let U := insert w ((D).erase v)
      U.card = 4 ∧ ¬ ((G).induce (↑U : Set (Vertex n))).Connected ∧ U \ D = {w} ∧
        p ∈ U ∧ (∀ y ∈ U, snakeRank p ≤ snakeRank y) ∧
        ∃ hu : U.Nonempty, ∃ hd : (D).Nonempty,
          fourCutOrderPrefix hn twisted U hu < fourCutOrderPrefix hn twisted D hd := by
  classical
  have hD : D = {d, p, s, r} := rfl
  have hE : E = {e, p, s, r} := rfl
  obtain ⟨hcardD, _, hoD, _⟩ := exceptional_targets hn twisted D (Or.inl rfl)
  have hdD : d ∈ D := by simp [hD]
  have hpD : p ∈ D := by simp [hD]
  have hrD : r ∈ D := by simp [hD]
  have heE : e ∈ E := by simp [hE]
  have hrE : r ∈ E := by simp [hE]
  have hwp : w ≠ p := fun h => hw (h ▸ hpD)
  have hwr : w ≠ r := fun h => hw (h ▸ hrD)
  have hwd : w ≠ d := fun h => hw (h ▸ hdD)
  have hpw := a1_lt_of_ne_initial hn hwo hwp
  have hps : ¬ (G).Adj p s :=
    initialNeighbors_independent hn twisted (by simp [initialNeighbors]) (by simp [initialNeighbors])
  have hpr : ¬ (G).Adj p r :=
    initialNeighbors_independent hn twisted (by simp [initialNeighbors]) (by simp [initialNeighbors])
  have hsr : ¬ (G).Adj s r :=
    initialNeighbors_independent hn twisted (by simp [initialNeighbors]) (by simp [initialNeighbors])
  have hpd : (G).Adj p d := ((later_adj_a1_iff hn twisted).mpr (Or.inr rfl)).2
  have hdr : (G).Adj d r := by
    have hm : d ∈ (G).commonNeighbors p r := by
      rw [commonNeighbors_a1_b0]
      exact Set.mem_insert_of_mem _ rfl
    exact hm.2.symm
  have hds : ¬ (G).Adj d s := fun ha => q_not_adj_b1 hn twisted ha.symm
  have hpe : ¬ (G).Adj p e := a1_not_adj_seamMate hn twisted
  have hde : ¬ (G).Adj d e := b1_not_adj_seamMate hn twisted
  have hsp : s ≠ p := (a1_lt_q hn twisted).ne.symm ∘ congrArg snakeRank
  have hdp : d ≠ p := hpd.ne.symm
  have hsd : s ≠ d := fun he => hps (he.symm ▸ hpd)
  have hrp : r ≠ p := by
    intro h
    have := congrArg Prod.snd h
    contradiction
  have hrd : r ≠ d := hdr.ne.symm
  have hrs : r ≠ s := by
    intro h
    exact hds (h ▸ hdr)
  have heCommon : e ∈ (G).commonNeighbors s r := by
    rw [commonNeighbors_q_b0]
    exact Set.mem_insert_of_mem _ rfl
  have hse : (G).Adj s e := heCommon.1
  have her : (G).Adj e r := heCommon.2.symm
  have heD : e ∉ D := by
    intro hem
    rcases (show e = d ∨ e = p ∨ e = s ∨ e = r from by simpa [hD] using hem) with
      he | he | he | he
    · exact (show ¬ (G).Adj p d from by simpa only [he] using hpe) hpd
    · exact hpr (by simpa only [he] using her)
    · exact hse.ne he.symm
    · exact her.ne he
  have hDE : D ≠ E := fun he => heD (he.symm ▸ heE)
  have hCD : minimumNeighbors G p D = {d} := by
    simp [minimumNeighbors, Finset.filter_insert, Finset.filter_singleton, hD, hpd, hps, hpr]
  have hHD : blockContacts G p D = {r} := by
    rw [blockContacts_of_singleton G hCD]
    simp [hD, Finset.filter_insert, Finset.filter_singleton, hrp, hrd, hdr, hds]
  have hkeyD : neighborContactKey G snakeRank p D = toLex (1, toLex ([snakeRank d], 1)) := by
    simp [neighborContactKey, hCD, hHD]
  have finish (v : Vertex n) (hv : v ∈ D) (hvp : v ≠ p)
      (hneq : insert w ((D).erase v) ≠ E)
      (hcut : HasCut G (insert w ((D).erase v)))
      (hkey : neighborContactKey G snakeRank p (insert w ((D).erase v)) <
        neighborContactKey G snakeRank p D) :
      let U := insert w ((D).erase v)
      U.card = 4 ∧ ¬ ((G).induce (↑U : Set (Vertex n))).Connected ∧ U \ D = {w} ∧
        p ∈ U ∧ (∀ y ∈ U, snakeRank p ≤ snakeRank y) ∧
        ∃ hu : U.Nonempty, ∃ hd : (D).Nonempty,
          fourCutOrderPrefix hn twisted U hu < fourCutOrderPrefix hn twisted D hd := by
    let U := insert w ((D).erase v)
    have hpU : p ∈ U := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvp.symm, hpD⟩)
    have hoU : o ∉ U := by simp [U, hwo.symm, Finset.mem_erase, hoD]
    have min_of (T : Finset (Vertex n)) (hoT : o ∉ T) (y : Vertex n) (hy : y ∈ T) :
        snakeRank p ≤ snakeRank y := by
      by_cases hyp : y = p
      · exact hyp ▸ le_rfl
      · exact (a1_lt_of_ne_initial hn (fun h => hoT (h ▸ hy)) hyp).le
    obtain ⟨hcard, hdiff⟩ := replacement_card_and_sdiff hw hv
    refine ⟨hcard.trans hcardD, (hasCut_iff_induce_disconnected G ⟨p, hpU⟩).mp hcut,
      hdiff, hpU, min_of U hoU, ⟨p, hpU⟩, ⟨p, hpD⟩, ?_⟩
    unfold fourCutOrderPrefix
    rw [snakeMinimum_eq hpU (min_of U hoU), snakeMinimum_eq hpD (min_of D hoD),
      Prod.Lex.toLex_lt_toLex]
    refine Or.inr ⟨?_, hkey⟩
    rw [exceptionalBlockKey_eq E U hpU (min_of U hoU),
      exceptionalBlockKey_eq E D hpD (min_of D hoD), ite_eq_right hneq, ite_eq_right hDE]
  by_cases hwe : w = e
  · have hU : insert w ((D).erase r) = {p, d, s, w} := by
      ext x
      simp only [hD, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      grind
    refine ⟨r, hrD, finish r hrD hrp ?_ ?_ ?_⟩
    · intro heq
      have : r ∈ insert w ((D).erase r) := heq ▸ hrE
      simp [hwr.symm] at this
    · rw [hU]
      exact pair_pair_hasCut hn twisted hsp hsd hps
        (hwe ▸ hpe) hds (hwe ▸ hde)
    · have hC : minimumNeighbors G p {p, d, s, w} = {d} := by
        simp [minimumNeighbors, Finset.filter_insert, Finset.filter_singleton, hpd, hps, hwe ▸ hpe]
      have hH : blockContacts G p {p, d, s, w} = ∅ := by
        rw [blockContacts_of_singleton G hC]
        simp [Finset.filter_insert, Finset.filter_singleton, hds, hwe ▸ hde]
      rw [hU, hkeyD]
      simp [neighborContactKey, hC, hH, Prod.Lex.toLex_lt_toLex]
  · have hU : insert w ((D).erase d) = {p, w, s, r} := by
      ext x
      simp only [hD, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      grind
    have hneq : insert w ((D).erase d) ≠ E := by
      intro heq
      have : e ∈ insert w ((D).erase d) := heq ▸ heE
      rw [Finset.mem_insert, Finset.mem_erase] at this
      rcases this with hew | ⟨_, heD_mem⟩
      · exact hwe hew.symm
      · exact heD heD_mem
    have hswap :
        HasCut G {p, w, s, r} ∧
          neighborContactKey G snakeRank p {p, w, s, r} < neighborContactKey G snakeRank p D := by
      rw [hkeyD]
      by_cases hpwAdj : (G).Adj p w
      · have hwc := ((later_adj_a1_iff hn twisted).mp ⟨hpw, hpwAdj⟩).resolve_right hwd
        have hC : minimumNeighbors G p {p, w, s, r} = {w} := by
          simp [minimumNeighbors, Finset.filter_insert, Finset.filter_singleton, hpwAdj, hps, hpr]
        have hrank : snakeRank w < snakeRank d := by
          rw [hwc, snakeRank_a2]
          change 2 < 2 * n - 1 - 1
          omega
        constructor
        · refine isolated_hasCut hn twisted (i := s) (x := p) (by simp) (by simp) hsp.symm ?_
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact fun ha => hps ha.symm
          · exact fun ha => a2_not_adj_exceptional_tail hn twisted (Or.inl rfl) (hwc ▸ ha.symm)
          · exact (G).loopless.irrefl _
          · exact hsr
        · unfold neighborContactKey
          simp only [hC, Finset.card_singleton, Finset.image_singleton, Finset.sort_singleton,
            Prod.Lex.toLex_lt_toLex]
          exact Or.inr ⟨trivial, Or.inl (List.Lex.rel hrank)⟩
      · have hC : minimumNeighbors G p {p, w, s, r} = ∅ := by
          simp [minimumNeighbors, Finset.filter_insert, Finset.filter_singleton, hpwAdj, hps, hpr]
        constructor
        · refine isolated_hasCut hn twisted (i := p) (x := w) (by simp) (by simp) hwp ?_
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact (G).loopless.irrefl _
          · exact hpwAdj
          · exact hps
          · exact hpr
        · unfold neighborContactKey
          simp only [hC, Finset.card_empty, Prod.Lex.toLex_lt_toLex]
          exact Or.inl Nat.zero_lt_one
    rw [← hU] at hswap
    exact ⟨d, hdD, finish d hdD hdp hneq hswap.1 hswap.2⟩

/-- Every other disconnected four-set supplies an exchange into the first
blocked target. The witness preserves the minimum and strictly decreases
the order prefix, so any refinement by tail ranks gives the same comparison. -/
theorem exchange_into_first_target {S : Finset (Vertex n)}
    (hS : S.card = 4) (hne : S ≠ D) (hdis : ¬ ((G).induce (↑S : Set (Vertex n))).Connected) :
    ∃ w ∈ S \ D, ∃ v ∈ D,
      let U := insert w ((D).erase v)
      U.card = 4 ∧ ¬ ((G).induce (↑U : Set (Vertex n))).Connected ∧ U \ D = {w} ∧
        p ∈ U ∧ (∀ y ∈ U, snakeRank p ≤ snakeRank y) ∧
        ∃ hu : U.Nonempty, ∃ hd : (D).Nonempty,
          fourCutOrderPrefix hn twisted U hu < fourCutOrderPrefix hn twisted D hd := by
  obtain ⟨hD, _, ho, hOnly⟩ := exceptional_targets hn twisted D (Or.inl rfl)
  have hnonempty : S.Nonempty := Finset.card_pos.mp (by rw [hS]; decide)
  obtain ⟨w, hw, hwo⟩ := exists_insertion_ne_of_blocked G (hS.trans hD.symm) hne
    ((hasCut_iff_induce_disconnected G hnonempty).mpr hdis) ((hOnly _ ho).mpr rfl)
  exact ⟨w, hw, exchange_into_first_target_of_vertex hn twisted (Finset.mem_sdiff.mp hw).2 hwo⟩

end

end LadderRowFacts

namespace LadderRowFacts

section

open BipartiteLadder LadderBlockedFour HexFour

variable {n : ℕ} [NeZero n] (hn : 5 ≤ n) (twisted : Bool)

local notation "G" => rows hn twisted
local notation "o" => a0 hn
local notation "p" => a1 hn
local notation "c" => a2 hn
local notation "d" => b1 hn
local notation "r" => b0 hn
local notation "s" => q hn twisted
local notation "e" => seamMate hn twisted
local notation "D" => firstBlockedTarget hn twisted
local notation "E" => seamBlockedTarget hn twisted

@[instance_reducible]
def snakeOrder (n : ℕ) : LinearOrder (Vertex n) :=
  orderWithDecidableEq (LinearOrder.lift' snakeRank snakeRank_injective) inferInstance

local instance : LinearOrder (Vertex n) := snakeOrder n
local instance : PartialOrder (Vertex n) := (snakeOrder n).toPartialOrder
local instance : Preorder (Vertex n) := (snakeOrder n).toPreorder
local instance : LT (Vertex n) := (snakeOrder n).toLT
local instance : LE (Vertex n) := (snakeOrder n).toLE

local notation "Fours" => DisconnectedSet G 4

def flag (T : Finset (Vertex n)) : ℕ := if T = E then 1 else 0

noncomputable def key (T : Fours) :
    (Vertex n ×ₗ ℕ) ×ₗ BlockKey (Vertex n) :=
  toLex (toLex (fourMinimum T, flag hn twisted T.val),
    blockKey G (fourMinimum T) T.val)

private theorem key_injective : Function.Injective (key hn twisted) := by
  intro S T h
  obtain ⟨hFront, hBlock⟩ := Prod.mk.inj (toLex.injective h)
  have hMin : fourMinimum S = fourMinimum T :=
    congrArg (fun k => (ofLex k).1) hFront
  have huS := hMin ▸ fourMinimum_mem S
  rw [hMin] at hBlock
  exact Subtype.ext (eq_of_blockKey_eq G huS (fourMinimum_mem T) hBlock)

theorem exceptionalBlockKey_lt_iff {S T : Fours} :
    exceptionalBlockKey E S.val (fourNonempty S) <
      exceptionalBlockKey E T.val (fourNonempty T) ↔
    (toLex (fourMinimum S, flag hn twisted S.val) : Vertex n ×ₗ ℕ) <
      toLex (fourMinimum T, flag hn twisted T.val) := by
  have min_rank (U : Fours) :
      (U.val.image snakeRank).min' ((fourNonempty U).image _) = snakeRank (fourMinimum U) := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (fourMinimum_mem U))
    · apply Finset.le_min'
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.min'_le _ _ hv
  simp only [exceptionalBlockKey, flag, min_rank, Prod.Lex.toLex_lt_toLex,
    snakeRank_injective.eq_iff]
  rfl

theorem key_lt_of_min_lt {S T : Fours} (hlt : fourMinimum S < fourMinimum T) :
    key hn twisted S < key hn twisted T :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)))

private theorem key_lt_of_same_min {S T : Fours}
    (hMin : fourMinimum S = fourMinimum T) (hS : S.val ≠ E) (hT : T.val ≠ E)
    (hBefore : SameMinimumBefore G (fourMinimum T) S.val T.val) :
    key hn twisted S < key hn twisted T := by
  simp only [key, hMin, flag, ite_eq_right hS, ite_eq_right hT, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨trivial, (blockKey_lt_iff G _ _ _).mpr hBefore⟩

theorem key_split {S T : Fours} (h : key hn twisted S < key hn twisted T) :
    fourMinimum S < fourMinimum T ∨ fourMinimum S = fourMinimum T ∧
      (flag hn twisted S.val < flag hn twisted T.val ∨
        flag hn twisted S.val = flag hn twisted T.val ∧
          SameMinimumBefore G (fourMinimum T) S.val T.val) := by
  simp only [key, Prod.Lex.toLex_lt_toLex] at h
  rcases h with (hlt | ⟨heq, hflag⟩) | ⟨hFront, hBlock⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Or.inl hflag⟩
  · obtain ⟨heq, hflag⟩ := Prod.mk.inj (toLex.injective hFront)
    rw [heq] at hBlock
    exact Or.inr ⟨heq, Or.inr ⟨hflag, (blockKey_lt_iff G _ _ _).mp hBlock⟩⟩

def KeyExchange (S T : Fours) : Prop :=
  ∃ U : Fours, key hn twisted U < key hn twisted T ∧
    ∃ w ∈ S.val \ T.val, U.val \ T.val = {w}

theorem use_same_min {S T : Fours} {u : Vertex n}
    (huS : fourMinimum S = u) (huT : fourMinimum T = u) (hT : T.val ≠ E)
    {U : Fours} (huU : u ∈ U.val) (hsub : U.val ⊆ S.val ∪ T.val) (hU : U.val ≠ E)
    (hBefore : SameMinimumBefore G u U.val T.val)
    {w : Vertex n} (hw : w ∈ S.val \ T.val) (hdiff : U.val \ T.val = {w}) :
    KeyExchange hn twisted S T := by
  have hMin := fourMinimum_eq huU (fun y hy => by
    rcases Finset.mem_union.mp (hsub hy) with hyS | hyT
    · rw [← huS]
      exact Finset.min'_le _ _ hyS
    · rw [← huT]
      exact Finset.min'_le _ _ hyT)
  exact ⟨U, key_lt_of_same_min hn twisted (hMin.trans huT.symm) hU hT
    (huT.symm ▸ hBefore), w, hw, hdiff⟩

theorem exchange_at_seam {S T : Fours} (hT : T.val = E) (hne : S.val ≠ T.val) :
    KeyExchange hn twisted S T := by
  obtain ⟨w, hw, hcard, hcut, hdiff, hu, ht, hlt⟩ :=
    exchange_into_seam_target hn twisted S.property.1 (hT ▸ hne) S.property.2
  let U : Fours := ⟨_, hcard, hcut⟩
  refine ⟨U, Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_), w, ?_, ?_⟩
  · apply (exceptionalBlockKey_lt_iff hn twisted).mp
    simpa only [U, hT] using hlt
  · simpa only [hT] using hw
  · simpa only [U, hT] using hdiff

/-- The order by snake minimum, with the seam target last in its minimum block. -/
@[irreducible]
noncomputable def fourCutOrder : LinearOrder (DisconnectedSet (rowGraph n twisted (by omega)) 4) :=
  LinearOrder.lift' (key hn twisted) (key_injective hn twisted)

end

end LadderRowFacts

namespace HexFour


variable {V : Type*} [LinearOrder V] (G : SimpleGraph V)

/-- All exchanges with a fixed neighbor subset of the common minimum. -/
theorem exchange_same_neighbors_preserving {u : V} {S T : DisconnectedSet G 4}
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
        (by omega) (FirstDifference.ne hpq) (by omega)
      exact ⟨S, huS, Finset.subset_union_left, hC, Or.inr (Or.inr ⟨hC, Or.inl ⟨hnotOne, hpq⟩⟩),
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

/-- The two-neighbor exchange needs only a local condition on the two
neighbors and the two tail vertices. -/
theorem exchange_two_neighbors_local {u x : V} {S T : DisconnectedSet G 4}
    (huT : u ∈ T.val) (hTwo : (minimumNeighbors G u T.val).card = 2)
    (hx : x ∈ minimumTail G u S.val \ minimumTail G u T.val) (hLocal : ∀ b c y, b ∈ minimumNeighbors G u T.val →
      c ∈ minimumNeighbors G u T.val → b ≠ c → y ∈ minimumTail G u T.val →
      ¬ (G.Adj b x ∧ G.Adj c x ∧ G.Adj x y)) :
    ∃ v ∈ minimumNeighbors G u T.val,
      ¬ (G.induce (↑(insert x (T.val.erase v)) : Set V)).Connected := by
  classical
  obtain ⟨b, c, hbc, hPair⟩ := Finset.card_eq_two.mp hTwo
  have hb : b ∈ minimumNeighbors G u T.val := by simp [hPair]
  have hc : c ∈ minimumNeighbors G u T.val := by simp [hPair]
  obtain ⟨hbT, hub⟩ := (mem_minimumNeighbors G).mp hb
  obtain ⟨hcT, huc⟩ := (mem_minimumNeighbors G).mp hc
  have hCards := minimum_part_cards G huT
  obtain ⟨y, hTail⟩ := Finset.card_eq_one.mp
    (show (minimumTail G u T.val).card = 1 by omega)
  have hy : y ∈ minimumTail G u T.val := by simp [hTail]
  obtain ⟨hyT, hyu, huy⟩ := (mem_minimumTail G).mp hy
  obtain ⟨hxS, hxu, hux⟩ := (mem_minimumTail G).mp (Finset.mem_sdiff.mp hx).1
  have hxT : x ∉ T.val := fun h => (Finset.mem_sdiff.mp hx).2
    ((mem_minimumTail G).mpr ⟨h, hxu, hux⟩)
  have hby : b ≠ y := fun h => huy (h ▸ hub)
  have hcy : c ≠ y := fun h => huy (h ▸ huc)
  have hShape : T.val = {u, b, c, y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, huT, hbT, hcT, hyT]
    · rw [T.property.1, Finset.card_eq_four.mpr
        ⟨u, b, c, y, hub.ne, huc.ne, hyu.symm, hbc, hby, hcy, rfl⟩]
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

end HexFour
