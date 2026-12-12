/- GID: D5/S3/Combinatorics/Graph/CutComplex/FourCutShelling
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CutComplex/FourCutShelling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four-cut shellability for finite simple graphs of maximum degree at most three with no four-cycle. -/

import D5.S3.Combinatorics.Graph.CutComplex.FourSameMinimum
import Mathlib.Combinatorics.Colex

/-!
# Shellability of the four-cut complex

The deleted sets are ordered by their least vertex, then by neighbor count,
neighbor subset, and tail. The comparison within each minimum block agrees
with the relation used by the same-minimum exchanges.
-/

set_option autoImplicit false

namespace HexFour

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

omit [DecidableEq V] in
private theorem connected_of_root {H : SimpleGraph V} (root : V)
    (reaches : ∀ v, H.Reachable root v) : H.Connected where
  preconnected u v := (reaches u).symm.trans (reaches v)
  nonempty := ⟨root⟩

/-- A bipartition of `T` into two nonempty sides with no crossing edge. -/
private def HasCut (T : Finset V) : Prop :=
  ∃ A ⊆ T, A.Nonempty ∧ (T \ A).Nonempty ∧
    ∀ u ∈ A, ∀ v ∈ T \ A, ¬ G.Adj u v

/-- A nontrivial partition with no crossing edge gives a disconnected induced graph. -/
private theorem disconnected_of_hasCut {T : Finset V} :
    HasCut G T → ¬ (G.induce (↑T : Set V)).Connected := by
  classical
  let H := G.induce (↑T : Set V)
  rintro ⟨A, hAT, ⟨a, ha⟩, ⟨b, hb⟩, hCross⟩ hConn
  let a' : (↑T : Set V) := ⟨a, hAT ha⟩
  let b' : (↑T : Set V) := ⟨b, (Finset.mem_sdiff.mp hb).1⟩
  have staysOnSide {u v : (↑T : Set V)} (h : Relation.ReflTransGen H.Adj u v) :
      u.val ∈ A → v.val ∈ A := by
    induction h with
    | refl => exact id
    | @tail x y _ hxy ih =>
      intro hu
      by_contra hy
      exact hCross x.val (ih hu) y.val (Finset.mem_sdiff.mpr ⟨y.property, hy⟩)
        (show G.Adj x.val y.val from hxy)
  exact (Finset.mem_sdiff.mp hb).2 (staysOnSide
    ((SimpleGraph.reachable_iff_reflTransGen (G := H) a' b').mp (hConn a' b')) ha)
omit [DecidableEq V] in
private theorem induced_reachable_of_adj {T : Finset V} {u v : V}
    (hu : u ∈ T) (hv : v ∈ T) (h : G.Adj u v) :
    (G.induce (↑T : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  (show (G.induce (↑T : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h).reachable

/-- If all insertions of a fresh vertex into a disconnected four-set give
connected replacements, it sees the entire set or lies on a four-cycle. -/
private theorem all_adj_or_fourCycle_of_blocked {T : Finset V} {w : V}
    (hT : T.card = 4) (hDisconnected : ¬ (G.induce (↑T : Set V)).Connected)
    (hw : w ∉ T)
    (hConnected : ∀ v ∈ T, (G.induce (↑(insert w (T.erase v)) : Set V)).Connected) :
    (∀ y ∈ T, G.Adj w y) ∨ ¬ NoFourCycle G := by
  classical
  by_cases hAll : ∀ y ∈ T, G.Adj w y
  · exact Or.inl hAll
  right
  intro hNoFour
  -- A surviving vertex has a neighbor in every replacement.
  have neighborAfterDeleting {y v : V} (hy : y ∈ T) (hyv : y ≠ v) (hv : v ∈ T) :
      G.Adj y w ∨ ∃ z ∈ T, z ≠ v ∧ G.Adj y z := by
    let U := insert w (T.erase v)
    let y' : (↑U : Set V) :=
      ⟨y, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyv, hy⟩)⟩
    let w' : (↑U : Set V) := ⟨w, Finset.mem_insert_self _ _⟩
    have hne : y' ≠ w' := by
      intro h
      have hyw : y = w := congrArg Subtype.val h
      exact hw (hyw ▸ hy)
    obtain ⟨z, hz⟩ := (hConnected v hv y' w').nonempty_neighborSet_left hne
    have hyz : G.Adj y z.val := hz
    rcases Finset.mem_insert.mp (show z.val ∈ U from z.property) with hzw | hzErase
    · exact Or.inl (hzw ▸ hyz)
    · obtain ⟨hzv, hzT⟩ := Finset.mem_erase.mp hzErase
      exact Or.inr ⟨z.val, hzT, hzv, hyz⟩
  obtain ⟨x, hxMissing⟩ := not_forall.mp hAll
  have hx : x ∈ T := by
    by_contra h
    exact hxMissing (fun hx => (h hx).elim)
  have hwx : ¬ G.Adj w x := fun h => hxMissing (fun _ => h)
  have hxw : ¬ G.Adj x w := fun h => hwx h.symm
  have hErase : (T.erase x).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hx, hT]
    decide)
  obtain ⟨v, hv⟩ := hErase
  obtain ⟨hvx, hvT⟩ := Finset.mem_erase.mp hv
  obtain ⟨a, ha, _, hxa⟩ := (neighborAfterDeleting hx hvx.symm hvT).resolve_left hxw
  obtain ⟨b, hb, hba, hxb⟩ := (neighborAfterDeleting hx hxa.ne ha).resolve_left hxw
  have hTriple : ({x, a, b} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, a, b, hxa.ne, hxb.ne, hba.symm, rfl⟩
  have hLt : ({x, a, b} : Finset V).card < T.card := by
    rw [hTriple, hT]
    decide
  obtain ⟨i, hi⟩ := Finset.sdiff_nonempty_of_card_lt_card hLt
  obtain ⟨hiT, hiTriple⟩ := Finset.mem_sdiff.mp hi
  have hEq : T = {i, x, a, b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, hiT, hx, ha, hb,
        and_self]
    · rw [Finset.card_insert_of_notMem hiTriple, hTriple, hT]
  have inTriple {y : V} (hy : y ∈ T) (hyi : y ≠ i) :
      (G.induce (↑T : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    have hCases : y = i ∨ y = x ∨ y = a ∨ y = b := by
      simpa only [hEq, Finset.mem_insert, Finset.mem_singleton] using hy
    rcases hCases.resolve_left hyi with rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact induced_reachable_of_adj G hx hy hxa
    · exact induced_reachable_of_adj G hx hy hxb
  have hIsolate (y : V) (hy : y ∈ T) : ¬ G.Adj i y := by
    intro hiy
    apply hDisconnected
    refine connected_of_root ⟨x, hx⟩ ?_
    rintro ⟨z, hz⟩
    by_cases hzi : z = i
    · subst z
      exact (inTriple hy hiy.ne.symm).trans (induced_reachable_of_adj G hy hz hiy.symm)
    · exact inTriple hz hzi
  -- Deleting one leaf separates the other leaf and the center from
  -- `{i, w}` if `w` misses that remaining leaf.
  have hitsLeaf {u v : V} (hOrder : T = {i, x, u, v})
      (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v) (hxv : x ≠ v) : G.Adj w u := by
    by_contra hwu
    have hPairT : ({x, u} : Finset V) ⊆ T := by
      simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hx, hu]
    have hxU : x ∈ insert w (T.erase v) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxv, hx⟩)
    have huU : u ∈ insert w (T.erase v) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, hu⟩)
    have hPairU : ({x, u} : Finset V) ⊆ insert w (T.erase v) := by
      simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hxU, huU]
    refine disconnected_of_hasCut G ?_ (hConnected v hv)
    refine ⟨{x, u}, hPairU, ⟨x, by simp⟩,
      ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun h => hw (hPairT h)⟩⟩, ?_⟩
    intro s hs t ht
    obtain ⟨htU, htPair⟩ := Finset.mem_sdiff.mp ht
    rcases Finset.mem_insert.mp htU with rfl | htErase
    · have hsCases : s = x ∨ s = u := by simpa using hs
      rcases hsCases with rfl | rfl
      · exact fun h => hwx h.symm
      · exact fun h => hwu h.symm
    · obtain ⟨htv, htT⟩ := Finset.mem_erase.mp htErase
      have htCases : t = i ∨ t = x ∨ t = u ∨ t = v := by
        simpa only [hOrder, Finset.mem_insert, Finset.mem_singleton] using htT
      rcases htCases with rfl | rfl | rfl | rfl
      · exact fun h => hIsolate s (hPairT hs) h.symm
      · exact (htPair (by simp)).elim
      · exact (htPair (by simp)).elim
      · exact (htv rfl).elim
  have hwa : G.Adj w a := hitsLeaf hEq ha hb hba.symm hxb.ne
  have hwb : G.Adj w b := hitsLeaf
    (by rwa [← Finset.pair_comm a b]) hb ha hba hxa.ne
  have hwx_ne : w ≠ x := by
    intro h
    exact hw (by simpa only [h] using hx)
  exact hNoFour hwx_ne hba.symm hwa hxa hwb hxb

/-- A fresh vertex of degree at most three can be inserted into a disconnected
four-set by replacing one vertex, preserving induced disconnectedness. -/
private theorem exists_disconnected_replacement_of_degree_le_three
    {T : Finset V} {w : V} [Fintype (G.neighborSet w)]
    (hT : T.card = 4) (hDisconnected : ¬ (G.induce (↑T : Set V)).Connected)
    (hw : w ∉ T) (hDegree : G.degree w ≤ 3) (hNoFour : NoFourCycle G) :
    ∃ v ∈ T, ¬ (G.induce (↑(insert w (T.erase v)) : Set V)).Connected := by
  classical
  by_contra! hAllConnected
  obtain hAllAdjacent | hCycle := all_adj_or_fourCycle_of_blocked G hT hDisconnected hw hAllConnected
  · have hSub : T ⊆ G.neighborFinset w := fun y hy =>
      (G.mem_neighborFinset w y).mpr (hAllAdjacent y hy)
    have hFour : 4 ≤ G.degree w := by
      simpa only [hT, SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_le_card hSub
    omega
  · exact hCycle hNoFour

/-- The different-minimum exchange. Inserting the least vertex of the
earlier set produces a disconnected four-set in that earlier block. -/
private theorem exchange_of_lt_minimum [LinearOrder V] [G.LocallyFinite]
    {S T : Finset V} (hS : S.Nonempty) (hT : T.card = 4)
    (hDisconnected : ¬ (G.induce (↑T : Set V)).Connected)
    (hLeast : S.min' hS < T.min' (Finset.card_pos.mp (by rw [hT]; decide)))
    (hDegree : ∀ w : V, G.degree w ≤ 3) (hNoFour : NoFourCycle G) :
    ∃ U : Finset V, U.card = 4 ∧ ¬ (G.induce (↑U : Set V)).Connected ∧
      U \ T = {S.min' hS} ∧ S.min' hS ∈ S \ T ∧
      ∀ y ∈ U, S.min' hS ≤ y := by
  let w := S.min' hS
  have smaller {y : V} (hy : y ∈ T) : w < y :=
    hLeast.trans_le (Finset.min'_le _ _ hy)
  have hw : w ∉ T := fun h => (lt_irrefl w) (smaller h)
  obtain ⟨v, hv, hDisc⟩ :=
    exists_disconnected_replacement_of_degree_le_three G hT hDisconnected hw (hDegree w) hNoFour
  let U := insert w (T.erase v)
  have hCard : U.card = 4 := by
    change (insert w (T.erase v)).card = 4
    rw [Finset.card_insert_of_notMem (fun h => hw (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hv, hT]
  refine ⟨U, hCard, hDisc, ?_, Finset.mem_sdiff.mpr ⟨Finset.min'_mem _ _, hw⟩, ?_⟩
  · ext y
    change y ∈ insert w (T.erase v) \ T ↔ y ∈ ({w} : Finset V)
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨_, hy⟩, hNot⟩
      · rfl
      · exact (hNot hy).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hw⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyErase
    · exact le_rfl
    · exact (smaller (Finset.mem_of_mem_erase hyErase)).le

end HexFour

open Finset OrderDual

namespace HexFour

variable {V : Type*} [LinearOrder V]

/-- Reversing both orders makes colex pick the least differing vertex
from the earlier set. -/
private def finsetLexKey {α : Type*} (rank : V ↪ α) (S : Finset V) :
    (Colex (Finset αᵒᵈ))ᵒᵈ :=
  toDual (toColex (S.map ⟨fun x => toDual (rank x), rank.injective⟩))

omit [LinearOrder V] in
private theorem finsetLexKey_injective {α : Type*} (rank : V ↪ α) :
    Function.Injective (finsetLexKey rank) := by
  intro S T h
  exact Finset.map_injective ⟨fun x => toDual (rank x), rank.injective⟩
    (congrArg (fun k => ofColex (ofDual k)) h)

private theorem finsetLexKey_lt_iff {α : Type*} [LinearOrder α]
    (rank : V ↪ α) (S T : Finset V) :
    finsetLexKey rank S < finsetLexKey rank T ↔ FirstDifference rank S T := by
  let f : V ↪ αᵒᵈ := ⟨fun x => toDual (rank x), rank.injective⟩
  change toColex (T.map f) < toColex (S.map f) ↔ _
  rw [Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
  simp only [FirstDifference, ← and_imp, ← and_assoc, ← Finset.mem_sdiff,
    ← Finset.map_sdiff]
  constructor
  · rintro ⟨a, ha, hlt⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    exact ⟨x, hx, fun y hy => hlt (f y) (Finset.mem_map_of_mem f hy)⟩
  · rintro ⟨x, hx, hlt⟩
    refine ⟨f x, Finset.mem_map_of_mem f hx, ?_⟩
    intro b hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    exact hlt y hy

variable (G : SimpleGraph V)

/-- A tail vertex has priority 1 exactly when it is adjacent to the sole
neighbor in the block. The vertex itself breaks ties. -/
private noncomputable def tailRank (C : Finset V) : V ↪ (ℕ ×ₗ V) := by
  classical
  refine ⟨fun x => toLex (if ∃ b, C = {b} ∧ G.Adj b x then 1 else 0, x), ?_⟩
  intro x y h
  exact congrArg (fun k => (ofLex k).2) h

private theorem tailKey_lt_iff (C P Q : Finset V) :
    finsetLexKey (tailRank G C) P < finsetLexKey (tailRank G C) Q ↔ TailBefore G C P Q := by
  classical
  rw [finsetLexKey_lt_iff]
  by_cases hC : C.card = 1
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hC
    have hRank (x : V) : tailRank G {b} x = oneNeighborRank G b x := by
      simp [tailRank, oneNeighborRank]
    simp [TailBefore, FirstDifference, hRank]
  · have hNotSingleton (b : V) : C ≠ {b} := fun h => hC (by simp [h])
    have hRank (x : V) : tailRank G C x = toLex (0, x) := by
      simp [tailRank, hNotSingleton]
    simp [TailBefore, FirstDifference, hC, hNotSingleton, hRank, Prod.Lex.toLex_lt_toLex]

private abbrev BlockKey (V : Type*) :=
  ℕ ×ₗ ((Colex (Finset Vᵒᵈ))ᵒᵈ ×ₗ (Colex (Finset (ℕ ×ₗ V)ᵒᵈ))ᵒᵈ)

private noncomputable def blockKey (u : V) (T : Finset V) : BlockKey V :=
  let C := minimumNeighbors G u T
  toLex (C.card, toLex (finsetLexKey (Function.Embedding.refl V) C,
    finsetLexKey (tailRank G C) (minimumTail G u T)))

private theorem blockKey_lt_iff (u : V) (S T : Finset V) :
    blockKey G u S < blockKey G u T ↔ SameMinimumBefore G u S T := by
  let C := minimumNeighbors G u S
  let D := minimumNeighbors G u T
  let P := minimumTail G u S
  let Q := minimumTail G u T
  simp only [blockKey, Prod.Lex.toLex_lt_toLex,
    (finsetLexKey_injective (Function.Embedding.refl V)).eq_iff, finsetLexKey_lt_iff]
  change
    (C.card < D.card ∨ C.card = D.card ∧
      (FirstDifference id C D ∨
        C = D ∧ finsetLexKey (tailRank G C) P < finsetLexKey (tailRank G D) Q)) ↔
    (C.card < D.card ∨ (C.card = D.card ∧ FirstDifference id C D) ∨
      C = D ∧ TailBefore G D P Q)
  by_cases h : C = D
  · simp [h, FirstDifference, tailKey_lt_iff]
  · simp [h]

private theorem eq_of_blockKey_eq {u : V} {S T : Finset V}
    (huS : u ∈ S) (huT : u ∈ T) (h : blockKey G u S = blockKey G u T) : S = T := by
  let C := minimumNeighbors G u S
  let D := minimumNeighbors G u T
  have hParts : toLex (finsetLexKey (Function.Embedding.refl V) C,
      finsetLexKey (tailRank G C) (minimumTail G u S)) =
      toLex (finsetLexKey (Function.Embedding.refl V) D,
        finsetLexKey (tailRank G D) (minimumTail G u T)) :=
    congrArg (fun k : BlockKey V => (ofLex k).2) h
  obtain ⟨hNeighborKey, hTailKey⟩ := Prod.mk.inj (toLex.injective hParts)
  have hNeighbors : C = D := finsetLexKey_injective _ hNeighborKey
  rw [hNeighbors] at hTailKey
  have hTail := finsetLexKey_injective _ hTailKey
  ext x
  by_cases hxu : x = u
  · simp [hxu, huS, huT]
  · by_cases hux : G.Adj u x
    · simpa [C, D, hux] using Finset.ext_iff.mp hNeighbors x
    · simpa [hxu, hux] using Finset.ext_iff.mp hTail x

omit [LinearOrder V] in
private theorem fourNonempty {G : SimpleGraph V} (T : DisconnectedSet G 4) :
    T.val.Nonempty :=
  Finset.card_pos.mp (by rw [T.property.1]; decide)

/-- The first key of a disconnected four-set. -/
private def fourMinimum {G : SimpleGraph V} (T : DisconnectedSet G 4) : V :=
  T.val.min' (fourNonempty T)

private theorem fourMinimum_mem {G : SimpleGraph V} (T : DisconnectedSet G 4) :
    fourMinimum T ∈ T.val :=
  Finset.min'_mem _ _

private theorem fourMinimum_eq {G : SimpleGraph V} {T : DisconnectedSet G 4} {u : V}
    (hu : u ∈ T.val) (hLower : ∀ y ∈ T.val, u ≤ y) : fourMinimum T = u :=
  le_antisymm (Finset.min'_le _ _ hu) (hLower _ (fourMinimum_mem T))

private noncomputable def fourKey (T : DisconnectedSet G 4) : V ×ₗ BlockKey V :=
  toLex (fourMinimum T, blockKey G (fourMinimum T) T.val)

private theorem fourKey_injective : Function.Injective (fourKey G) := by
  intro S T h
  obtain ⟨hMin, hBlock⟩ := Prod.mk.inj (toLex.injective h)
  have huS := hMin ▸ fourMinimum_mem S
  rw [hMin] at hBlock
  exact Subtype.ext (eq_of_blockKey_eq G huS (fourMinimum_mem T) hBlock)

/-- The linear order used to shell the four-cut complex. -/
@[irreducible]
private noncomputable def fourOrder : LinearOrder (DisconnectedSet G 4) :=
  LinearOrder.lift' (fourKey G) (fourKey_injective G)

/-- The minimum comparison followed by the neighbor and tail comparison
within its block. -/
private def FourBefore (S T : DisconnectedSet G 4) : Prop :=
  fourMinimum S < fourMinimum T ∨
    fourMinimum S = fourMinimum T ∧ SameMinimumBefore G (fourMinimum T) S.val T.val

/-- The strict comparison is exactly the minimum comparison followed by the
neighbor and tail comparison in its block. -/
private theorem fourOrder_lt_iff {S T : DisconnectedSet G 4} :
    (fourOrder G).lt S T ↔ FourBefore G S T := by
  unfold fourOrder
  change fourKey G S < fourKey G T ↔ _
  rw [fourKey, fourKey, Prod.Lex.toLex_lt_toLex, FourBefore]
  constructor
  · rintro (hlt | ⟨hMin, hBlock⟩)
    · exact Or.inl hlt
    · change fourMinimum S = fourMinimum T at hMin
      change blockKey G (fourMinimum S) S.val < blockKey G (fourMinimum T) T.val at hBlock
      rw [hMin] at hBlock
      exact Or.inr ⟨hMin, (blockKey_lt_iff G _ _ _).mp hBlock⟩
  · rintro (hlt | ⟨hMin, hBlock⟩)
    · exact Or.inl hlt
    · exact Or.inr ⟨hMin, hMin.symm ▸ (blockKey_lt_iff G _ _ _).mpr hBlock⟩

variable [G.LocallyFinite]

private theorem exchange_of_four_comparison (order : LinearOrder (DisconnectedSet G 4))
    (comparison : ∀ S T, order.lt S T ↔ FourBefore G S T)
    (hDegree : ∀ v : V, G.degree v ≤ 3) (hNoFour : NoFourCycle G)
    {S T : DisconnectedSet G 4} (hBefore : order.lt S T) :
    ∃ U : DisconnectedSet G 4, order.lt U T ∧
      ∃ w ∈ S.val \ T.val, U.val \ T.val = {w} := by
  rcases (comparison S T).mp hBefore with hLt | ⟨hMin, hBlock⟩
  · obtain ⟨A, hCard, hDisc, hDiff, hNew, hLower⟩ :=
      exchange_of_lt_minimum G (fourNonempty S) T.property.1 T.property.2 hLt hDegree hNoFour
    let U : DisconnectedSet G 4 := ⟨A, hCard, hDisc⟩
    have hMem : fourMinimum S ∈ U.val := by
      have hNewU : fourMinimum S ∈ A \ T.val := by rw [hDiff]; simp [fourMinimum]
      exact (Finset.mem_sdiff.mp hNewU).1
    have hUMin := fourMinimum_eq hMem hLower
    exact ⟨U, (comparison U T).mpr (Or.inl (hUMin.trans_lt hLt)), _, hNew, hDiff⟩
  · obtain ⟨U, huU, hSub, hBlockU, w, hw, hDiff⟩ :=
      exchange_same_minimum G (hMin ▸ fourMinimum_mem S) (fourMinimum_mem T)
        hBlock (hDegree _) hNoFour
    have hUMin := fourMinimum_eq huU (fun y hy => by
      rcases Finset.mem_union.mp (hSub hy) with hyS | hyT
      · rw [← hMin]
        exact Finset.min'_le _ _ hyS
      · exact Finset.min'_le _ _ hyT)
    exact ⟨U, (comparison U T).mpr (Or.inr ⟨hUMin, hBlockU⟩), w, hw, hDiff⟩

private theorem hasCutShelling_four_of_comparison [Fintype V]
    (order : LinearOrder (DisconnectedSet G 4))
    (comparison : ∀ S T, order.lt S T ↔ FourBefore G S T)
    (hDegree : ∀ v : V, G.degree v ≤ 3) (hNoFour : NoFourCycle G) :
    HasCutShelling G 4 :=
  (hasCutShelling_iff_exists_exchange_order G 4).mpr
    ⟨order, fun {_ _} hBefore =>
      exchange_of_four_comparison G order comparison hDegree hNoFour hBefore⟩

end HexFour

namespace HexFour

variable {V : Type*} [vertexFintype : Fintype V]

private abbrev orderWithDecidableEq (order : LinearOrder V) (decEq : DecidableEq V) :
    LinearOrder V :=
  { order with
    toDecidableEq := decEq
    compare_eq_compareOfLessAndEq := by
      have hDecEq : decEq = order.toDecidableEq := Subsingleton.elim _ _
      subst decEq
      exact order.compare_eq_compareOfLessAndEq }

@[irreducible]
private noncomputable def finiteVertexOrder (V : Type*) [Fintype V] : LinearOrder V :=
  let e := Fintype.equivFin V
  LinearOrder.lift' e e.injective

variable [vertexDecEq : DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The four-cut complex of a finite simple graph of maximum degree at most
three with no four-cycle is shellable, including when it is void. -/
theorem hasCutShelling_four_of_maxDegree_le_three (hDegree : G.maxDegree ≤ 3)
    (hNoFour : NoFourCycle G) : @HasCutShelling V G 4 vertexFintype vertexDecEq := by
  let vertexOrder := orderWithDecidableEq (finiteVertexOrder V) vertexDecEq
  let order := @fourOrder V vertexOrder G
  have comparison (S T : DisconnectedSet G 4) :
      order.lt S T ↔ @FourBefore V vertexOrder G S T :=
    @fourOrder_lt_iff V vertexOrder G S T
  let locallyFinite : G.LocallyFinite := fun v => inferInstanceAs (Fintype (G.neighborSet v))
  have hPointwise (v : V) : G.degree v ≤ 3 := (G.degree_le_maxDegree v).trans hDegree
  exact @hasCutShelling_four_of_comparison V vertexOrder G locallyFinite vertexFintype
    order comparison hPointwise hNoFour

end HexFour
