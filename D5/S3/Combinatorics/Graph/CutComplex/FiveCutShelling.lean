/- GID: D5/S3/Combinatorics/Graph/CutComplex/FiveCutShelling
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CutComplex/FiveCutShelling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five-cut shellability under a subcubic degree bound and exclusion of four- and five-cycles. -/

import D5.S3.Combinatorics.Graph.CutComplex.FiveMixedNeighbors
import Mathlib.Combinatorics.Colex

/-!
# Shellability of the five-cut complex

Order disconnected deleted sets by their minimum and by the neighbors,
contacts, and free vertices of that minimum. The different-minimum
exchange uses the obstruction from a five-cycle at the inserted vertex.
-/

set_option autoImplicit false

open Finset OrderDual

namespace HexFive

open HexFour (DisconnectedSet FirstDifference HasCutShelling NoFourCycle
  hasCutShelling_iff_exists_exchange_order minimumNeighbors)


section Insertion

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

private theorem partition_of_disconnected {T : Finset V} (hT : T.Nonempty)
    (hDisc : ¬ (G.induce (↑T : Set V)).Connected) :
    ∃ A ⊆ T, A.Nonempty ∧ (T \ A).Nonempty ∧
      ∀ a ∈ A, ∀ b ∈ T \ A, ¬ G.Adj a b := by
  classical
  obtain ⟨r, hr⟩ := hT
  let H := G.induce (↑T : Set V)
  let root : (↑T : Set V) := ⟨r, hr⟩
  let A := T.filter fun v => ∃ hv : v ∈ T, H.Reachable root ⟨v, hv⟩
  have hNotAll : ¬ ∀ v, H.Reachable root v := by
    intro h
    apply hDisc
    exact { preconnected := fun a b => (h a).symm.trans (h b), nonempty := ⟨root⟩ }
  obtain ⟨v, hv⟩ := not_forall.mp hNotAll
  refine ⟨A, Finset.filter_subset _ _, ⟨r, Finset.mem_filter.mpr
    ⟨hr, hr, SimpleGraph.Reachable.refl _⟩⟩, ⟨v.val, Finset.mem_sdiff.mpr
    ⟨v.property, ?_⟩⟩, ?_⟩
  · intro hvA
    obtain ⟨_, h⟩ := (Finset.mem_filter.mp hvA).2
    exact hv h
  · intro a ha b hb hab
    obtain ⟨haT, hReach⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hbT, hbA⟩ := Finset.mem_sdiff.mp hb
    have hEdge : H.Adj ⟨a, haT⟩ ⟨b, hbT⟩ := hab
    exact hbA (Finset.mem_filter.mpr ⟨hbT, hbT, hReach.trans hEdge.reachable⟩)

private theorem exists_crossing_of_connected {T A : Finset V}
    (hConn : (G.induce (↑T : Set V)).Connected)
    (hAT : A ⊆ T) (hA : A.Nonempty) (hB : (T \ A).Nonempty) :
    ∃ a ∈ A, ∃ b ∈ T \ A, G.Adj a b := by
  classical
  by_contra! hCross
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  let H := G.induce (↑T : Set V)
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

private theorem contact_after_erasing {T A : Finset V} {w v : V}
    (hw : w ∉ T) (hAT : A ⊆ T)
    (hCross : ∀ a ∈ A, ∀ b ∈ T \ A, ¬ G.Adj a b)
    (hA : (A.erase v).Nonempty)
    (hConn : (G.induce (↑(insert w (T.erase v)) : Set V)).Connected) :
    ∃ a ∈ A.erase v, G.Adj w a := by
  classical
  have hSub : A.erase v ⊆ insert w (T.erase v) := by
    intro a ha
    obtain ⟨hav, haA⟩ := Finset.mem_erase.mp ha
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hav, hAT haA⟩)
  have hwSide : w ∈ insert w (T.erase v) \ A.erase v :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,
      fun h => hw (hAT (Finset.mem_of_mem_erase h))⟩
  obtain ⟨a, ha, b, hb, hab⟩ :=
    exists_crossing_of_connected G hConn hSub hA ⟨w, hwSide⟩
  obtain ⟨hbU, hbA⟩ := Finset.mem_sdiff.mp hb
  rcases Finset.mem_insert.mp hbU with rfl | hbT
  · exact ⟨a, ha, hab.symm⟩
  · obtain ⟨hbv, hbT⟩ := Finset.mem_erase.mp hbT
    exact (hCross a (Finset.mem_of_mem_erase ha) b
      (Finset.mem_sdiff.mpr ⟨hbT, fun h => hbA (Finset.mem_erase.mpr ⟨hbv, h⟩)⟩) hab).elim

/-- Blocked insertion into a disconnected five-set forces a five-cycle
through the inserted vertex when its degree is at most three and four-cycles
are excluded. -/
private theorem fiveCycleAt_of_blocked {T : Finset V} {w : V} [Fintype (G.neighborSet w)]
    (hT : T.card = 5) (hDisc : ¬ (G.induce (↑T : Set V)).Connected)
    (hw : w ∉ T) (hDegree : G.degree w ≤ 3) (hNoFour : HexFour.NoFourCycle G)
    (hConn : ∀ v ∈ T, (G.induce (↑(insert w (T.erase v)) : Set V)).Connected) :
    HasFiveCycleAt G w := by
  classical
  obtain ⟨A, hAT, hA, hB, hCross⟩ :=
    partition_of_disconnected G (Finset.card_pos.mp (by omega) : T.Nonempty) hDisc
  let B := T \ A
  have hBT : B ⊆ T := Finset.sdiff_subset
  have hCrossB : ∀ a ∈ B, ∀ b ∈ T \ B, ¬ G.Adj a b := by
    intro a ha b hb hab
    obtain ⟨hbT, hbB⟩ := Finset.mem_sdiff.mp hb
    have hbA : b ∈ A := by
      by_contra h
      exact hbB (Finset.mem_sdiff.mpr ⟨hbT, h⟩)
    exact hCross b hbA a ha hab.symm
  have hPartition : A.card + B.card = 5 := by
    have hLe := Finset.card_le_card hAT
    change A.card + (T \ A).card = 5
    rw [Finset.card_sdiff_of_subset hAT]
    omega
  let contacts (P : Finset V) := P.filter (G.Adj w)
  have oneContact {P Q : Finset V} (hPT : P ⊆ T) (hQT : Q ⊆ T)
      (hP : P.Nonempty) (hQ : Q.Nonempty) (hDisjoint : Disjoint P Q)
      (hNoCross : ∀ a ∈ P, ∀ b ∈ T \ P, ¬ G.Adj a b) :
      (contacts P).Nonempty := by
    obtain ⟨v, hv⟩ := hQ
    obtain ⟨a, ha⟩ := hP
    have hav : a ≠ v := fun h => Finset.disjoint_left.mp hDisjoint (h ▸ ha) hv
    obtain ⟨x, hx, hAdj⟩ := contact_after_erasing G hw hPT hNoCross
      ⟨a, Finset.mem_erase.mpr ⟨hav, ha⟩⟩ (hConn v (hQT hv))
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx, hAdj⟩⟩
  have twoContacts {P : Finset V} (hPT : P ⊆ T) (hP : 1 < P.card)
      (hNoCross : ∀ a ∈ P, ∀ b ∈ T \ P, ¬ G.Adj a b)
      (hContact : (contacts P).Nonempty) : 2 ≤ (contacts P).card := by
    obtain ⟨v, hv⟩ := hContact
    have hvP : v ∈ P := (Finset.mem_filter.mp hv).1
    have hErase : (P.erase v).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hvP]
      omega)
    obtain ⟨a, ha, hAdj⟩ :=
      contact_after_erasing G hw hPT hNoCross hErase (hConn v (hPT hvP))
    exact Finset.one_lt_card.mpr
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase ha, hAdj⟩,
        v, hv, (Finset.mem_erase.mp ha).1⟩
  have hAB : Disjoint A B :=
    Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha
  have hAc := oneContact hAT hBT hA hB hAB hCross
  have hBc := oneContact hBT hAT hB hA hAB.symm hCrossB
  have hContactBound : (contacts A).card + (contacts B).card ≤ 3 := by
    have hDisj : Disjoint (contacts A) (contacts B) :=
      Finset.disjoint_left.mpr fun _ ha hb =>
        Finset.disjoint_left.mp hAB (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
    rw [← Finset.card_union_of_disjoint hDisj]
    apply le_trans (Finset.card_le_card (t := G.neighborFinset w) ?_)
    · simpa using hDegree
    · intro a ha
      apply (G.mem_neighborFinset w a).mpr
      rcases Finset.mem_union.mp ha with ha | ha
      · exact (Finset.mem_filter.mp ha).2
      · exact (Finset.mem_filter.mp ha).2
  have hApos := Finset.card_pos.mpr hA
  have hBpos : 0 < B.card := Finset.card_pos.mpr hB
  have hSize : A.card = 4 ∨ B.card = 4 := by
    by_cases hSmall : A.card = 1
    · exact Or.inr (by omega)
    · have hTwoA := twoContacts hAT (by omega) hCross hAc
      by_cases hSmallB : B.card = 1
      · exact Or.inl (by omega)
      · have hBLarge : 1 < B.card := by omega
        have hTwoB := twoContacts hBT hBLarge hCrossB hBc
        omega
  have cycleFromSide {P : Finset V} (hPT : P ⊆ T) (hP : P.card = 4)
      (hNoCross : ∀ a ∈ P, ∀ b ∈ T \ P, ¬ G.Adj a b)
      (hPcCard : (contacts P).card = 2) : HasFiveCycleAt G w := by
    obtain ⟨a, b, hab, hContacts⟩ := Finset.card_eq_two.mp hPcCard
    have haContact : a ∈ contacts P := by simp [hContacts]
    have hbContact : b ∈ contacts P := by simp [hContacts]
    obtain ⟨haP, hwa⟩ := Finset.mem_filter.mp haContact
    obtain ⟨hbP, hwb⟩ := Finset.mem_filter.mp hbContact
    let R := P \ contacts P
    have hRcard : R.card = 2 := by
      change (P \ contacts P).card = 2
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hP, hPcCard]
    have hRfacts {x : V} (hx : x ∈ R) : x ∈ P ∧ ¬ G.Adj w x := by
      obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hx
      exact ⟨hxP, fun h => hxC (Finset.mem_filter.mpr ⟨hxP, h⟩)⟩
    -- Deleting either contact forces the other to meet the noncontacts.
    have hitsOther {u v : V} (hvP : v ∈ P)
        (hPair : contacts P = {u, v}) : ∃ x ∈ R, G.Adj u x := by
      have hvC : v ∈ contacts P := by simp [hPair]
      have hSub : R ⊆ insert w (T.erase v) := by
        intro x hx
        have hxv : x ≠ v := by
          rintro rfl
          exact (hRfacts hx).2 (Finset.mem_filter.mp hvC).2
        exact Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hxv, hPT (hRfacts hx).1⟩)
      have hwR : w ∈ insert w (T.erase v) \ R := Finset.mem_sdiff.mpr
        ⟨Finset.mem_insert_self _ _, fun h => hw (hPT (hRfacts h).1)⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := exists_crossing_of_connected G (hConn v (hPT hvP))
        hSub (Finset.card_pos.mp (by omega)) ⟨w, hwR⟩
      obtain ⟨hyU, hyR⟩ := Finset.mem_sdiff.mp hy
      rcases Finset.mem_insert.mp hyU with rfl | hyErase
      · exact ((hRfacts hx).2 hxy.symm).elim
      obtain ⟨hyv, hyT⟩ := Finset.mem_erase.mp hyErase
      have hyP : y ∈ P := by
        by_contra h
        exact hNoCross x (hRfacts hx).1 y (Finset.mem_sdiff.mpr ⟨hyT, h⟩) hxy
      have hyC : y ∈ contacts P := by
        by_contra h
        exact hyR (Finset.mem_sdiff.mpr ⟨hyP, h⟩)
      have hyu : y = u := by simpa [hPair, hyv] using hyC
      exact ⟨x, hx, hyu ▸ hxy.symm⟩
    obtain ⟨c, hc, hac⟩ := hitsOther hbP hContacts
    obtain ⟨d, hd, hbd⟩ := hitsOther haP (by rwa [Finset.pair_comm])
    have ⟨hcP, hwc⟩ := hRfacts hc
    have ⟨hdP, hwd⟩ := hRfacts hd
    have hcw : c ≠ w := fun e => hw (e ▸ hPT hcP)
    have hcb : ¬ G.Adj c b := fun h =>
      hNoFour hcw.symm hab hwa hac.symm hwb h
    have hcd : c ≠ d := fun e => hcb (e ▸ hbd.symm)
    have hR : R = {c, d} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · simpa [Finset.insert_subset_iff] using And.intro hc hd
      · rw [hRcard]
        exact (Finset.card_eq_two.mpr ⟨c, d, hcd, rfl⟩).ge
    -- After deleting a, the only possible neighbor of c is d.
    let U := insert w (T.erase a)
    have hca : c ≠ a := hac.ne.symm
    have hcbNe : c ≠ b := fun e => hwc (e.symm ▸ hwb)
    have hda : d ≠ a := fun e => hwd (e.symm ▸ hwa)
    have hdb : d ≠ b := hbd.ne.symm
    let c' : (↑U : Set V) := ⟨c, Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hca, hPT hcP⟩)⟩
    let w' : (↑U : Set V) := ⟨w, Finset.mem_insert_self _ _⟩
    have hcdAdj : G.Adj c d := by
      obtain ⟨y, hy⟩ := (hConn a (hPT haP) c' w').nonempty_neighborSet_left
        (fun e => hcw (congrArg Subtype.val e))
      have hcy : G.Adj c y.val := hy
      rcases Finset.mem_insert.mp (show y.val ∈ U from y.property) with hyw | hyErase
      · exact (hwc (hyw ▸ hcy.symm)).elim
      obtain ⟨hya, hyT⟩ := Finset.mem_erase.mp hyErase
      have hyP : y.val ∈ P := by
        by_contra h
        exact hNoCross c hcP _ (Finset.mem_sdiff.mpr ⟨hyT, h⟩) hcy
      by_cases hyC : y.val ∈ contacts P
      · have hyb : y.val = b := by simpa [hContacts, hya] using hyC
        exact (hcb (hyb ▸ hcy)).elim
      · have hyR : y.val ∈ R := Finset.mem_sdiff.mpr ⟨hyP, hyC⟩
        have hyd : y.val = d := by simpa [hR, hcy.ne.symm] using hyR
        exact hyd ▸ hcy
    have hwdNe : w ≠ d := fun e => hw (e.symm ▸ hPT hdP)
    refine ⟨a, c, d, b, ?_, hwa, hac, hcdAdj, hbd.symm, hwb.symm⟩
    simp [List.nodup_cons, hwa.ne, hcw.symm, hwdNe, hwb.ne, hca.symm, hda.symm, hab,
      hcd, hcbNe, hdb]
  have hAcPos := Finset.card_pos.mpr hAc
  have hBcPos := Finset.card_pos.mpr hBc
  rcases hSize with hA4 | hB4
  · have hTwo := twoContacts hAT (by omega) hCross hAc
    exact cycleFromSide hAT hA4 hCross (by omega)
  · have hBLarge : 1 < B.card := by omega
    have hTwo := twoContacts hBT hBLarge hCrossB hBc
    exact cycleFromSide hBT hB4 hCrossB (by omega)

/-- A fresh vertex of degree at most three can replace a vertex of a
disconnected five-set if it lies on no five-cycle and four-cycles are excluded. -/
private theorem exists_disconnected_replacement_of_degree_le_three
    {T : Finset V} {w : V} [Fintype (G.neighborSet w)]
    (hT : T.card = 5) (hDisc : ¬ (G.induce (↑T : Set V)).Connected)
    (hw : w ∉ T) (hDegree : G.degree w ≤ 3) (hNoFour : HexFour.NoFourCycle G)
    (hNoFive : ¬ HasFiveCycleAt G w) :
    ∃ v ∈ T, ¬ (G.induce (↑(insert w (T.erase v)) : Set V)).Connected := by
  by_contra! hConn
  exact hNoFive (fiveCycleAt_of_blocked G hT hDisc hw hDegree hNoFour hConn)

/-- The different-minimum exchange. Inserting the least vertex of the
earlier set produces a disconnected five-set in that earlier block. -/
private theorem exchange_of_lt_minimum [LinearOrder V] [G.LocallyFinite]
    {S T : Finset V} (hS : S.Nonempty) (hT : T.card = 5)
    (hDisconnected : ¬ (G.induce (↑T : Set V)).Connected)
    (hLeast : S.min' hS < T.min' (Finset.card_pos.mp (by rw [hT]; decide)))
    (hDegree : G.degree (S.min' hS) ≤ 3) (hNoFour : HexFour.NoFourCycle G)
    (hNoFive : ¬ HasFiveCycleAt G (S.min' hS)) :
    ∃ U : Finset V, U.card = 5 ∧ ¬ (G.induce (↑U : Set V)).Connected ∧
      U \ T = {S.min' hS} ∧ S.min' hS ∈ S \ T ∧
      ∀ y ∈ U, S.min' hS ≤ y := by
  let w := S.min' hS
  have smaller {y : V} (hy : y ∈ T) : w < y :=
    hLeast.trans_le (Finset.min'_le _ _ hy)
  have hw : w ∉ T := fun h => (lt_irrefl w) (smaller h)
  obtain ⟨v, hv, hDisc⟩ :=
    exists_disconnected_replacement_of_degree_le_three G hT hDisconnected hw hDegree hNoFour hNoFive
  let U := insert w (T.erase v)
  have hCard : U.card = 5 := by
    change (insert w (T.erase v)).card = 5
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

end Insertion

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

private abbrev SetKey (α : Type*) := (Colex (Finset αᵒᵈ))ᵒᵈ

private def sizeLexKey (S : Finset V) : ℕ ×ₗ SetKey V :=
  toLex (S.card, finsetLexKey (Function.Embedding.refl V) S)

omit [LinearOrder V] in
private theorem sizeLexKey_injective : Function.Injective (sizeLexKey (V := V)) := by
  intro S T h
  exact finsetLexKey_injective (Function.Embedding.refl V)
    (congrArg (fun k : ℕ ×ₗ SetKey V => (ofLex k).2) h)

private theorem sizeLexKey_lt_iff (S T : Finset V) :
    sizeLexKey S < sizeLexKey T ↔ SizeThenLex S T := by
  simp only [sizeLexKey, Prod.Lex.toLex_lt_toLex, finsetLexKey_lt_iff, SizeThenLex]
  rfl

variable (G : SimpleGraph V)

private noncomputable def freeEmbedding (C P : Finset V) : V ↪ (ℕ ×ₗ V) :=
  ⟨freeRank G C P, fun {_ _} h => congrArg (fun k : ℕ ×ₗ V => (ofLex k).2) h⟩

private abbrev BlockKey (V : Type*) :=
  (ℕ ×ₗ SetKey V) ×ₗ ((ℕ ×ₗ SetKey V) ×ₗ SetKey (ℕ ×ₗ V))

private noncomputable def blockKey (u : V) (T : Finset V) : BlockKey V :=
  let C := minimumNeighbors G u T
  let P := minimumContacts G u T
  toLex (sizeLexKey C, toLex (sizeLexKey P,
    finsetLexKey (freeEmbedding G C P) (minimumFree G u T)))

private theorem blockKey_lt_iff (u : V) (S T : Finset V) :
    blockKey G u S < blockKey G u T ↔ SameMinimumBefore G u S T := by
  let C := minimumNeighbors G u S
  let D := minimumNeighbors G u T
  let P := minimumContacts G u S
  let Q := minimumContacts G u T
  let E := minimumFree G u S
  let F := minimumFree G u T
  simp only [blockKey, Prod.Lex.toLex_lt_toLex, sizeLexKey_lt_iff,
    sizeLexKey_injective.eq_iff, SameMinimumBefore]
  change
    (SizeThenLex C D ∨ C = D ∧
      (SizeThenLex P Q ∨ P = Q ∧
        finsetLexKey (freeEmbedding G C P) E < finsetLexKey (freeEmbedding G D Q) F)) ↔
    (SizeThenLex C D ∨ C = D ∧
      (SizeThenLex P Q ∨ P = Q ∧ FirstDifference (freeRank G D Q) E F))
  by_cases hNeighbors : C = D
  · by_cases hContacts : P = Q
    · simp [hNeighbors, hContacts, finsetLexKey_lt_iff, freeEmbedding]
    · simp [hNeighbors, hContacts]
  · simp [hNeighbors]

private theorem eq_of_blockKey_eq {u : V} {S T : Finset V}
    (huS : u ∈ S) (huT : u ∈ T) (h : blockKey G u S = blockKey G u T) : S = T := by
  obtain ⟨hNeighborKey, hRest⟩ := Prod.mk.inj (toLex.injective h)
  have hNeighbors : minimumNeighbors G u S = minimumNeighbors G u T :=
    sizeLexKey_injective hNeighborKey
  obtain ⟨hContactKey, hFreeKey⟩ := Prod.mk.inj (toLex.injective hRest)
  have hContacts : minimumContacts G u S = minimumContacts G u T :=
    sizeLexKey_injective hContactKey
  change finsetLexKey (freeEmbedding G (minimumNeighbors G u S) (minimumContacts G u S))
      (minimumFree G u S) =
    finsetLexKey (freeEmbedding G (minimumNeighbors G u T) (minimumContacts G u T))
      (minimumFree G u T) at hFreeKey
  rw [hNeighbors, hContacts] at hFreeKey
  have hFree := finsetLexKey_injective _ hFreeKey
  calc
    S = insert u (minimumNeighbors G u S ∪ minimumContacts G u S) ∪ minimumFree G u S :=
      reconstruct_free G huS
    _ = T := by rw [hNeighbors, hContacts, hFree]; exact (reconstruct_free G huT).symm

omit [LinearOrder V] in
private theorem fiveNonempty {G : SimpleGraph V} (T : DisconnectedSet G 5) :
    T.val.Nonempty :=
  Finset.card_pos.mp (by rw [T.property.1]; decide)

/-- The first key of a disconnected five-set. -/
private def fiveMinimum {G : SimpleGraph V} (T : DisconnectedSet G 5) : V :=
  T.val.min' (fiveNonempty T)

private theorem fiveMinimum_mem {G : SimpleGraph V} (T : DisconnectedSet G 5) :
    fiveMinimum T ∈ T.val :=
  Finset.min'_mem _ _

private theorem fiveMinimum_eq {G : SimpleGraph V} {T : DisconnectedSet G 5} {u : V}
    (hu : u ∈ T.val) (hLower : ∀ y ∈ T.val, u ≤ y) : fiveMinimum T = u :=
  le_antisymm (Finset.min'_le _ _ hu) (hLower _ (fiveMinimum_mem T))

private noncomputable def fiveKey (T : DisconnectedSet G 5) : V ×ₗ BlockKey V :=
  toLex (fiveMinimum T, blockKey G (fiveMinimum T) T.val)

private theorem fiveKey_injective : Function.Injective (fiveKey G) := by
  intro S T h
  obtain ⟨hMin, hBlock⟩ := Prod.mk.inj (toLex.injective h)
  have huS := hMin ▸ fiveMinimum_mem S
  rw [hMin] at hBlock
  exact Subtype.ext (eq_of_blockKey_eq G huS (fiveMinimum_mem T) hBlock)

/-- The linear order used to shell the five-cut complex. -/
@[irreducible]
private noncomputable def fiveOrder : LinearOrder (DisconnectedSet G 5) :=
  LinearOrder.lift' (fiveKey G) (fiveKey_injective G)

/-- The comparison by minimum and then by the three parts of its block. -/
private def FiveBefore (S T : DisconnectedSet G 5) : Prop :=
  fiveMinimum S < fiveMinimum T ∨
    fiveMinimum S = fiveMinimum T ∧ SameMinimumBefore G (fiveMinimum T) S.val T.val

private theorem fiveOrder_lt_iff {S T : DisconnectedSet G 5} :
    (fiveOrder G).lt S T ↔ FiveBefore G S T := by
  unfold fiveOrder
  change fiveKey G S < fiveKey G T ↔ _
  rw [fiveKey, fiveKey, Prod.Lex.toLex_lt_toLex, FiveBefore]
  constructor
  · rintro (hlt | ⟨hMin, hBlock⟩)
    · exact Or.inl hlt
    · change fiveMinimum S = fiveMinimum T at hMin
      change blockKey G (fiveMinimum S) S.val < blockKey G (fiveMinimum T) T.val at hBlock
      rw [hMin] at hBlock
      exact Or.inr ⟨hMin, (blockKey_lt_iff G _ _ _).mp hBlock⟩
  · rintro (hlt | ⟨hMin, hBlock⟩)
    · exact Or.inl hlt
    · exact Or.inr ⟨hMin, hMin.symm ▸ (blockKey_lt_iff G _ _ _).mpr hBlock⟩

variable [Fintype V] [DecidableRel G.Adj]

/-- Exchange within a minimum block by comparing neighbors, contacts, and free vertices. -/
private theorem exchange_same_minimum {u : V} {S T : DisconnectedSet G 5}
    (huS : u ∈ S.val) (huT : u ∈ T.val) (hBefore : SameMinimumBefore G u S.val T.val)
    (hDegree : ∀ v : V, G.degree v ≤ 3) (hNoFour : NoFourCycle G)
    (hNoFive : ¬ HasFiveCycleAt G u) : SameMinimumExchange G u S T := by
  by_cases hNeighbors : minimumNeighbors G u S.val = minimumNeighbors G u T.val
  · exact exchange_same_neighbors G huS huT hNeighbors hBefore hDegree hNoFour
  · exact exchange_mixed_neighbors G huS huT hNeighbors hBefore (hDegree u) hNoFour hNoFive

private theorem exchange_of_five_comparison (order : LinearOrder (DisconnectedSet G 5))
    (comparison : ∀ S T, order.lt S T ↔ FiveBefore G S T)
    (hDegree : ∀ v : V, G.degree v ≤ 3) (hNoFour : NoFourCycle G)
    (hNoFive : ∀ v : V, ¬ HasFiveCycleAt G v)
    {S T : DisconnectedSet G 5} (hBefore : order.lt S T) :
    ∃ U : DisconnectedSet G 5, order.lt U T ∧
      ∃ w ∈ S.val \ T.val, U.val \ T.val = {w} := by
  rcases (comparison S T).mp hBefore with hLt | ⟨hMin, hBlock⟩
  · obtain ⟨A, hCard, hDisc, hDiff, hNew, hLower⟩ :=
      exchange_of_lt_minimum G (fiveNonempty S) T.property.1 T.property.2
        hLt (hDegree _) hNoFour (hNoFive _)
    let U : DisconnectedSet G 5 := ⟨A, hCard, hDisc⟩
    have hMem : fiveMinimum S ∈ U.val := by
      have hNewU : fiveMinimum S ∈ A \ T.val := by rw [hDiff]; simp [fiveMinimum]
      exact (Finset.mem_sdiff.mp hNewU).1
    have hUMin := fiveMinimum_eq hMem hLower
    exact ⟨U, (comparison U T).mpr (Or.inl (hUMin.trans_lt hLt)), _, hNew, hDiff⟩
  · obtain ⟨U, huU, hSub, hBlockU, w, hw, hDiff⟩ :=
      exchange_same_minimum G (hMin ▸ fiveMinimum_mem S) (fiveMinimum_mem T)
        hBlock hDegree hNoFour (hNoFive _)
    have hUMin := fiveMinimum_eq huU (fun y hy => by
      rcases Finset.mem_union.mp (hSub hy) with hyS | hyT
      · rw [← hMin]
        exact Finset.min'_le _ _ hyS
      · exact Finset.min'_le _ _ hyT)
    exact ⟨U, (comparison U T).mpr (Or.inr ⟨hUMin, hBlockU⟩), w, hw, hDiff⟩

private theorem hasCutShelling_five_of_comparison
    (order : LinearOrder (DisconnectedSet G 5))
    (comparison : ∀ S T, order.lt S T ↔ FiveBefore G S T)
    (hDegree : ∀ v : V, G.degree v ≤ 3) (hNoFour : NoFourCycle G)
    (hNoFive : ∀ v : V, ¬ HasFiveCycleAt G v) :
    HasCutShelling G 5 :=
  (hasCutShelling_iff_exists_exchange_order G 5).mpr
    ⟨order, fun {_ _} hBefore =>
      exchange_of_five_comparison G order comparison hDegree hNoFour hNoFive hBefore⟩

end HexFive

namespace HexFive

open HexFour (DisconnectedSet HasCutShelling NoFourCycle)

variable {V : Type*} [vertexFintype : Fintype V] [vertexDecEq : DecidableEq V]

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

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The five-cut complex is shellable under the paper's void convention
when the graph has maximum degree at most three and no four- or five-cycle. -/
theorem hasCutShelling_five_of_maxDegree_le_three (hDegree : G.maxDegree ≤ 3)
    (hNoFour : NoFourCycle G) (hNoFive : ∀ v : V, ¬ HasFiveCycleAt G v) :
    @HasCutShelling V G 5 vertexFintype vertexDecEq := by
  let vertexOrder := orderWithDecidableEq (finiteVertexOrder V) vertexDecEq
  let order := @fiveOrder V vertexOrder G
  have comparison (S T : DisconnectedSet G 5) :
      order.lt S T ↔ @FiveBefore V vertexOrder G S T :=
    @fiveOrder_lt_iff V vertexOrder G S T
  have hPointwise (v : V) : G.degree v ≤ 3 := (G.degree_le_maxDegree v).trans hDegree
  exact @hasCutShelling_five_of_comparison V vertexOrder G vertexFintype _
    order comparison hPointwise hNoFour hNoFive

end HexFive
