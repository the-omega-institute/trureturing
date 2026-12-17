/- GID: D5/S3/Quantum/TensorNetworks/BridgeGraph/FiveSquareNonspanning
   generality: I
   mirror-B: D5/B/S3/Quantum/TensorNetworks/BridgeGraph/FiveSquareNonspanning
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Classify the unequal carriers admitting at most five nonspanning square blocks. -/

import D5.S3.Quantum.TensorNetworks.BridgeGraph.RectangularBlockPartition
import Mathlib.Data.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat

/-! The first nonspanning square partitions of unequal finite Cartesian carriers. -/

open Finset
open scoped BigOperators Classical

namespace D5.S3.Quantum.TensorNetworks.BridgeGraph.FiveSquareNonspanning

universe u v w
variable {X : Type u} {Y : Type v} {T : Type w}
  [Fintype X] [Fintype Y] [Fintype T]

private theorem card_cover {A : Type*} {B : Type*} [Fintype B]
    (S : Finset A) (K : A → Finset B)
    (cover : ∀ y, ∃! t, t ∈ S ∧ y ∈ K t) :
    ∑ t ∈ S, (K t).card = Fintype.card B := by
  classical
  have hUnion : S.biUnion K = univ := by
    ext y
    obtain ⟨t, ht, _⟩ := cover y
    simp only [mem_biUnion, mem_univ, iff_true]
    exact ⟨t, ht⟩
  have hDisj : (S : Set A).PairwiseDisjoint K := by
    intro t ht s hs hts
    exact disjoint_left.mpr fun y hyt hys =>
      hts ((cover y).unique ⟨ht, hyt⟩ ⟨hs, hys⟩)
  rw [← card_biUnion hDisj, hUnion, card_univ]

private theorem sum_incidence {A : Type*} {B : Type*} [Fintype A] [Fintype B]
    (K : A → Finset B) :
    ∑ y : B, (univ.filter fun t => y ∈ K t).card = ∑ t : A, (K t).card := by
  classical
  simp only [card_filter, sum_comm (s := (univ : Finset B)) (t := (univ : Finset A))]
  exact sum_congr rfl fun t _ => by
    rw [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]

private theorem necessity (I : T → Finset X) (J : T → Finset Y)
    (ha : 0 < Fintype.card X) (hab : Fintype.card X < Fintype.card Y)
    (sq : ∀ t, (I t).card = (J t).card)
    (positive : ∀ t, (J t).Nonempty) (proper : ∀ t, (I t).card < Fintype.card X)
    (cover : ∀ x y, ∃! t, x ∈ I t ∧ y ∈ J t) (budget : Fintype.card T ≤ 5) :
    Fintype.card T = 5 ∧
      ∃ d : ℕ, 0 < d ∧
        ((Fintype.card X = 5 * d ∧ Fintype.card Y = 6 * d) ∨
         (Fintype.card X = 6 * d ∧ Fintype.card Y = 7 * d)) := by
  classical
  let R (x : X) : Finset T := univ.filter fun t => x ∈ I t
  let C (y : Y) : Finset T := univ.filter fun t => y ∈ J t
  have memR {x t} : t ∈ R x ↔ x ∈ I t := by simp [R]
  have memC {y t} : t ∈ C y ↔ y ∈ J t := by simp [C]
  have row (x : X) (y : Y) : ∃! t, t ∈ R x ∧ y ∈ J t := by
    simpa only [memR] using cover x y
  have col (y : Y) (x : X) : ∃! t, t ∈ C y ∧ x ∈ I t := by
    simpa only [memC, and_comm] using cover x y
  have nx : Nonempty X := Fintype.card_pos_iff.mp ha
  have ny : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  have colTwo (y : Y) : 2 ≤ (C y).card := by
    by_contra! h
    obtain ⟨x⟩ := nx
    obtain ⟨t, ht, _⟩ := col y x
    have hc : C y = {t} := by
      ext s
      exact ⟨fun hs => mem_singleton.mpr (card_le_one.mp (by omega) s hs t ht.1),
        fun hs => (mem_singleton.mp hs).symm ▸ ht.1⟩
    have hh := card_cover (C y) I (col y)
    rw [hc, sum_singleton] at hh
    exact (proper t).ne hh
  have balance : ∑ x, (R x).card = ∑ y, (C y).card := by
    rw [sum_incidence I, sum_incidence J]
    exact sum_congr rfl fun t _ => sq t
  obtain ⟨r, hr⟩ : ∃ x, 3 ≤ (R x).card := by
    by_contra! h
    have upper : ∑ x, (R x).card ≤ ∑ _x : X, 2 := sum_le_sum fun x _ => by
      specialize h x
      omega
    have lower : ∑ _y : Y, 2 ≤ ∑ y, (C y).card := sum_le_sum fun y _ => colTwo y
    simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at upper lower
    omega
  let O := univ \ R r
  have outCover (y : Y) : ∃ t ∈ O, y ∈ J t := by
    obtain ⟨t, ht, huniq⟩ := row r y
    by_contra! h
    have hsub : C y ⊆ {t} := by
      intro s hs
      have hy := memC.mp hs
      have hsR : s ∈ R r := by
        by_contra hn
        exact h s (mem_sdiff.mpr ⟨mem_univ _, hn⟩) hy
      exact mem_singleton.mpr (huniq s ⟨hsR, hy⟩)
    have hle := card_le_card hsub
    rw [card_singleton] at hle
    have := colTwo y
    omega
  have outTwo : 2 ≤ O.card := by
    by_contra! h
    obtain ⟨y⟩ := ny
    obtain ⟨t, ht, _⟩ := outCover y
    have hall : J t = univ := eq_univ_of_forall fun y => by
      obtain ⟨s, hs, hy⟩ := outCover y
      have he := card_le_one.mp (show O.card ≤ 1 by omega) s hs t ht
      exact he ▸ hy
    have hh := proper t
    rw [sq, hall, card_univ] at hh
    omega
  have sizes := card_sdiff_add_card_eq_card (subset_univ (R r))
  change O.card + (R r).card = univ.card at sizes
  rw [card_univ] at sizes
  have three : (R r).card = 3 := by omega
  obtain ⟨p, q, hpq, hout⟩ := card_eq_two.mp (show O.card = 2 by omega)
  have outMem {t} : t ∈ O ↔ t = p ∨ t = q := by
    rw [hout]
    simp
  have outUnion : J p ∪ J q = univ := eq_univ_of_forall fun y => by
    obtain ⟨t, ht, hy⟩ := outCover y
    rcases outMem.mp ht with rfl | rfl
    · exact mem_union_left _ hy
    · exact mem_union_right _ hy
  have outDisj : Disjoint (J p) (J q) := by
    refine disjoint_left.mpr fun y hyp hyq => ?_
    have hI : Disjoint (I p) (I q) :=
      disjoint_left.mpr fun x hxp hxq => hpq ((cover x y).unique ⟨hxp, hyp⟩ ⟨hxq, hyq⟩)
    have hJ := card_union_le (s := J p) (t := J q)
    rw [outUnion, card_univ, ← sq, ← sq] at hJ
    have hbound : (I p ∪ I q).card ≤ Fintype.card X := card_le_univ _
    rw [card_union_of_disjoint hI] at hbound
    omega
  have total : (J p).card + (J q).card = Fintype.card Y := by
    rw [← card_union_of_disjoint outDisj, outUnion, card_univ]
  have rowTotal := card_cover (R r) J (row r)
  have colPair (t : T) (ht : t ∈ R r) (s : T) (hs : s ∈ O)
      (y : Y) (hyt : y ∈ J t) (hys : y ∈ J s) :
      (I t).card + (I s).card = Fintype.card X := by
    have hts : t ≠ s := fun e => (mem_sdiff.mp hs).2 (e ▸ ht)
    have fiber : C y = {t, s} := by
      ext k
      simp only [mem_insert, mem_singleton, memC]
      constructor
      · intro hy
        by_cases hk : k ∈ R r
        · exact Or.inl ((row r y).unique ⟨hk, hy⟩ ⟨ht, hyt⟩)
        · have hkO := outMem.mp (mem_sdiff.mpr ⟨mem_univ k, hk⟩ : k ∈ O)
          rcases outMem.mp hs with rfl | rfl
          · rcases hkO with rfl | rfl
            · exact Or.inr rfl
            · exact (disjoint_left.mp outDisj hys hy).elim
          · rcases hkO with rfl | rfl
            · exact (disjoint_left.mp outDisj hy hys).elim
            · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact hyt
        · exact hys
    have h := card_cover (C y) I (col y)
    rwa [fiber, sum_insert (by simpa using hts), sum_singleton] at h
  refine ⟨by omega, ?_⟩
  by_cases he : I p = I q
  · have sameSize : (J p).card = (J q).card := by rw [← sq, ← sq, he]
    have innerSize (t : T) (ht : t ∈ R r) :
        (J t).card = Fintype.card X - (J p).card := by
      obtain ⟨y, hy⟩ := positive t
      have hyO : y ∈ J p ∪ J q := by rw [outUnion]; exact mem_univ _
      rcases mem_union.mp hyO with hyp | hyq
      · have h := colPair t ht p (outMem.mpr (Or.inl rfl)) y hy hyp
        rw [sq, sq] at h
        omega
      · have h := colPair t ht q (outMem.mpr (Or.inr rfl)) y hy hyq
        rw [sq, sq] at h
        omega
    rw [sum_congr rfl innerSize, sum_const, three, nsmul_eq_mul] at rowTotal
    refine ⟨(J p).card / 3, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · have hdiff : (∃ x, x ∈ I p ∧ x ∉ I q) ∨ (∃ x, x ∈ I q ∧ x ∉ I p) := by
      by_contra! h
      exact he (Subset.antisymm h.1 h.2)
    have split (s t : T) (hs : s ∈ O) (ht : t ∈ O) (hst : s ≠ t)
        (x : X) (hx : x ∈ I s) (hxt : x ∉ I t) :
        ∃ d : ℕ, 0 < d ∧ Fintype.card X = 6 * d ∧ Fintype.card Y = 7 * d := by
      have hO (k : T) : k ∈ O ↔ k = s ∨ k = t := by
        rw [outMem]
        rcases outMem.mp hs with rfl | rfl <;>
          rcases outMem.mp ht with rfl | rfl
        · exact (hst rfl).elim
        · rfl
        · exact or_comm
        · exact (hst rfl).elim
      have hdis : Disjoint (J s) (J t) := by
        rcases outMem.mp hs with rfl | rfl <;>
          rcases outMem.mp ht with rfl | rfl
        · exact (hst rfl).elim
        · exact outDisj
        · exact outDisj.symm
        · exact (hst rfl).elim
      have htot : (J s).card + (J t).card = Fintype.card Y := by
        rcases outMem.mp hs with rfl | rfl <;>
          rcases outMem.mp ht with rfl | rfl
        · exact (hst rfl).elim
        · exact total
        · exact (Nat.add_comm _ _).trans total
        · exact (hst rfl).elim
      let A := (R r).filter fun k => x ∉ I k
      let B := (R r).filter fun k => x ∈ I k
      have part : A.card + B.card = 3 := by
        simpa [A, B, three, Nat.add_comm] using
          (card_filter_add_card_filter_not (s := R r) (p := fun k => x ∈ I k))
      have select {k y} (hk : k ∈ R r) (hy : y ∈ J k) :
          (y ∈ J s ↔ x ∉ I k) ∧ (y ∈ J t ↔ x ∈ I k) := by
        have ht' : k ≠ s := fun e => (mem_sdiff.mp hs).2 (e ▸ hk)
        have hsplit : y ∈ J s ∨ y ∈ J t := by
          obtain ⟨l, hl, hyl⟩ := outCover y
          rcases (hO l).mp hl with rfl | rfl
          · exact Or.inl hyl
          · exact Or.inr hyl
        have hys (h : y ∈ J s) : x ∉ I k :=
          fun hxk => ht' ((cover x y).unique ⟨hxk, hy⟩ ⟨hx, h⟩)
        have hyt (h : y ∈ J t) : x ∈ I k := by
          obtain ⟨l, hl, _⟩ := cover x y
          have hlR : l ∈ R r := by
            by_contra hn
            have hlO : l ∈ O := mem_sdiff.mpr ⟨mem_univ _, hn⟩
            rcases (hO l).mp hlO with rfl | rfl
            · exact disjoint_left.mp hdis hl.2 h
            · exact hxt hl.1
          have e := (row r y).unique ⟨hlR, hl.2⟩ ⟨hk, hy⟩
          exact e ▸ hl.1
        exact ⟨⟨hys, fun hn => hsplit.resolve_right (fun h => hn (hyt h))⟩,
          ⟨hyt, fun hm => hsplit.resolve_left (fun h => hys h hm)⟩⟩
      have band (l : T) (hl : l ∈ O) (S : Finset T) (hS : S ⊆ R r)
          (belongs : ∀ k ∈ R r, ∀ y ∈ J k, y ∈ J l ↔ k ∈ S) :
          0 < S.card ∧ (J l).card = S.card * (Fintype.card X - (J l).card) := by
        obtain ⟨y, hy⟩ := positive l
        obtain ⟨k, hk, _⟩ := row r y
        have hpos := card_pos.mpr ⟨k, (belongs k hk.1 y hk.2).mp hy⟩
        have hUnion : S.biUnion J = J l := by
          ext z
          rw [mem_biUnion]
          constructor
          · rintro ⟨j, hj, hz⟩
            exact (belongs j (hS hj) z hz).mpr hj
          · intro hz
            obtain ⟨j, hj, _⟩ := row r z
            exact ⟨j, (belongs j hj.1 z hj.2).mp hz, hj.2⟩
        have hDisj : (S : Set T).PairwiseDisjoint J := by
          intro i hi j hj hij
          exact disjoint_left.mpr fun z hzi hzj =>
            hij ((row r z).unique ⟨hS hi, hzi⟩ ⟨hS hj, hzj⟩)
        have hsum (j : T) (hj : j ∈ S) :
            (J j).card = Fintype.card X - (J l).card := by
          obtain ⟨z, hz⟩ := positive j
          have h := colPair j (hS hj) l hl z hz ((belongs j (hS hj) z hz).mpr hj)
          rw [sq, sq] at h
          omega
        refine ⟨hpos, ?_⟩
        calc
          (J l).card = (S.biUnion J).card := congrArg Finset.card hUnion.symm
          _ = S.card * (Fintype.card X - (J l).card) := by
            rw [card_biUnion hDisj, sum_congr rfl hsum, sum_const, nsmul_eq_mul, Nat.cast_id]
      obtain ⟨hA, eqA⟩ := band s hs A (filter_subset _ _) (by
        intro k hk y hy
        simpa [A, hk] using (select hk hy).1)
      obtain ⟨hB, eqB⟩ := band t ht B (filter_subset _ _) (by
        intro k hk y hy
        simpa [B, hk] using (select hk hy).2)
      rcases (show A.card = 1 ∧ B.card = 2 ∨ A.card = 2 ∧ B.card = 1 by omega)
        with ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals
        rw [h1] at eqA
        rw [h2] at eqB
        exact ⟨Fintype.card X / 6, by omega, by omega, by omega⟩
    have hp := outMem.mpr (Or.inl rfl : p = p ∨ p = q)
    have hq := outMem.mpr (Or.inr rfl : q = p ∨ q = q)
    obtain ⟨d, hd, hX, hY⟩ := hdiff.elim
      (fun ⟨x, hx, hx'⟩ => split p q hp hq hpq x hx hx')
      (fun ⟨x, hx, hx'⟩ => split q p hq hp hpq.symm x hx hx')
    exact ⟨d, hd, Or.inr ⟨hX, hY⟩⟩

private def band {n : ℕ} (lo hi : ℕ) (h : hi ≤ n) : Finset (Fin n) :=
  (Ico lo hi).attachFin fun _ hx => (mem_Ico.mp hx).2.trans_le h

private theorem mem_band {n lo hi : ℕ} {h : hi ≤ n} {x : Fin n} :
    x ∈ band lo hi h ↔ lo ≤ x.val ∧ x.val < hi := by
  rw [band, mem_attachFin, mem_Ico]

private theorem card_band {n lo hi : ℕ} {h : hi ≤ n} :
    (band lo hi h).card = hi - lo := by
  rw [band, card_attachFin, Nat.card_Ico]

private theorem from_intervals {a b : ℕ} (loX loY side : Fin 5 → ℕ)
    (boundsX : ∀ t, loX t + side t ≤ a) (boundsY : ∀ t, loY t + side t ≤ b)
    (size : ∀ t, 0 < side t ∧ side t < a)
    (tile : ∀ x < a, ∀ y < b, ∃! t, (loX t ≤ x ∧ x < loX t + side t) ∧
      (loY t ≤ y ∧ y < loY t + side t)) :
    ∃ (I : Fin 5 → Finset (Fin a)) (J : Fin 5 → Finset (Fin b)),
      (∀ t, (I t).card = (J t).card ∧ (J t).Nonempty ∧ (I t).card < a) ∧
      ∀ x y, ∃! t, x ∈ I t ∧ y ∈ J t := by
  refine ⟨fun t => band (loX t) (loX t + side t) (boundsX t),
    fun t => band (loY t) (loY t + side t) (boundsY t), ?_, ?_⟩
  · intro t
    have := size t
    simp only [card_band, Nat.add_sub_cancel_left, ← card_pos]
    exact ⟨True.intro, this⟩
  · intro x y
    simpa only [mem_band] using tile x.val x.isLt y.val y.isLt

private theorem witness {a b d : ℕ} (hd : 0 < d)
    (dims : (a = 5 * d ∧ b = 6 * d) ∨ (a = 6 * d ∧ b = 7 * d)) :
    ∃ (I : Fin 5 → Finset (Fin a)) (J : Fin 5 → Finset (Fin b)),
      (∀ t, (I t).card = (J t).card ∧ (J t).Nonempty ∧ (I t).card < a) ∧
      ∀ x y, ∃! t, x ∈ I t ∧ y ∈ J t := by
  rcases dims with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let loX : Fin 5 → ℕ := ![0, 0, 3 * d, 3 * d, 3 * d]
    let loY : Fin 5 → ℕ := ![0, 3 * d, 0, 2 * d, 4 * d]
    let side : Fin 5 → ℕ := ![3 * d, 3 * d, 2 * d, 2 * d, 2 * d]
    apply from_intervals loX loY side
    · intro t
      fin_cases t <;> simp [loX, side] <;> omega
    · intro t
      fin_cases t <;> simp [loY, side] <;> omega
    · intro t
      fin_cases t <;> simp [side] <;> omega
    · intro x hx y hy
      suffices ∃ t, (loX t ≤ x ∧ x < loX t + side t) ∧ (loY t ≤ y ∧ y < loY t + side t) by
        obtain ⟨t, ht⟩ := this
        refine ⟨t, ht, ?_⟩
        intro s hs
        fin_cases t <;> fin_cases s <;> simp [loX, loY, side] at ht hs ⊢ <;> omega
      by_cases h : x < 3 * d
      · by_cases h' : y < 3 * d
        · exact ⟨0, by simp [loX, loY, side]; omega⟩
        · exact ⟨1, by simp [loX, loY, side]; omega⟩
      · by_cases h' : y < 2 * d
        · exact ⟨2, by simp [loX, loY, side]; omega⟩
        · by_cases h'' : y < 4 * d
          · exact ⟨3, by simp [loX, loY, side]; omega⟩
          · exact ⟨4, by simp [loX, loY, side]; omega⟩
  · let loX : Fin 5 → ℕ := ![0, 3 * d, 0, 4 * d, 4 * d]
    let loY : Fin 5 → ℕ := ![0, 0, 3 * d, 3 * d, 5 * d]
    let side : Fin 5 → ℕ := ![3 * d, 3 * d, 4 * d, 2 * d, 2 * d]
    apply from_intervals loX loY side
    · intro t
      fin_cases t <;> simp [loX, side] <;> omega
    · intro t
      fin_cases t <;> simp [loY, side] <;> omega
    · intro t
      fin_cases t <;> simp [side] <;> omega
    · intro x hx y hy
      suffices ∃ t, (loX t ≤ x ∧ x < loX t + side t) ∧ (loY t ≤ y ∧ y < loY t + side t) by
        obtain ⟨t, ht⟩ := this
        refine ⟨t, ht, ?_⟩
        intro s hs
        fin_cases t <;> fin_cases s <;> simp [loX, loY, side] at ht hs ⊢ <;> omega
      by_cases h : y < 3 * d
      · by_cases h' : x < 3 * d
        · exact ⟨0, by simp [loX, loY, side]; omega⟩
        · exact ⟨1, by simp [loX, loY, side]; omega⟩
      · by_cases h' : x < 4 * d
        · exact ⟨2, by simp [loX, loY, side]; omega⟩
        · by_cases h'' : y < 5 * d
          · exact ⟨3, by simp [loX, loY, side]; omega⟩
          · exact ⟨4, by simp [loX, loY, side]; omega⟩

open RectangularBlockPartition (Active)

/-- With a budget of five, the nonspanning partitions have exactly five positive blocks
and occur in precisely the two stated families of dimensions. The index carrier can
have extra labels, which represent empty blocks. -/
theorem nonspanning_iff (ha : 0 < Fintype.card X) (hab : Fintype.card X < Fintype.card Y)
    (n : ℕ) (budget : n ≤ 5) :
    (∃ (I : T → Finset X) (J : T → Finset Y),
      (∀ t, (I t).card = (J t).card ∧ (I t).card < Fintype.card X) ∧
      (∀ x y, ∃! t, x ∈ I t ∧ y ∈ J t) ∧ Fintype.card (Active J) = n) ↔
    n = 5 ∧ 5 ≤ Fintype.card T ∧ ∃ d : ℕ, 0 < d ∧
      ((Fintype.card X = 5 * d ∧ Fintype.card Y = 6 * d) ∨
       (Fintype.card X = 6 * d ∧ Fintype.card Y = 7 * d)) := by
  classical
  constructor
  · rintro ⟨I, J, sq, cover, count⟩
    have activeCover (x : X) (y : Y) :
        ∃! t : Active J, x ∈ I t.val ∧ y ∈ J t.val := by
      obtain ⟨t, ht, hu⟩ := cover x y
      exact ⟨⟨t, ⟨y, ht.2⟩⟩, ht, fun s hs => Subtype.ext (hu s.val hs)⟩
    obtain ⟨hFive, hdims⟩ := necessity (fun t : Active J => I t.val)
      (fun t => J t.val) ha hab (fun t => (sq t.val).1) (fun t => t.property)
      (fun t => (sq t.val).2) activeCover (count.symm ▸ budget)
    have hle := Fintype.card_le_of_embedding (Function.Embedding.subtype fun t => (J t).Nonempty)
    exact ⟨count.symm.trans hFive, hFive ▸ hle, hdims⟩
  · rintro ⟨rfl, ht, d, hd, dims⟩
    obtain ⟨I₀, J₀, hsize, hcover⟩ := witness hd dims
    let ex := Fintype.equivFin X
    let ey := Fintype.equivFin Y
    let et := Fintype.equivFin T
    let I (t : T) := if h : (et t).val < 5 then (I₀ ⟨_, h⟩).map ex.symm.toEmbedding else ∅
    let J (t : T) := if h : (et t).val < 5 then (J₀ ⟨_, h⟩).map ey.symm.toEmbedding else ∅
    let label (i : Fin 5) := et.symm (Fin.castLE ht i)
    have labelVal (i : Fin 5) : (et (label i)).val = i.val := by simp [label]
    have labelInjective : Function.Injective label :=
      fun i j h => Fin.ext ((labelVal i).symm.trans ((congrArg (fun t => (et t).val) h).trans
        (labelVal j)))
    have memI {t : T} {x : X} {h : (et t).val < 5} :
        x ∈ I t ↔ ex x ∈ I₀ ⟨_, h⟩ := by simp [I, dite_eq_left h]
    have memJ {t : T} {y : Y} {h : (et t).val < 5} :
        y ∈ J t ↔ ey y ∈ J₀ ⟨_, h⟩ := by simp [J, dite_eq_left h]
    have active (t : T) : (J t).Nonempty ↔ (et t).val < 5 := by
      by_cases h : (et t).val < 5
      · simp [J, h, (hsize ⟨_, h⟩).2.1]
      · simp [J, dite_eq_right h, h]
    refine ⟨I, J, ?_, ?_, ?_⟩
    · intro t
      by_cases h : (et t).val < 5
      · simpa [I, J, dite_eq_left h] using
          And.intro (hsize ⟨_, h⟩).1 (hsize ⟨_, h⟩).2.2
      · simp [I, J, dite_eq_right h, ha]
    · intro x y
      obtain ⟨i, hi, hu⟩ := hcover (ex x) (ey y)
      have hv : (et (label i)).val < 5 := labelVal i ▸ i.isLt
      have he : (⟨(et (label i)).val, hv⟩ : Fin 5) = i := Fin.ext (labelVal i)
      refine ⟨label i, ⟨memI.mpr (he.symm ▸ hi.1), memJ.mpr (he.symm ▸ hi.2)⟩, ?_⟩
      intro t hxy
      have h := (active t).mp ⟨y, hxy.2⟩
      have eq := hu ⟨_, h⟩ ⟨(memI (h := h)).mp hxy.1, (memJ (h := h)).mp hxy.2⟩
      apply et.injective
      exact Fin.ext ((congrArg Fin.val eq).trans (labelVal i).symm)
    · let f : Fin 5 → Active J := fun i =>
        ⟨label i, (active _).mpr (labelVal i ▸ i.isLt)⟩
      have hf : Function.Bijective f := by
        refine ⟨fun i j h => labelInjective (congrArg Subtype.val h), ?_⟩
        intro t
        refine ⟨⟨(et t.val).val, (active t.val).mp t.property⟩, Subtype.ext ?_⟩
        apply et.injective
        exact Fin.ext (labelVal _)
      simpa using (Fintype.card_congr (Equiv.ofBijective f hf)).symm

end D5.S3.Quantum.TensorNetworks.BridgeGraph.FiveSquareNonspanning
