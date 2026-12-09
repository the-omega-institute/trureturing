/- GID: D5/S3/Quantum/TensorNetworks/BridgeGraph/SquareBlockSmallPartitions
   generality: I
   mirror-B: D5/B/S3/Quantum/TensorNetworks/BridgeGraph/SquareBlockSmallPartitions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Classify square Cartesian partitions through five nonempty blocks. -/

import D5.S3.Quantum.TensorNetworks.BridgeGraph.FiveSquareNonspanning

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation

/-! A short-side strip recurrence for square Cartesian partitions of finite sets. -/

namespace D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions

open Finset
open scoped BigOperators

universe u v w

open scoped Classical in
/-- Existence of a square Cartesian partition with at most the given number of nonempty blocks. -/
def HasPartition (X : Type u) (Y : Type v) (k : ℕ) : Prop :=
  ∃ (T : Type w) (_ : Fintype T) (I : T → Finset X) (J : T → Finset Y),
    (∀ t, (I t).card = (J t).card) ∧
    (∀ x y, ∃! t, x ∈ I t ∧ y ∈ J t) ∧
    (univ.filter fun t => (J t).Nonempty).card ≤ k

/-- The dimension families, with their least budgets, for ordered positive dimensions. -/
def BudgetFits (k a b : ℕ) : Prop :=
  ∃ d > 0,
    (1 ≤ k ∧ a = d ∧ b = d) ∨
    (2 ≤ k ∧ a = d ∧ b = 2 * d) ∨
    (3 ≤ k ∧ a = d ∧ b = 3 * d) ∨
    (3 ≤ k ∧ a = 2 * d ∧ b = 3 * d) ∨
    (4 ≤ k ∧ a = d ∧ b = 4 * d) ∨
    (4 ≤ k ∧ a = 2 * d ∧ b = 5 * d) ∨
    (4 ≤ k ∧ a = 3 * d ∧ b = 4 * d) ∨
    (4 ≤ k ∧ a = 3 * d ∧ b = 5 * d)

private def Tiles {X Y : Type*} (A : Finset X) (B : Finset Y) (k : ℕ) : Prop :=
  ∃ (I : Fin k → Finset X) (J : Fin k → Finset Y),
    (∀ t, I t ⊆ A) ∧ (∀ t, J t ⊆ B) ∧
    (∀ t, (I t).card = (J t).card) ∧
    ∀ x ∈ A, ∀ y ∈ B, ∃! t, x ∈ I t ∧ y ∈ J t

private theorem tiles_swap {X Y : Type*} {A : Finset X} {B : Finset Y} {k : ℕ} :
    Tiles A B k ↔ Tiles B A k := by
  constructor
  · rintro ⟨I, J, hI, hJ, he, hc⟩
    exact ⟨J, I, hJ, hI, fun t => (he t).symm, fun y hy x hx => by
      simpa only [and_comm] using hc x hx y hy⟩
  · rintro ⟨J, I, hJ, hI, he, hc⟩
    exact ⟨I, J, hI, hJ, fun t => (he t).symm, fun x hx y hy => by
      simpa only [and_comm] using hc y hy x hx⟩

private theorem full_short_side {X Y : Type*} {A : Finset X} {B : Finset Y}
    {k : ℕ} (hk : k ≤ 4) (hA : A.Nonempty) (hlt : A.card < B.card)
    {I : Fin k → Finset X} {J : Fin k → Finset Y}
    (hI : ∀ t, I t ⊆ A) (hJ : ∀ t, J t ⊆ B)
    (he : ∀ t, (I t).card = (J t).card)
    (hc : ∀ x ∈ A, ∀ y ∈ B, ∃! t, x ∈ I t ∧ y ∈ J t) :
    ∃ t, I t = A := by
  classical
  by_contra h
  let R (x : X) := (univ : Finset (Fin k)).filter fun t => x ∈ I t
  let C (y : Y) := (univ : Finset (Fin k)).filter fun t => y ∈ J t
  have hR (x : X) (t : Fin k) : t ∈ R x ↔ x ∈ I t := by simp [R]
  have hC (y : Y) (t : Fin k) : t ∈ C y ↔ y ∈ J t := by simp [C]
  have col_degree (y : Y) (hy : y ∈ B) : 2 ≤ (C y).card := by
    by_contra hn
    obtain ⟨x, hx⟩ := hA
    obtain ⟨t, ht, _⟩ := hc x hx y hy
    apply h
    refine ⟨t, Subset.antisymm (hI t) ?_⟩
    intro x' hx'
    obtain ⟨s, hs, _⟩ := hc x' hx' y hy
    have hst := card_le_one_iff.mp (show (C y).card ≤ 1 by omega)
      ((hC y s).2 hs.2) ((hC y t).2 ht.2)
    simpa only [hst] using hs.1
  have incident_total : ∑ x ∈ A, (R x).card = ∑ y ∈ B, (C y).card := by
    have hrow := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun x t => x ∈ I t) (s := A) (t := univ)
    have hcol := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun y t => y ∈ J t) (s := B) (t := univ)
    have row_filter (t : Fin k) : A.bipartiteBelow (fun x t => x ∈ I t) t = I t := by
      ext x
      exact (mem_bipartiteBelow _).trans (and_iff_right_of_imp (fun hx => hI t hx))
    have col_filter (t : Fin k) : B.bipartiteBelow (fun y t => y ∈ J t) t = J t := by
      ext y
      exact (mem_bipartiteBelow _).trans (and_iff_right_of_imp (fun hy => hJ t hy))
    simp only [row_filter] at hrow
    simp only [col_filter] at hcol
    calc
      ∑ x ∈ A, (R x).card = ∑ t, (I t).card := hrow
      _ = ∑ t, (J t).card := sum_congr rfl fun t _ => he t
      _ = ∑ y ∈ B, (C y).card := hcol.symm
  obtain ⟨x, hx, hxdeg⟩ : ∃ x ∈ A, 3 ≤ (R x).card := by
    by_contra! hn
    have hupper : (∑ x ∈ A, (R x).card) ≤ A.card * 2 := by
      calc
        _ ≤ ∑ _x ∈ A, 2 := sum_le_sum fun x hx => Nat.le_of_lt_succ (hn x hx)
        _ = _ := by simp
    have hlower : B.card * 2 ≤ ∑ y ∈ B, (C y).card := by
      calc
        _ = ∑ _y ∈ B, 2 := by simp
        _ ≤ _ := sum_le_sum col_degree
    omega
  let outside := (univ : Finset (Fin k)) \ R x
  have hout : outside.card ≤ 1 := by
    dsimp [outside]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have extra (y : Y) (hy : y ∈ B) : ∃ t ∈ outside, y ∈ J t := by
    obtain ⟨t, ht, hu⟩ := hc x hx y hy
    by_contra! hn
    have hsmall : (C y).card ≤ 1 := card_le_one_iff.mpr fun {s r} hs hr => by
      have ha (q : Fin k) (hq : q ∈ C y) : q = t := by
        have hqJ := (hC _ _).1 hq
        have hqR : q ∈ R x := by
          by_contra hnot
          exact hn q (by simp [outside, hnot]) hqJ
        exact hu q ⟨(hR _ _).1 hqR, hqJ⟩
      exact (ha s hs).trans (ha r hr).symm
    have := col_degree y hy
    omega
  obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < B.card)
  obtain ⟨t, ht, _⟩ := extra y hy
  have hall : B ⊆ J t := by
    intro y' hy'
    obtain ⟨s, hs, hsy⟩ := extra y' hy'
    simpa only [card_le_one_iff.mp hout hs ht] using hsy
  have hleft := card_le_card (hI t)
  have hright := card_le_card hall
  have hmatch := he t
  omega

open scoped Classical in
private theorem restrict_strip_right {X Y : Type*} {A : Finset X} {B : Finset Y} {k : ℕ}
    {I : Fin (k + 1) → Finset X} {J : Fin (k + 1) → Finset Y}
    (hI : ∀ t, I t ⊆ A) (hJ : ∀ t, J t ⊆ B)
    (he : ∀ t, (I t).card = (J t).card)
    (hc : ∀ x ∈ A, ∀ y ∈ B, ∃! t, x ∈ I t ∧ y ∈ J t)
    (t : Fin (k + 1)) (ht : I t = A) :
    ∃ C ⊆ B, C.card = A.card ∧ Tiles A (B \ C) k := by
  classical
  refine ⟨J t, hJ t, by rw [← he t, ht], I ∘ t.succAbove, J ∘ t.succAbove,
    fun s => hI _, ?_, fun s => he _, ?_⟩
  · intro s y hy
    refine mem_sdiff.mpr ⟨hJ _ hy, ?_⟩
    intro hyt
    have hn : (I (t.succAbove s)).Nonempty := card_pos.mp (by rw [he]; exact card_pos.mpr ⟨y, hy⟩)
    obtain ⟨x, hx⟩ := hn
    exact Fin.succAbove_ne t s ((hc x (hI _ hx) y (hJ _ hy)).unique
      ⟨hx, hy⟩ ⟨ht ▸ hI _ hx, hyt⟩)
  · intro x hx y hy
    obtain ⟨s, hs, hu⟩ := hc x hx y (mem_sdiff.mp hy).1
    have hst : s ≠ t := fun e => (mem_sdiff.mp hy).2 (e ▸ hs.2)
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hst
    exact ⟨r, hs, fun r' hr' => Fin.succAbove_right_injective (hu _ hr')⟩

open scoped Classical in
private theorem restore_strip_right {X Y : Type*} {A : Finset X} {B : Finset Y} {k : ℕ} :
    (∃ C ⊆ B, C.card = A.card ∧ Tiles A (B \ C) k) → Tiles A B (k + 1) := by
  classical
  rintro ⟨C, hC, heq, I, J, hI, hJ, he, hc⟩
  refine ⟨Fin.cases A I, Fin.cases C J, ?_, ?_, ?_, ?_⟩
  · intro t
    refine Fin.cases ?_ (fun s => ?_) t
    · simp
    · simpa using hI s
  · intro t
    refine Fin.cases ?_ (fun s => ?_) t
    · simpa using hC
    · simpa using (hJ s).trans (sdiff_subset (s := B) (t := C))
  · intro t
    refine Fin.cases ?_ (fun s => ?_) t
    · simpa using heq.symm
    · simpa using he s
  · intro x hx y hy
    by_cases h : y ∈ C
    · refine ⟨0, by simpa using And.intro hx h, ?_⟩
      intro t
      refine Fin.cases (by simp) (fun s hs => ?_) t
      exact ((mem_sdiff.mp (hJ s (by simpa using hs.2))).2 h).elim
    · obtain ⟨s, hs, hu⟩ := hc x hx y (mem_sdiff.mpr ⟨hy, h⟩)
      refine ⟨s.succ, by simpa using hs, ?_⟩
      intro t
      refine Fin.cases (fun ht => ?_) (fun r hr => ?_) t
      · exact (h (by simpa using ht.2)).elim
      · exact congrArg Fin.succ (hu r (by simpa using hr))

open scoped Classical in
private theorem strip_right {X Y : Type*} {A : Finset X} {B : Finset Y} {k : ℕ}
    (hk : k + 1 ≤ 4) (hA : A.Nonempty) (hlt : A.card < B.card) :
    Tiles A B (k + 1) ↔ ∃ C ⊆ B, C.card = A.card ∧ Tiles A (B \ C) k := by
  classical
  refine ⟨?_, restore_strip_right⟩
  rintro ⟨I, J, hI, hJ, he, hc⟩
  obtain ⟨t, ht⟩ := full_short_side hk hA hlt hI hJ he hc
  exact restrict_strip_right hI hJ he hc t ht

private theorem tiles_square {X Y : Type*} {A : Finset X} {B : Finset Y}
    (he : A.card = B.card) (k : ℕ) : Tiles A B (k + 1) := by
  refine ⟨Fin.cases A (fun _ => ∅), Fin.cases B (fun _ => ∅), ?_, ?_, ?_, ?_⟩
  · intro t
    exact Fin.cases (by simp) (fun _ => by simp) t
  · intro t
    exact Fin.cases (by simp) (fun _ => by simp) t
  · intro t
    exact Fin.cases (by simpa using he) (fun _ => by simp) t
  · intro x hx y hy
    refine ⟨0, by simpa using And.intro hx hy, ?_⟩
    intro t
    exact Fin.cases (by simp) (fun _ => by simp) t

private theorem budget_step {a b k : ℕ} (hk : k < 4) (hlt : a < b) :
    BudgetFits (k + 1) a b ↔ BudgetFits k (min a (b - a)) (max a (b - a)) := by
  unfold BudgetFits
  apply exists_congr
  intro d
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, ?_⟩
    rcases h with h | h | h | h | h | h | h | h
    · omega
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · rintro ⟨hd, h⟩
    refine ⟨hd, ?_⟩
    rcases h with h | h | h | h | h | h | h | h
    · exact Or.inr (Or.inl (by omega))
    · by_cases hab : a ≤ b - a
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · by_cases hab : a ≤ b - a
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    · by_cases hab : a ≤ b - a
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))
    all_goals omega

private theorem tiles_budget_iff {X Y : Type*} (k : ℕ) (hk : k ≤ 4)
    (A : Finset X) (B : Finset Y) (hA : A.Nonempty) (hB : B.Nonempty) :
    Tiles A B k ↔ BudgetFits k (min A.card B.card) (max A.card B.card) := by
  classical
  induction k generalizing A B with
  | zero =>
    constructor
    · rintro ⟨I, J, _, _, _, hc⟩
      obtain ⟨x, hx⟩ := hA
      obtain ⟨y, hy⟩ := hB
      obtain ⟨t, _⟩ := hc x hx y hy
      exact t.elim0
    · simp [BudgetFits]
  | succ k ih =>
    have hStep (a b : ℕ) (hab : a < b) :=
      budget_step (k := k) (by omega) hab
    rcases lt_trichotomy A.card B.card with hlt | heq | hgt
    · rw [Nat.min_eq_left hlt.le, Nat.max_eq_right hlt.le, hStep _ _ hlt,
        strip_right hk hA hlt]
      have remainder (C : Finset Y) (hC : C ⊆ B) (he : C.card = A.card) :
          Tiles A (B \ C) k ↔ BudgetFits k (min A.card (B.card - A.card))
            (max A.card (B.card - A.card)) := by
        have hcard : (B \ C).card = B.card - A.card := by
          rw [card_sdiff_of_subset hC, he]
        rw [ih (by omega) A (B \ C) hA (card_pos.mp (by omega)), hcard]
      constructor
      · rintro ⟨C, hC, he, ht⟩
        exact (remainder C hC he).1 ht
      · intro ht
        obtain ⟨C, hC, he⟩ := exists_subset_card_eq hlt.le
        exact ⟨C, hC, he, (remainder C hC he).2 ht⟩
    · exact ⟨fun _ => ⟨A.card, card_pos.mpr hA, Or.inl (by simp [← heq])⟩,
        fun _ => tiles_square heq k⟩
    · rw [Nat.min_eq_right hgt.le, Nat.max_eq_left hgt.le, hStep _ _ hgt,
        tiles_swap, strip_right hk hB hgt]
      have remainder (C : Finset X) (hC : C ⊆ A) (he : C.card = B.card) :
          Tiles B (A \ C) k ↔ BudgetFits k (min B.card (A.card - B.card))
            (max B.card (A.card - B.card)) := by
        have hcard : (A \ C).card = A.card - B.card := by
          rw [card_sdiff_of_subset hC, he]
        rw [tiles_swap, ih (by omega) (A \ C) B (card_pos.mp (by omega)) hB,
          hcard, min_comm, max_comm]
      constructor
      · rintro ⟨C, hC, he, ht⟩
        exact (remainder C hC he).1 ht
      · intro ht
        obtain ⟨C, hC, he⟩ := exists_subset_card_eq hgt.le
        exact ⟨C, hC, he, (remainder C hC he).2 ht⟩

private theorem tiles_univ_iff {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] (k : ℕ) :
    Tiles (univ : Finset X) (univ : Finset Y) k ↔ HasPartition.{u,v,w} X Y k := by
  classical
  constructor
  · rintro ⟨I, J, _, _, he, hc⟩
    let T := ULift.{w} (Fin k)
    let e : T ≃ Fin k := Equiv.ulift
    let : Fintype T := Fintype.ofEquiv (Fin k) e.symm
    refine ⟨T, inferInstance, I ∘ e, J ∘ e, fun t => he (e t), ?_, ?_⟩
    · intro x y
      obtain ⟨t, ht, hu⟩ := hc x (mem_univ _) y (mem_univ _)
      exact ⟨e.symm t, by simpa using ht, fun r hr => e.injective (by simpa using hu (e r) hr)⟩
    · exact (card_le_card (filter_subset _ _)).trans (by simp [card_univ, Fintype.card_congr e])
  · rintro ⟨T, inst, I, J, he, hc, hcount⟩
    let S := univ.filter fun t : T => (J t).Nonempty
    let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let tOf (i : Fin k) (hi : i.val < S.card) : S := e.symm ⟨i.val, hi⟩
    let I' (i : Fin k) := if hi : i.val < S.card then I (tOf i hi).val else ∅
    let J' (i : Fin k) := if hi : i.val < S.card then J (tOf i hi).val else ∅
    refine ⟨I', J', fun _ => subset_univ _, fun _ => subset_univ _, ?_, ?_⟩
    · intro i
      by_cases hi : i.val < S.card <;> simp [I', J', hi, he]
    · intro x _ y _
      obtain ⟨t, ht, hu⟩ := hc x y
      let s : S := ⟨t, mem_filter.mpr ⟨mem_univ _, ⟨y, ht.2⟩⟩⟩
      let i : Fin k := ⟨(e s).val, (e s).isLt.trans_le hcount⟩
      have hi : i.val < S.card := (e s).isLt
      have hti : tOf i hi = s := e.symm_apply_apply s
      refine ⟨i, by simpa [I', J', hi, hti, s] using ht, ?_⟩
      intro j hj
      by_cases hj' : j.val < S.card
      · have hjs : tOf j hj' = s := Subtype.ext (hu _ (by simpa [I', J', hj'] using hj))
        have hjEq : (⟨j.val, hj'⟩ : Fin S.card) = e s := e.symm_apply_eq.mp hjs
        exact Fin.ext (congrArg (fun j : Fin S.card => j.val) hjEq)
      · simp [I', hj'] at hj

/-- At every budget from one through four, square Cartesian partitions exist exactly at
the listed positive integer scales of the ordered dimensions. -/
theorem small_budget_iff {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (k : ℕ) (_hk : 1 ≤ k) (hfour : k ≤ 4) :
    HasPartition.{u,v,w} X Y k ↔
      BudgetFits k (min (Fintype.card X) (Fintype.card Y))
        (max (Fintype.card X) (Fintype.card Y)) := by
  rw [← tiles_univ_iff, tiles_budget_iff k hfour _ _ univ_nonempty univ_nonempty]
  simp

private theorem tiles_five_sorted {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [Nonempty X] (hab : Fintype.card X ≤ Fintype.card Y) :
    Tiles (univ : Finset X) (univ : Finset Y) 5 ↔
      Fintype.card X = Fintype.card Y ∨
      (Fintype.card X < Fintype.card Y ∧
        BudgetFits 4 (min (Fintype.card X) (Fintype.card Y - Fintype.card X))
          (max (Fintype.card X) (Fintype.card Y - Fintype.card X))) ∨
      (∃ d > 0, (Fintype.card X = 5 * d ∧ Fintype.card Y = 6 * d) ∨
        (Fintype.card X = 6 * d ∧ Fintype.card Y = 7 * d)) := by
  classical
  let A : Finset X := univ
  let B : Finset Y := univ
  have ha : 0 < Fintype.card X := Fintype.card_pos
  by_cases heq : Fintype.card X = Fintype.card Y
  · exact ⟨fun _ => Or.inl heq, fun _ => tiles_square (by simpa using heq) 4⟩
  have hlt : Fintype.card X < Fintype.card Y := lt_of_le_of_ne hab heq
  have remainder (C : Finset Y) (hC : C ⊆ B) (he : C.card = A.card) :
      Tiles A (B \ C) 4 ↔
        BudgetFits 4 (min (Fintype.card X) (Fintype.card Y - Fintype.card X))
          (max (Fintype.card X) (Fintype.card Y - Fintype.card X)) := by
    have hcard : (B \ C).card = Fintype.card Y - Fintype.card X := by
      rw [card_sdiff_of_subset hC, he]
      simp [A, B]
    rw [tiles_budget_iff 4 (by decide) A (B \ C) (card_pos.mp (by simpa [A] using ha))
      (card_pos.mp (by omega)), hcard]
    simp [A]
  constructor
  · rintro ⟨I, J, hI, hJ, he, hc⟩
    by_cases hspan : ∃ t, I t = A
    · obtain ⟨t, ht⟩ := hspan
      obtain ⟨C, hC, hsize, hp⟩ := restrict_strip_right hI hJ he hc t ht
      exact Or.inr (Or.inl ⟨hlt, (remainder C hC hsize).1 hp⟩)
    · let n := Fintype.card (RectangularBlockPartition.Active J)
      have hn : n ≤ 5 := by
        simpa [n] using Fintype.card_subtype_le (fun t : Fin 5 => (J t).Nonempty)
      have hsize (t : Fin 5) : (I t).card < Fintype.card X := by
        by_contra! h
        exact hspan ⟨t, eq_of_subset_of_card_le (hI t) (by simpa [A] using h)⟩
      have hcover (x : X) (y : Y) : ∃! t, x ∈ I t ∧ y ∈ J t :=
        hc x (mem_univ _) y (mem_univ _)
      have result := (FiveSquareNonspanning.nonspanning_iff (T := Fin 5) ha hlt n hn).1
        ⟨I, J, fun t => ⟨he t, hsize t⟩, hcover, rfl⟩
      exact Or.inr (Or.inr result.2.2)
  · rintro (he | ⟨_, hp⟩ | hdims)
    · exact (heq he).elim
    · have hle : A.card ≤ B.card := by simpa [A, B] using hab
      obtain ⟨C, hC, hsize⟩ := exists_subset_card_eq hle
      exact restore_strip_right ⟨C, hC, hsize, (remainder C hC hsize).2 hp⟩
    · obtain ⟨I, J, hsize, hcover, _⟩ :=
        (FiveSquareNonspanning.nonspanning_iff (T := Fin 5) ha hlt 5 (by decide)).2
          ⟨rfl, by simp, hdims⟩
      exact ⟨I, J, fun _ => subset_univ _, fun _ => subset_univ _, fun t => (hsize t).1,
        fun x _ y _ => hcover x y⟩

/-- At budget five, the sorted dimensions are equal, pass the four-block test after
removing a full shorter-side square, or belong to one of the two nonspanning families. -/
theorem budget_five_iff {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] :
    let a := min (Fintype.card X) (Fintype.card Y)
    let b := max (Fintype.card X) (Fintype.card Y)
    HasPartition.{u,v,w} X Y 5 ↔
      a = b ∨ (a < b ∧ BudgetFits 4 (min a (b - a)) (max a (b - a))) ∨
      (∃ d > 0, (a = 5 * d ∧ b = 6 * d) ∨ (a = 6 * d ∧ b = 7 * d)) := by
  dsimp only
  rw [← tiles_univ_iff]
  rcases le_total (Fintype.card X) (Fintype.card Y) with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact tiles_five_sorted h
  · rw [min_eq_right h, max_eq_left h, tiles_swap]
    exact tiles_five_sorted h

/-- The positive integer scales whose least square-block budget is five. -/
theorem least_five_iff {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] :
    let a := min (Fintype.card X) (Fintype.card Y)
    let b := max (Fintype.card X) (Fintype.card Y)
    (HasPartition.{u,v,w} X Y 5 ∧ ¬ HasPartition.{u,v,w} X Y 4) ↔
      ∃ d : ℕ, 0 < d ∧
        ((a, b) = (d, 5 * d) ∨ (a, b) = (2 * d, 7 * d) ∨
         (a, b) = (3 * d, 7 * d) ∨ (a, b) = (3 * d, 8 * d) ∨
         (a, b) = (4 * d, 5 * d) ∨ (a, b) = (4 * d, 7 * d) ∨
         (a, b) = (5 * d, 6 * d) ∨ (a, b) = (5 * d, 7 * d) ∨
         (a, b) = (5 * d, 8 * d) ∨ (a, b) = (6 * d, 7 * d)) := by
  dsimp only
  have hbudget := budget_five_iff.{u,v,w} (X := X) (Y := Y)
  dsimp only at hbudget
  rw [hbudget, small_budget_iff 4 (by decide) (by decide)]
  generalize hmin : min (Fintype.card X) (Fintype.card Y) = a
  generalize hmax : max (Fintype.card X) (Fintype.card Y) = b
  have ha : 0 < a := hmin ▸ lt_min Fintype.card_pos Fintype.card_pos
  clear hmin hmax
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨he | ⟨hab, d, hd, h⟩ | ⟨d, hd, h⟩, hfour⟩
    · exact (hfour ⟨a, ha, Or.inl (by omega)⟩).elim
    · rcases le_total a (b - a) with horder | horder
      · rw [min_eq_left horder, max_eq_right horder] at h
        rcases h with h | h | h | h | h | h | h | h
        · exact (hfour ⟨d, hd, by omega⟩).elim
        · exact (hfour ⟨d, hd, by omega⟩).elim
        · exact (hfour ⟨d, hd, by omega⟩).elim
        · exact (hfour ⟨d, hd, by omega⟩).elim
        · refine ⟨d, hd, Or.inl (?_)⟩
          omega
        · refine ⟨d, hd, Or.inr (Or.inl (?_))⟩
          omega
        · refine ⟨d, hd, Or.inr (Or.inr (Or.inl (?_)))⟩
          omega
        · refine ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inl (?_))))⟩
          omega
      · rw [min_eq_right horder, max_eq_left horder] at h
        rcases h with h | h | h | h | h | h | h | h
        · exact (hfour ⟨d, hd, by omega⟩).elim
        · exact (hfour ⟨d, hd, by omega⟩).elim
        · exact (hfour ⟨d, hd, by omega⟩).elim
        · exact (hfour ⟨d, hd, by omega⟩).elim
        · refine ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))⟩
          omega
        · refine ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))))⟩
          omega
        · refine ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))⟩
          omega
        · refine ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))))))⟩
          omega
    · rcases h with h | h
      · exact ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h)))))))⟩
      · exact ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))))))⟩
  · rintro ⟨d, hd, h⟩
    constructor
    · have strip (hlt : a < b)
          (residual : BudgetFits 4 (min a (b - a)) (max a (b - a))) :
          a = b ∨ (a < b ∧ BudgetFits 4 (min a (b - a)) (max a (b - a))) ∨
            (∃ d > 0, (a = 5 * d ∧ b = 6 * d) ∨ (a = 6 * d ∧ b = 7 * d)) :=
        Or.inr (Or.inl ⟨hlt, residual⟩)
      rcases h with h | h | h | h | h | h | h | h | h | h
      · refine strip (by omega) ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))⟩
        omega
      · refine strip (by omega) ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))⟩
        omega
      · refine strip (by omega) ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))))⟩
        omega
      · refine strip (by omega) ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_)))))))⟩
        omega
      · refine strip (by omega) ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))⟩
        omega
      · refine strip (by omega) ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_)))))))⟩
        omega
      · exact Or.inr (Or.inr ⟨d, hd, Or.inl h⟩)
      · refine strip (by omega) ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (?_))))))⟩
        omega
      · refine strip (by omega) ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_)))))))⟩
        omega
      · exact Or.inr (Or.inr ⟨d, hd, Or.inr h⟩)
    · rintro ⟨e, he, earlier⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        omega

/-- The book's five-by-six square-block routing partition attains the minimum of five. -/
theorem minimum_five {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (hX : Fintype.card X = 5) (hY : Fintype.card Y = 6) :
    HasPartition.{u,v,w} X Y 5 ∧
      ∀ k, HasPartition.{u,v,w} X Y k → 5 ≤ k := by
  classical
  constructor
  · apply (tiles_univ_iff 5).1
    let ex : X ≃ Fin 5 := Fintype.equivFinOfCardEq hX
    let ey : Y ≃ Fin 6 := Fintype.equivFinOfCardEq hY
    let topRows : Finset (Fin 5) := {0, 1, 2}
    let bottomRows : Finset (Fin 5) := {3, 4}
    let rows : Fin 5 → Finset (Fin 5) := ![topRows, topRows, bottomRows, bottomRows, bottomRows]
    let cols : Fin 5 → Finset (Fin 6) := ![{0, 1, 2}, {3, 4, 5}, {0, 1}, {2, 3}, {4, 5}]
    have equalCards : ∀ t, (rows t).card = (cols t).card := by
      decide +revert
    have covers : ∀ x y, ∃! t, x ∈ rows t ∧ y ∈ cols t := by
      unfold ExistsUnique
      decide +revert
    refine ⟨fun t => (rows t).map ex.symm.toEmbedding, fun t => (cols t).map ey.symm.toEmbedding,
      fun _ => subset_univ _, fun _ => subset_univ _, fun t => by simpa using equalCards t, ?_⟩
    intro x _ y _
    simpa using covers (ex x) (ey y)
  · have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    have : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
    intro k hp
    by_contra! hk
    obtain ⟨T, inst, I, J, he, hc, hcount⟩ := hp
    have hf : HasPartition.{u,v,w} X Y 4 :=
      ⟨T, inst, I, J, he, hc, hcount.trans (by omega)⟩
    have ht := (small_budget_iff 4 (by decide) (by decide)).1 hf
    rw [hX, hY] at ht
    obtain ⟨d, hd, ht⟩ := ht
    omega

end D5.S3.Quantum.TensorNetworks.BridgeGraph.SquareBlockSmallPartitions
