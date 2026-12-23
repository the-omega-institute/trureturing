/- GID: D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.Enumerative.Partition.Basic]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.claim; result=D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.result; claim=D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.claim
   digest: Allowed parts in growing blocks force arbitrarily late increases in the partition ratio. -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! The partition-ratio assertion of Castaño-Bernard and Luca (arXiv:2011.14601v1, §4). -/

namespace D5.S3.Combinatorics.Partitions.CastanoBernardLucaPartitionRatioRefutation

open Finset
open scoped BigOperators

private abbrev Parts (A : Set ℕ) (n : ℕ) :=
  {p : Nat.Partition n // ∀ a ∈ p.parts, a ∈ A}

private noncomputable instance (A : Set ℕ) (n : ℕ) : Fintype (Parts A n) :=
  Fintype.ofFinite _

/-- The ordinary partition coefficient for the allowed positive parts in `A`. -/
noncomputable def coefficient (A : Set ℕ) (n : ℕ) : ℕ :=
  by
  classical
  exact (Nat.Partition.restricted n (fun a => a ∈ A)).card

private theorem coefficient_eq_card (A : Set ℕ) (n : ℕ) :
    coefficient A n = Fintype.card (Parts A n) := by
  classical
  unfold coefficient
  rw [← Fintype.card_coe (Nat.Partition.restricted n (fun a => a ∈ A))]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  simp [Nat.Partition.restricted]

private def cut (p : Nat.Partition n) (s : Multiset ℕ) (h : s ⊆ p.parts) :
    Nat.Partition s.sum :=
  ⟨s, fun hi => p.parts_pos (h hi), rfl⟩

private theorem partPair_heq {A B : Set ℕ} {n i j : ℕ}
    {p : Parts B i × Parts A (n - i)} {q : Parts B j × Parts A (n - j)}
    (hb : p.1.1.parts = q.1.1.parts) (ha : p.2.1.parts = q.2.1.parts) : HEq p q := by
  have hij : i = j := by rw [← p.1.1.parts_sum, ← q.1.1.parts_sum, hb]
  subst j
  exact heq_of_eq (Prod.ext (Subtype.ext (Nat.Partition.ext hb))
    (Subtype.ext (Nat.Partition.ext ha)))

set_option maxHeartbeats 1000000 in
private theorem coefficient_union (A B : Set ℕ) (hAB : Disjoint A B) (n : ℕ) :
    coefficient (A ∪ B) n =
      ∑ i ∈ range (n + 1), coefficient B i * coefficient A (n - i) := by
  classical
  have splitSum (p : Nat.Partition n) :
      (p.parts.filter (· ∈ B)).sum + (p.parts.filter (· ∉ B)).sum = n := by
    rw [← Multiset.sum_add, Multiset.filter_add_not, p.parts_sum]
  have memB (p : Parts (A ∪ B) n) (a : ℕ) :
      a ∈ p.1.parts.filter (· ∈ B) → a ∈ B := fun h => (Multiset.mem_filter.mp h).2
  have memA (p : Parts (A ∪ B) n) (a : ℕ) :
      a ∈ p.1.parts.filter (· ∉ B) → a ∈ A := by
    intro h
    obtain ⟨hp, hB⟩ := Multiset.mem_filter.mp h
    exact (p.2 a hp).resolve_right hB
  let e : Parts (A ∪ B) n ≃ Σ i : Fin (n + 1), Parts B i × Parts A (n - i) :=
    { toFun := fun p => by
        let b := p.1.parts.filter (· ∈ B)
        let a := p.1.parts.filter (· ∉ B)
        have hs : b.sum + a.sum = n := splitSum p.1
        refine ⟨⟨b.sum, by omega⟩,
          ⟨cut p.1 b (Multiset.filter_subset _ _), memB p⟩,
          ⟨⟨a, fun hi => p.1.parts_pos (Multiset.filter_subset _ _ hi), ?_⟩, memA p⟩⟩
        change a.sum = n - b.sum
        omega
      invFun := fun ⟨i, b, a⟩ =>
        ⟨⟨b.1.parts + a.1.parts, by
          intro m hm
          exact (Multiset.mem_add.mp hm).elim b.1.parts_pos a.1.parts_pos, by
          rw [Multiset.sum_add, b.1.parts_sum, a.1.parts_sum]
          omega⟩, by
          intro m hm
          exact (Multiset.mem_add.mp hm).elim (fun hb => Or.inr (b.2 m hb))
            (fun ha => Or.inl (a.2 m ha))⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Nat.Partition.ext
        exact Multiset.filter_add_not _ _
      right_inv := fun ⟨i, b, a⟩ => by
        have hB : ∀ m ∈ a.1.parts, m ∉ B :=
          fun m hm h => Set.disjoint_left.mp hAB (a.2 m hm) h
        have hb : (b.1.parts + a.1.parts).filter (· ∈ B) = b.1.parts := by
          rw [Multiset.filter_add, Multiset.filter_eq_self.mpr b.2,
            Multiset.filter_eq_nil.mpr hB, add_zero]
        have ha : (b.1.parts + a.1.parts).filter (· ∉ B) = a.1.parts := by
          rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hB,
            Multiset.filter_eq_nil.mpr (fun m hm h => h (b.2 m hm)), zero_add]
        apply Sigma.ext
        · apply Fin.ext
          change ((b.1.parts + a.1.parts).filter (· ∈ B)).sum = i.val
          rw [hb, b.1.parts_sum]
        · exact partPair_heq (A := A) (B := B) (n := n) hb ha }
  rw [coefficient_eq_card, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_prod, ← coefficient_eq_card]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => coefficient B i * coefficient A (n - i)) (n + 1)

private theorem coefficient_congr {A B : Set ℕ} {n : ℕ}
    (h : ∀ a, 0 < a → a ≤ n → (a ∈ A ↔ a ∈ B)) :
    coefficient A n = coefficient B n := by
  classical
  unfold coefficient
  congr 1
  ext p
  simp only [Nat.Partition.restricted, mem_filter, mem_univ, true_and]
  exact forall_congr' fun a => forall_congr' fun ha =>
    h a (p.parts_pos ha) (Nat.Partition.le_of_mem_parts ha)

private theorem coefficient_zero (A : Set ℕ) : coefficient A 0 = 1 := by
  classical
  rw [coefficient_eq_card]
  let : Unique (Parts A 0) :=
    { default := ⟨⟨0, by simp, by simp⟩, by simp⟩
      uniq := fun p => Subtype.ext (Nat.Partition.ext (Multiset.eq_zero_of_forall_notMem
        fun a ha => by have := p.1.parts_pos ha; have := Nat.Partition.le_of_mem_parts ha; omega)) }
  exact Fintype.card_unique

private theorem coefficient_singleton {a : ℕ} (ha : 0 < a) (n : ℕ) :
    coefficient {a} n = if a ∣ n then 1 else 0 := by
  classical
  rw [coefficient_eq_card]
  have shape (p : Parts ({a} : Set ℕ) n) :
      p.1.parts = Multiset.replicate p.1.parts.card a :=
    Multiset.eq_replicate_of_mem fun m hm => p.2 m hm
  have weight (p : Parts ({a} : Set ℕ) n) : a * p.1.parts.card = n := by
    have hs := p.1.parts_sum
    rw [shape p, Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm] at hs
    exact hs
  by_cases h : a ∣ n
  · rw [ite_eq_left h]
    obtain ⟨k, rfl⟩ := h
    let : Unique (Parts ({a} : Set ℕ) (a * k)) :=
      { default := ⟨⟨Multiset.replicate k a, by
          intro m hm
          simpa [(Multiset.mem_replicate.mp hm).2] using ha, by
          simp [Nat.mul_comm]⟩, by
          intro m hm
          exact (Multiset.mem_replicate.mp hm).2⟩
        uniq := fun p => by
          apply Subtype.ext
          apply Nat.Partition.ext
          have hc : p.1.parts.card = k := Nat.eq_of_mul_eq_mul_left ha (weight p)
          simpa only [hc] using shape p }
    exact Fintype.card_unique
  · rw [ite_eq_right h]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun p => h ⟨p.1.parts.card, (weight p).symm⟩⟩

private theorem coefficient_insert {A : Set ℕ} {a : ℕ} (ha : 0 < a) (haA : a ∉ A)
    (n M : ℕ) (hM : n < M) :
    coefficient (A ∪ {a}) n =
      ∑ k ∈ range M, if k * a ≤ n then coefficient A (n - k * a) else 0 := by
  classical
  have hdis : Disjoint A ({a} : Set ℕ) := Set.disjoint_singleton_right.mpr haA
  rw [coefficient_union A {a} hdis]
  simp_rw [coefficient_singleton ha, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun i _ => i / a) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    have hmul := Nat.div_mul_cancel hd
    have hle : i / a ≤ i := Nat.div_le_self _ _
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hi; omega), by rw [hmul]; have := mem_range.mp hi; omega⟩
  · intro i hi j hj he
    rw [← Nat.div_mul_cancel (mem_filter.mp hi).2, ← Nat.div_mul_cancel (mem_filter.mp hj).2, he]
  · intro k hk
    obtain ⟨_, hk⟩ := mem_filter.mp hk
    refine ⟨k * a, mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_left _ _⟩, ?_⟩
    exact Nat.mul_div_cancel k ha
  · intro i hi
    rw [Nat.div_mul_cancel (mem_filter.mp hi).2]

private theorem coefficient_with_one {A : Set ℕ} (h : 1 ∉ A) (n : ℕ) :
    coefficient ({1} ∪ A) n = ∑ i ∈ range (n + 1), coefficient A i := by
  rw [coefficient_union _ _ (Set.disjoint_singleton_left.mpr h)]
  simp [coefficient_singleton (by decide : 0 < (1 : ℕ))]

private theorem coefficient_pair (n : ℕ) :
    coefficient ({2, 3} : Set ℕ) n = (n / 3 + 2 - n % 2) / 2 := by
  classical
  change coefficient (({2} : Set ℕ) ∪ {3}) n = _
  rw [coefficient_insert (by decide : 0 < (3 : ℕ)) (by decide : 3 ∉ ({2} : Set ℕ))
    n (n + 1) (by omega)]
  simp_rw [coefficient_singleton (by decide : 0 < (2 : ℕ)), ← ite_and, Nat.dvd_iff_mod_eq_zero]
  rw [← card_filter]
  let m := (n / 3 + 2 - n % 2) / 2
  change _ = m

  rw [← card_range m]
  refine card_bij (fun k _ => (k - n % 2) / 2) ?_ ?_ ?_
  · intro k hk
    have h := (mem_filter.mp hk).2
    exact mem_range.mpr (by dsimp [m]; omega)
  · intro k hk l hl he
    have hk' := (mem_filter.mp hk).2
    have hl' := (mem_filter.mp hl).2
    omega
  · intro j hj
    have hj' := mem_range.mp hj
    dsimp [m] at hj'
    exact ⟨2 * j + n % 2, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩

private def core (E : Finset ℕ) : Set ℕ := {2, 3} ∪ (E : Set ℕ)

private noncomputable abbrev q (E : Finset ℕ) := coefficient (core E)

private noncomputable abbrev p (E : Finset ℕ) := coefficient ({1} ∪ core E)

private theorem one_notMem_core {E : Finset ℕ} (hE : ∀ a ∈ E, 4 ≤ a) :
    1 ∉ core E := by
  simp only [core, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe, Nat.reduceEqDiff, false_or]
  exact fun h => by have := hE 1 h; omega

private theorem core_insert (a : ℕ) (E : Finset ℕ) :
    core (insert a E) = core E ∪ {a} := by
  ext b
  simp [core, or_comm]

private theorem damped_step {f : ℕ → ℕ} {e : ℕ}
    (h0 : f 0 = 1)
    (h : ∀ n, f (n+1) ≤ f n + (n+2)^e ∧ f n ≤ f (n+1) + (n+2)^e)
    (n v : ℕ) :
    let a := if v ≤ n then f (n-v) else 0
    let b := if v ≤ n+1 then f (n+1-v) else 0
    b ≤ a + (n+2)^e ∧ a ≤ b + (n+2)^e := by
  dsimp
  by_cases hv : v ≤ n
  · have hv' : v ≤ n + 1 := by omega
    rw [ite_eq_left hv, ite_eq_left hv', show n+1-v = n-v+1 by omega]
    have hb := pow_le_pow_left' (show n-v+2 ≤ n+2 by omega) e
    have := h (n-v)
    omega
  · rw [ite_eq_right hv]
    by_cases hv' : v ≤ n+1
    · rw [ite_eq_left hv', show n+1-v = 0 by omega, h0]
      have hb : 1 ≤ (n+2)^e := Nat.succ_le_of_lt (by positivity)
      omega
    · simp [hv']

private theorem core_bounds (E : Finset ℕ) (hE : ∀ a ∈ E, 4 ≤ a) :
    (∀ n, q E n ≤ (n+1)^(E.card+1)) ∧
    (∀ n, q E (n+1) ≤ q E n + (n+2)^E.card ∧
      q E n ≤ q E (n+1) + (n+2)^E.card) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ t n, C*t ≤ n → t^(E.card+1) ≤ q E n) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    simp only [card_empty, zero_add, pow_one, pow_zero]
    have hq (n : ℕ) : q ∅ n = (n / 3 + 2 - n % 2) / 2 := by
      simpa [q, core] using coefficient_pair n
    simp only [hq]
    exact ⟨fun n => by omega, fun n => by omega, 6, by decide, fun t n h => by omega⟩
  | @insert a E haE ih =>
    have ha : 4 ≤ a := hE _ (mem_insert_self a E)
    have hE' : ∀ b ∈ E, 4 ≤ b := fun b hb => hE b (mem_insert_of_mem hb)
    obtain ⟨hup, hdiff, C, hC, hlo⟩ := ih hE'
    have haCore : a ∉ core E := by
      simp only [core, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
      exact fun h => h.elim (fun h => h.elim (fun h => by omega) (fun h => by omega)) haE
    have recurrence (n M : ℕ) (hM : n < M) :
        q (insert a E) n = ∑ k ∈ range M, if k*a ≤ n then q E (n-k*a) else 0 := by
      unfold q
      rw [core_insert, coefficient_insert (by omega : 0 < a) haCore n M hM]
    simp only [card_insert_of_notMem haE]
    refine ⟨?_, ?_, C+a, by omega, ?_⟩
    · intro n
      rw [recurrence n (n+1) (by omega), pow_succ]
      calc
        _ ≤ ∑ _k ∈ range (n+1), (n+1)^(E.card+1) := by
          apply sum_le_sum
          intro k _
          split
          · exact (hup _).trans (pow_le_pow_left' (by omega) _)
          · exact Nat.zero_le _
        _ = _ := by simp [Nat.mul_comm]
    · intro n
      rw [recurrence n (n+2) (by omega), recurrence (n+1) (n+2) (by omega), pow_succ]
      have step (k : ℕ) := damped_step (coefficient_zero (core E)) hdiff n (k*a)
      constructor
      · calc
          _ ≤ ∑ k ∈ range (n+2),
              ((if k*a ≤ n then q E (n-k*a) else 0) + (n+2)^E.card) :=
            sum_le_sum fun k _ => (step k).1
          _ = _ := by rw [sum_add_distrib]; simp [Nat.mul_comm]
      · calc
          _ ≤ ∑ k ∈ range (n+2),
              ((if k*a ≤ n+1 then q E (n+1-k*a) else 0) + (n+2)^E.card) :=
            sum_le_sum fun k _ => (step k).2
          _ = _ := by rw [sum_add_distrib]; simp [Nat.mul_comm]
    · intro t n hn
      rw [recurrence n (n+1) (by omega), pow_succ]
      have ht : t ≤ n := by
        have := Nat.le_mul_of_pos_left t (show 0 < C+a by omega)
        omega
      calc
        _ = ∑ _k ∈ range t, t^(E.card+1) := by simp [Nat.mul_comm]
        _ ≤ ∑ k ∈ range t, if k*a ≤ n then q E (n-k*a) else 0 := by
          apply sum_le_sum
          intro k hk
          have hk' : k*a ≤ t*a := Nat.mul_le_mul_right a (by have := mem_range.mp hk; omega)
          have hkt : C*t + k*a ≤ n := by
            rw [Nat.add_mul, Nat.mul_comm a t] at hn
            omega
          rw [ite_eq_left (show k*a ≤ n by omega)]
          exact hlo t _ (by omega)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by omega)

private theorem prefix_sum {E : Finset ℕ} (hE : ∀ a ∈ E, 4 ≤ a) (n : ℕ) :
    p E n = ∑ i ∈ range (n+1), q E i :=
  coefficient_with_one (one_notMem_core hE) n

private theorem prefix_step {E : Finset ℕ} (hE : ∀ a ∈ E, 4 ≤ a) (n : ℕ) :
    p E (n+1) = p E n + q E (n+1) := by
  rw [prefix_sum hE, prefix_sum hE, sum_range_succ]

private theorem prefix_upper {E : Finset ℕ} {n : ℕ}
    (hE : ∀ a ∈ E, 4 ≤ a) (hup : ∀ n, q E n ≤ (n+1)^(E.card+1)) :
    p E n ≤ (n+1)^(E.card+2) := by
  rw [prefix_sum hE, pow_succ]
  calc
    _ ≤ ∑ _i ∈ range (n+1), (n+1)^(E.card+1) :=
      sum_le_sum fun i hi => (hup i).trans (pow_le_pow_left' (by have := mem_range.mp hi; omega) _)
    _ = _ := by simp [Nat.mul_comm]

private theorem prefix_lower {E : Finset ℕ} {C t n : ℕ}
    (hE : ∀ a ∈ E, 4 ≤ a) (hlo : ∀ t n, C*t ≤ n → t^(E.card+1) ≤ q E n)
    (hn : (C+1)*t ≤ n) : t^(E.card+2) ≤ p E n := by
  rw [prefix_sum hE, pow_succ]
  have hsub : Ico (C*t) (C*t+t) ⊆ range (n+1) := by
    intro i hi
    have := (mem_Ico.mp hi).2
    rw [add_mul, one_mul] at hn
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ _i ∈ Ico (C*t) (C*t+t), t^(E.card+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ Ico (C*t) (C*t+t), q E i := sum_le_sum fun i hi => hlo t i (mem_Ico.mp hi).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (by omega)

open scoped Classical in
private theorem coefficient_small {B : Set ℕ} {L m : ℕ}
    (hB : ∀ a ∈ B, L ≤ a) (hm : 0 < m) (hmL : m < 2*L) :
    coefficient B m = if m ∈ B then 1 else 0 := by
  classical
  have shape (p : Parts B m) : p.1.parts = {m} := by
    have hn : p.1.parts ≠ 0 := by
      intro h
      have hs := p.1.parts_sum
      rw [h, Multiset.sum_zero] at hs
      omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hn
    have hsum : a + (p.1.parts.erase a).sum = m := by
      simpa using congrArg Multiset.sum (Multiset.cons_erase ha) |>.trans p.1.parts_sum
    have hL := hB a (p.2 a ha)
    have hz : p.1.parts.erase a = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro b hb
      have hbL := hB b (p.2 b (Multiset.erase_subset _ _ hb))
      have hbs := Multiset.le_sum_of_mem hb
      omega
    rw [hz, Multiset.sum_zero, add_zero] at hsum
    have he := (Multiset.cons_erase ha).symm
    rw [hz, hsum] at he
    exact he
  have mem_of_part (p : Parts B m) : m ∈ B :=
    p.2 m (by rw [shape]; simp)
  rw [coefficient_eq_card]
  by_cases h : m ∈ B
  · rw [ite_eq_left h]
    let : Unique (Parts B m) :=
      { default := ⟨⟨{m}, by simpa using hm, by simp⟩, by simpa using h⟩
        uniq := fun p => Subtype.ext (Nat.Partition.ext (shape p)) }
    exact Fintype.card_unique
  · rw [ite_eq_right h]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun p => h (mem_of_part p)⟩

private theorem coefficient_block {A : Set ℕ} {L H n : ℕ}
    (h : Disjoint A (Set.Icc L H)) (hL : 0 < L) (hLn : L ≤ n)
    (hnH : n ≤ H) (h2L : n < 2*L) :
    coefficient (A ∪ Set.Icc L H) n =
      coefficient A n + ∑ i ∈ range (n-L+1), coefficient A i := by
  classical
  rw [coefficient_union _ _ h]
  have term (i : ℕ) (hi : i < n+1) :
      coefficient (Set.Icc L H) i * coefficient A (n-i) =
        if i = 0 ∨ L ≤ i then coefficient A (n-i) else 0 := by
    by_cases hi0 : i = 0
    · simp [hi0, coefficient_zero]
    · rw [coefficient_small (fun a ha => ha.1) (by omega) (by omega)]
      by_cases hLi : L ≤ i
      · simp [Set.mem_Icc, hLi, show i ≤ H by omega]
      · simp [Set.mem_Icc, hLi, hi0]
  calc
    _ = ∑ i ∈ range (n+1), if i = 0 ∨ L ≤ i then coefficient A (n-i) else 0 :=
      sum_congr rfl fun i hi => term i (mem_range.mp hi)
    _ = _ := by
      rw [show n+1 = L + (n-L+1) by omega, sum_range_add]
      congr 1
      · trans ∑ i ∈ range L, if i = 0 then coefficient A n else 0
        · apply sum_congr rfl
          intro i hi
          by_cases hi0 : i = 0
          · simp [hi0]
          · simp [hi0, show ¬ L ≤ i by have := mem_range.mp hi; omega]
        · rw [sum_ite_eq']
          simp [hL]
      · rw [← sum_range_reflect (coefficient A) (n-L+1)]
        apply sum_congr rfl
        intro i hi
        rw [ite_eq_left (Or.inr (by omega))]
        congr 1
        omega

set_option maxHeartbeats 650000 in
private theorem scales (e C N : ℕ) (hC : 0 < C) :
    ∃ L x T V F : ℕ, N < L ∧ 0 < x ∧ x+2 < L ∧
    (∃ t, C*t ≤ x+1 ∧ T = t^(e+1)) ∧
    (∃ t, (C+1)*t ≤ L+x+1 ∧ V = t^(e+2)) ∧
    (L+x+3)^(e+1) + (x+3)^(e+2) ≤ F ∧
    2*(L+x+3)^e ≤ T ∧ 2*F*F < V*T := by
  let d := e+2
  let B := 1+(C+3)^d
  let K := 2*B*B+1
  let D := (C+1)*K
  let M := D+C+3
  let t := N + M^(e+1) + 2
  let L := D*t^(e+3)
  let x := C*t^d
  let F := B*t^(d*d)
  have ht : 2 ≤ t := by dsimp [t]; omega
  have htp (i : ℕ) : 0 < t^i := pow_pos (by omega) _
  have hpow : t ≤ t^(e+3) := by
    calc
      t = t^1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hKD : 1 ≤ D := Nat.succ_le_of_lt (by dsimp [D, K]; positivity)
  have hL : N < L := by
    have hN : N < t := by dsimp [t]; omega
    exact hN.trans_le (hpow.trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hx : 0 < x := Nat.mul_pos hC (htp _)
  have htd : t^d ≤ t^(e+3) := Nat.pow_le_pow_right (by omega) (by dsimp [d]; omega)
  have hLx : x+2 < L := by
    have hK : 2 ≤ K := by
      have hB : 0 < B := by dsimp [B]; omega
      dsimp [K]
      nlinarith
    have hD : C+3 ≤ D := by
      dsimp [D]
      nlinarith
    have := Nat.mul_le_mul_right (t^(e+3)) hD
    have := Nat.mul_le_mul_left C htd
    dsimp [x, L]
    nlinarith only [‹(C+3)*t^(e+3) ≤ D*t^(e+3)›,
      ‹C*t^d ≤ C*t^(e+3)›, hpow, ht]
  have hM : L+x+3 ≤ M*t^(e+3) := by
    have := Nat.mul_le_mul_left C htd
    have := Nat.mul_le_mul_left 3 (show 1 ≤ t^(e+3) by omega)
    dsimp only [L, x, M]
    rw [add_mul, add_mul]
    omega
  have hCe : M^(e+1) ≤ t := by dsimp [t]; omega
  have hMe : M^e ≤ t :=
    (Nat.pow_le_pow_right (by dsimp [M]; omega) (by omega)).trans hCe
  have hOldFirst : (L+x+3)^(e+1) ≤ t^(d*d) := by
    calc
      _ ≤ (M*t^(e+3))^(e+1) := pow_le_pow_left' hM _
      _ = M^(e+1)*t^((e+3)*(e+1)) := by rw [mul_pow, pow_mul]
      _ ≤ t*t^((e+3)*(e+1)) := Nat.mul_le_mul_right _ hCe
      _ = _ := by rw [← pow_succ', show (e+3)*(e+1)+1 = d*d by dsimp [d]; ring]
  have hOldSecond : 2*(L+x+3)^e ≤ (t^d)^(e+1) := by
    calc
      _ ≤ 2*(M*t^(e+3))^e := Nat.mul_le_mul_left _ (pow_le_pow_left' hM _)
      _ = (2*M^e)*t^((e+3)*e) := by rw [mul_pow, pow_mul, Nat.mul_assoc]
      _ ≤ t^2*t^((e+3)*e) := by
        apply Nat.mul_le_mul_right
        have := Nat.mul_le_mul_right t ht
        rw [pow_two]
        exact (Nat.mul_le_mul_left 2 hMe).trans this
      _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; dsimp [d]; ring
  have hNewFirst : (x+3)^d ≤ (C+3)^d*t^(d*d) := by
    have hb : x+3 ≤ (C+3)*t^d := by
      have := Nat.mul_le_mul_left 3 (show 1 ≤ t^d from htp _)
      dsimp only [x]
      rw [add_mul]
      omega
    exact (pow_le_pow_left' hb d).trans_eq (by rw [mul_pow, pow_mul])
  have hFirst : (L+x+3)^(e+1) + (x+3)^d ≤ F := by
    dsimp only [F, B]
    rw [add_mul, one_mul]
    exact Nat.add_le_add hOldFirst hNewFirst
  have hStrict : 2*F*F < (K*t^(e+3))^d*(t^d)^(e+1) := by
    have hK : 2*B*B < K := by dsimp [K]; omega
    have hKd : K ≤ K^d := by
      calc
        K = K^1 := by simp
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by dsimp [d]; omega)
    calc
      _ = (2*B*B)*t^(d*d+d*d) := by
        dsimp only [F]
        rw [pow_add]
        ac_rfl
      _ < K^d*t^(d*d+d*d) := Nat.mul_lt_mul_of_pos_right (hK.trans_le hKd) (htp _)
      _ = _ := by
        have hExp : d*d+d*d = (e+3)*d + d*(e+1) := by dsimp [d]; ring
        rw [hExp, pow_add t, pow_mul t (e+3), pow_mul t d, mul_pow, Nat.mul_assoc]
  exact ⟨L, x, (t^d)^(e+1), (K*t^(e+3))^d, F, hL, hx, hLx,
    ⟨t^d, by dsimp [x]; omega, rfl⟩,
    ⟨K*t^(e+3), by dsimp [L, D]; rw [Nat.mul_assoc]; omega, rfl⟩,
    hFirst, hOldSecond, hStrict⟩

private theorem logConvex_of_differences {u v w a b T V F : ℕ}
    (hv : v = u+a) (hw : w = v+b) (ha : a ≤ F) (hb : b ≤ F)
    (hV : V ≤ v) (hT : 2*a+T ≤ 2*b) (hstrict : 2*F*F < V*T) :
    v*v < u*w := by
  have hprod : 2*a*b ≤ 2*F*F :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hb
  have hVT : V*T ≤ v*T := Nat.mul_le_mul_right T hV
  have hbd := Nat.mul_le_mul_left v hT
  have h₁ := congrArg (fun m => m * b) hv
  have h₂ := congrArg (fun m => u * m) hw
  have h₃ := congrArg (fun m => m * v) hv
  nlinarith only [hprod, hVT, hbd, hstrict, h₁, h₂, h₃]

private theorem core_block (E : Finset ℕ) (L H : ℕ) :
    ({1} ∪ core (E ∪ Icc L H) : Set ℕ) =
      ({1} ∪ core E) ∪ Set.Icc L H := by
  ext a
  simp only [core, coe_union, coe_Icc, Set.mem_union]
  tauto

private theorem extend_prefix (E : Finset ℕ) (hE : ∀ a ∈ E, 4 ≤ a)
    (N : ℕ) (hN : 3 ≤ N) (hBound : ∀ a ∈ E, a ≤ N) :
    ∃ L n : ℕ, N < L ∧ L+1 ≤ n ∧
      let E' := E ∪ Icc L (n+1)
      p E' n * p E' n < p E' (n-1) * p E' (n+1) := by
  classical
  obtain ⟨hup, hdiff, C, hC, hlo⟩ := core_bounds E hE
  obtain ⟨L, x, T, V, F, hL, hx, hLx, ⟨t₀, ht₀, rfl⟩, ⟨t₁, ht₁, rfl⟩,
    hFirst, hOld, hStrict⟩ := scales E.card C N hC
  let n := L+x+1
  let E' := E ∪ Icc L (n+1)
  have hdis : Disjoint ({1} ∪ core E : Set ℕ) (Set.Icc L (n+1)) := by
    apply Set.disjoint_left.mpr
    intro a ha hb
    have hb' := hb.1
    simp only [core, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at ha
    rcases ha with h | (h | h) | h
    · omega
    · omega
    · omega
    · have := hBound a h
      omega
  have block (m : ℕ) (hm : L ≤ m) (hm' : m ≤ n+1) :
      p E' m = p E m + ∑ i ∈ range (m-L+1), p E i := by
    unfold p
    rw [show E' = E ∪ Icc L (n+1) from rfl, core_block]
    exact coefficient_block hdis (by omega) hm hm' (by dsimp [n] at hm'; omega)
  have leftEq : p E' (n-1) = p E (n-1) + ∑ i ∈ range (x+1), p E i := by
    rw [block _ (by dsimp [n]; omega) (by omega), show n-1-L+1 = x+1 by dsimp [n]; omega]
  have middleEq : p E' n = p E n + ∑ i ∈ range (x+2), p E i := by
    rw [block _ (by dsimp [n]; omega) (by omega), show n-L+1 = x+2 by dsimp [n]; omega]
  have rightEq : p E' (n+1) = p E (n+1) + ∑ i ∈ range (x+3), p E i := by
    rw [block _ (by dsimp [n]; omega) (by omega), show n+1-L+1 = x+3 by dsimp [n]; omega]
  let a := q E n + p E (x+1)
  let b := q E (n+1) + p E (x+2)
  have hv : p E' n = p E' (n-1) + a := by
    have h := prefix_step hE (n-1)
    rw [show n-1+1 = n by dsimp [n]] at h
    rw [middleEq, leftEq, sum_range_succ]
    dsimp only [a]
    omega
  have hw : p E' (n+1) = p E' n + b := by
    rw [rightEq, middleEq, sum_range_succ, prefix_step hE n]
    dsimp only [b]
    omega
  have hb : b ≤ F := (Nat.add_le_add (hup (n+1)) (prefix_upper hE hup)).trans hFirst
  have hT : 2*a+t₀^(E.card+1) ≤ 2*b := by
    have hn := (hdiff n).2
    have hq := hlo t₀ (x+2) (by omega)
    have hp : p E (x+2) = p E (x+1) + q E (x+2) := prefix_step hE (x+1)
    dsimp only [a, b]
    change 2*(n+2)^E.card ≤ t₀^(E.card+1) at hOld
    omega
  have ha : a ≤ F := (show a ≤ b by omega).trans hb
  have hV : t₁^(E.card+2) ≤ p E' n := by
    have hp : t₁^(E.card+2) ≤ p E n := prefix_lower hE hlo ht₁
    rw [middleEq]
    omega
  exact ⟨L, n, hL, by dsimp [n]; omega,
    logConvex_of_differences hv hw ha hb hV hT hStrict⟩

private structure Prefix where
  extra : Finset ℕ
  high : ℕ
  high_ge : 3 ≤ high
  extra_ge : ∀ a ∈ extra, 4 ≤ a
  extra_le : ∀ a ∈ extra, a ≤ high

private def Prefix.parts (s : Prefix) : Set ℕ := {1} ∪ core s.extra

private structure Extension (s : Prefix) where
  low : ℕ
  center : ℕ
  above : s.high < low
  pair : low+1 ≤ center
  convex :
    let E := s.extra ∪ Icc low (center+1)
    p E center * p E center < p E (center-1) * p E (center+1)

private noncomputable def Prefix.extension (s : Prefix) : Extension s := by
  apply Classical.choice
  obtain ⟨L, n, hL, hn, hconv⟩ := extend_prefix s.extra s.extra_ge s.high s.high_ge s.extra_le
  exact ⟨⟨L, n, hL, hn, hconv⟩⟩

private noncomputable def Prefix.next (s : Prefix) : Prefix where
  extra := s.extra ∪ Icc s.extension.low (s.extension.center+1)
  high := s.extension.center+1
  high_ge := by have := s.high_ge; have := s.extension.above; have := s.extension.pair; omega
  extra_ge := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact s.extra_ge a ha
    · have := (mem_Icc.mp ha).1
      have := s.high_ge
      have := s.extension.above
      omega
  extra_le := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · have := s.extra_le a ha
      have := s.extension.above
      have := s.extension.pair
      omega
    · exact (mem_Icc.mp ha).2

private theorem Prefix.next_parts (s : Prefix) :
    s.next.parts = s.parts ∪ Set.Icc s.extension.low (s.extension.center+1) :=
  core_block _ _ _

private noncomputable def stage : ℕ → Prefix
  | 0 => ⟨∅, 3, by decide, by simp, by simp⟩
  | k+1 => (stage k).next

private theorem high_ge_index (k : ℕ) : k ≤ (stage k).high := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hl := (stage k).extension.above
    have hn := (stage k).extension.pair
    change k+1 ≤ (stage k).extension.center+1
    omega

private theorem stage_mono : Monotone (fun k => (stage k).parts) := by
  apply monotone_nat_of_le_succ
  intro k
  change (stage k).parts ⊆ (stage k).next.parts
  rw [Prefix.next_parts]
  exact Set.subset_union_left

private def witness : Set ℕ := ⋃ k, (stage k).parts

private theorem stable {k l a : ℕ} (hkl : k ≤ l) (ha : a ≤ (stage k).high) :
    a ∈ (stage l).parts ↔ a ∈ (stage k).parts := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hkl ih =>
    change a ∈ (stage l).next.parts ↔ _
    rw [Prefix.next_parts, Set.mem_union, ih]
    have hhigh : (stage k).high ≤ (stage l).high := by
      apply monotone_nat_of_le_succ (f := fun i => (stage i).high) _ hkl
      intro i
      change (stage i).high ≤ (stage i).extension.center+1
      have := (stage i).extension.above
      have := (stage i).extension.pair
      omega
    have hlow := (stage l).extension.above
    have hnot : a ∉ Set.Icc (stage l).extension.low ((stage l).extension.center+1) :=
      fun h => by have := h.1; omega
    simp [hnot]

private theorem witness_at {k a : ℕ} (ha : a ≤ (stage k).high) :
    a ∈ witness ↔ a ∈ (stage k).parts := by
  simp only [witness, Set.mem_iUnion]
  refine ⟨?_, fun h => ⟨k, h⟩⟩
  rintro ⟨l, hl⟩
  rcases le_total l k with h | h
  · exact stage_mono h hl
  · exact (stable h ha).mp hl

private theorem late_convexity (N : ℕ) :
    ∃ n, N ≤ n ∧ 0 < n ∧
      coefficient witness n * coefficient witness n <
        coefficient witness (n-1) * coefficient witness (n+1) := by
  let e := (stage N).extension
  have hk := high_ge_index N
  have hl := e.above
  have hn := e.pair
  have hc (i : ℕ) (hi : i ≤ e.center+1) :
      coefficient witness i = p (stage (N+1)).extra i :=
    coefficient_congr fun a _ ha => witness_at (ha.trans hi)
  refine ⟨e.center, by omega, by omega, ?_⟩
  rw [hc _ (by omega), hc _ (by omega), hc _ (by omega)]
  exact e.convex

private theorem late_pair (N : ℕ) :
    ∃ a, N < a ∧ a ∈ witness ∧ a+1 ∈ witness := by
  let e := (stage N).extension
  have hk := high_ge_index N
  have hl := e.above
  have hn := e.pair
  have hmem (a : ℕ) (ha : a ∈ Set.Icc e.low (e.center+1)) : a ∈ witness :=
    Set.mem_iUnion.mpr ⟨N+1, by
      change a ∈ (stage N).next.parts
      rw [Prefix.next_parts]
      exact Or.inr ha⟩
  exact ⟨e.low, by omega, hmem _ ⟨le_rfl, by omega⟩, hmem _ ⟨by omega, by omega⟩⟩

private theorem witness_positive_part {a : ℕ} (ha : a ∈ witness) : 0 < a := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
  simp only [Prefix.parts, core, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe] at hk
  rcases hk with h | (h | h) | h
  · omega
  · omega
  · omega
  · have := (stage k).extra_ge a h
    omega

private theorem coefficient_positive {A : Set ℕ} (h : 1 ∈ A) (n : ℕ) :
    0 < coefficient A n := by
  rw [coefficient_eq_card]
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨⟨Multiset.replicate n 1, fun h => by
    rw [(Multiset.mem_replicate.mp h).2]
    decide, by simp⟩, by
    intro a ha
    rwa [(Multiset.mem_replicate.mp ha).2]⟩⟩

/-- The paper's ratio at k = 0, using the zero coefficient at degree −1. -/
noncomputable def ratio (A : Set ℕ) (n : ℕ) : ℚ :=
  ((coefficient A n : ℚ) - (if n = 0 then 0 else coefficient A (n-1) : ℚ)) /
    (coefficient A n : ℚ)

/-- The k = 0 case of Castaño-Bernard and Luca's Conjecture 1. -/
def claim : Prop :=
  ∀ (A : Set ℕ), (∀ a ∈ A, 0 < a) →
    (∀ j : ℕ, 0 < j → (j : ℕ∞) < A.encard ∧
      ∀ S : Finset ℕ, S.card = j → (S : Set ℕ) ⊆ A →
        ∀ d : ℕ, (∀ a ∈ A \ (S : Set ℕ), d ∣ a) → d = 1) →
    ∃ N : ℕ, ∀ n ≥ N, 0 < n → 0 < coefficient A n → 0 < coefficient A (n+1) →
      ratio A (n+1) < ratio A n

private theorem ratio_increase {u v w : ℚ} (hv : 0 < v) (hw : 0 < w)
    (h : v*v < u*w) : (v-u)/v < (w-v)/w := by
  apply (div_lt_div_iff₀ hv hw).2
  rw [sub_mul, sub_mul, mul_comm w v]
  exact sub_lt_sub_left h _

/-- An infinite allowed set satisfying every required deletion condition gives
strict increases of the paper's ratio at arbitrarily large indices. -/
theorem result : ¬ claim := by
  intro h
  have hinf : witness.Infinite := Set.infinite_of_forall_exists_gt fun N => by
    obtain ⟨a, ha, hw, _⟩ := late_pair N
    exact ⟨a, hw, ha⟩
  have h1 : 1 ∈ witness := Set.mem_iUnion.mpr ⟨0, Or.inl rfl⟩
  have hP (j : ℕ) (_ : 0 < j) :
      (j : ℕ∞) < witness.encard ∧
      ∀ S : Finset ℕ, S.card = j → (S : Set ℕ) ⊆ witness →
        ∀ d : ℕ, (∀ a ∈ witness \ (S : Set ℕ), d ∣ a) → d = 1 := by
    refine ⟨by simp [hinf.encard_eq], ?_⟩
    intro S _ _ d hd
    obtain ⟨a, ha, haA, haA'⟩ := late_pair (S.sup id)
    have outside (b : ℕ) (hb : S.sup id < b) : b ∉ S := fun hS => by
      have hle : b ≤ S.sup id := le_sup (f := id) hS
      omega
    have hda := hd a ⟨haA, outside a ha⟩
    have hda' := hd (a+1) ⟨haA', outside _ (by omega)⟩
    have hdiv : d ∣ 1 := (Nat.dvd_add_iff_right hda).mpr hda'
    exact Nat.dvd_one.mp hdiv
  obtain ⟨N, hN⟩ := h witness (fun _ => witness_positive_part) hP
  obtain ⟨n, hnN, hn, hc⟩ := late_convexity N
  have hpos := coefficient_positive h1 n
  have hpos' := coefficient_positive h1 (n+1)
  have hbad := hN n hnN hn hpos hpos'
  have hinc : ratio witness n < ratio witness (n+1) := by
    unfold ratio
    rw [ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n+1 ≠ 0),
      Nat.add_sub_cancel]
    have hcross : (coefficient witness n : ℚ) * coefficient witness n <
        (coefficient witness (n-1) : ℚ) * coefficient witness (n+1) := by exact_mod_cast hc
    exact ratio_increase (by exact_mod_cast hpos) (by exact_mod_cast hpos') hcross
  exact (not_lt_of_gt hinc) hbad

end D5.S3.Combinatorics.Partitions.CastanoBernardLucaPartitionRatioRefutation
