/- GID: D5/S0/Computability/GuardedRules/ScheduleCharacterisation
   generality: G
   mirror-B: D5/B/S0/Computability/GuardedRules/ScheduleCharacterisation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For reduced rules the closed final state is always right only if the rules commute. -/

import D5.S0.Computability.GuardedRules.ReducedSchedules
import Mathlib.Data.List.TFAE
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.TFAE

/-!
# When the formula for the final state is correct

A family of commuting reduced rules halts from every state `s` in
`F(s) = s + ∑ k_j(s) (a_j - d_j)`, where `k_j(s)` is the number of times rule `j` could fire from
`s` on its own. The converse holds: if the formula predicts a halting state from every start, then
the rules commute. The proof takes two rules whose guards meet and whose guards have the smallest
possible union, and evaluates the formula at states built from the rules guarded inside that union.

The statement about letter counts needs no assumption on the rules: if from every state the maximal
firing sequences are the words in which each rule `j` occurs `k_j(s)` times, then the rules are
reduced as well (`letter_counts_iff`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.GuardedRules.ScheduleCharacterisation

open D5.S0.Computability.GuardedRules.Commutation
open D5.S0.Computability.GuardedRules.Commutation.Rule
open D5.S0.Computability.GuardedRules.FiringSequences
open D5.S0.Computability.GuardedRules.ReducedSchedules

variable {I J : Type*} {r : J → Rule I}

private theorem exists_d_ne {r : Rule I} (hd : r.d ≠ 0) : ∃ i, r.d i ≠ 0 := by
  by_contra h
  push Not at h
  exact hd (Finsupp.ext h)

private theorem firingCount_mul_le {r : Rule I} (hd : r.d ≠ 0) (s : I →₀ ℕ) (i : I) :
    firingCount r s * r.d i ≤ s i := (le_firingCount hd).1 le_rfl i

private theorem firingCount_ne_zero {r : Rule I} (hd : r.d ≠ 0) {s : I →₀ ℕ} :
    firingCount r s ≠ 0 ↔ r.d ≤ s := by
  rw [← Nat.one_le_iff_ne_zero, le_firingCount hd]
  exact forall_congr' fun i => by rw [one_mul]

private theorem exists_bound (f : I →₀ ℕ) : ∃ M, 1 ≤ M ∧ ∀ l, f l ≤ M := by
  refine ⟨f.support.sup f + 1, by omega, fun l => ?_⟩
  by_cases hl : f l = 0
  · omega
  · have := Finset.le_sup (f := f) (Finsupp.mem_support_iff.2 hl)
    omega

/-- Condition (e): the predicted state is always a halting state. -/
private def Predicts (r : J → Rule I) : Prop :=
  ∀ s : I →₀ ℕ, {j | firingCount (r j) s ≠ 0}.Finite ∧ (∀ i, 0 ≤ finalState r s i) ∧
    ∀ j, ¬ ∀ i, ((r j).d i : ℤ) ≤ finalState r s i

/-- Split off a finite set of rules on which `k` is constant. -/
private theorem finalState_split {s : I →₀ ℕ} (hfin : {j | firingCount (r j) s ≠ 0}.Finite)
    {PF : Finset J} {M : ℕ} (hM : ∀ p ∈ PF, firingCount (r p) s = M) :
    ∃ E : Finset J, (∀ q ∈ E, q ∉ PF) ∧ (∀ q, q ∉ PF → firingCount (r q) s ≠ 0 → q ∈ E) ∧
      ∀ l, finalState r s l = s l +
        (M : ℤ) * ((∑ p ∈ PF, (r p).a l : ℕ) - (∑ p ∈ PF, (r p).d l : ℕ)) +
        ∑ q ∈ E, (firingCount (r q) s : ℤ) * (r q).disp l := by
  classical
  refine ⟨hfin.toFinset \ PF, fun q hq => (Finset.mem_sdiff.1 hq).2,
    fun q hq hq' => Finset.mem_sdiff.2 ⟨by simpa using hq', hq⟩, fun l => ?_⟩
  have h1 : ∀ j, firingCount (r j) s ≠ 0 → j ∈ hfin.toFinset ∪ PF := fun j hj =>
    Finset.mem_union_left _ (by simpa using hj)
  have h0 : finalState r s l =
      s l + ∑ j ∈ hfin.toFinset ∪ PF, (firingCount (r j) s : ℤ) * (r j).disp l := by
    rw [finalState, finsum_eq_sum_of_support_subset]
    exact fun j hj => h1 j fun h => hj (by simp [h])
  rw [h0, ← Finset.sdiff_union_self_eq_union,
    Finset.sum_union Finset.sdiff_disjoint]
  have h2 : ∑ p ∈ PF, (firingCount (r p) s : ℤ) * (r p).disp l =
      (M : ℤ) * ((∑ p ∈ PF, (r p).a l : ℕ) - (∑ p ∈ PF, (r p).d l : ℕ)) := by
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by rw [hM p hp, disp]
  rw [h2]
  ring

/-- The minimal counterexample step: two different rules whose guards meet at `i`, such that all
pairs with a smaller union of guards are disjoint. -/
private theorem no_minimal_pair (hred : ∀ j, (r j).Reduced) (hd : ∀ j, (r j).d ≠ 0)
    (he : Predicts r) [DecidableEq I] {j t : J} (hjt : j ≠ t) {i : I} (hij : (r j).d i ≠ 0)
    (hit : (r t).d i ≠ 0)
    (IH : ∀ p p', p ≠ p' → ((r p).d.support ∪ (r p').d.support).card <
      ((r j).d.support ∪ (r t).d.support).card →
        Disjoint (r p).d.support (r p').d.support) : False := by
  classical
  set U := (r j).d.support ∪ (r t).d.support with hU
  have hiU : i ∈ U := Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hij)
  have hjU : ∀ l, (r j).d l ≠ 0 → l ∈ U := fun l hl =>
    Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hl)
  have htU : ∀ l, (r t).d l ≠ 0 → l ∈ U := fun l hl =>
    Finset.mem_union_right _ (Finsupp.mem_support_iff.2 hl)
  -- the rules with guard inside `U` minus `i`
  have hPdisj : ∀ p p', p ≠ p' → (r p).d.support ⊆ U.erase i → (r p').d.support ⊆ U.erase i →
      ∀ l, (r p).d l = 0 ∨ (r p').d l = 0 := by
    intro p p' hpp hp hp' l
    have h1 := IH p p' hpp (lt_of_le_of_lt (Finset.card_le_card (Finset.union_subset hp hp'))
      (Finset.card_erase_lt_of_mem hiU))
    by_contra h
    push Not at h
    exact Finset.disjoint_left.1 h1 (Finsupp.mem_support_iff.2 h.1) (Finsupp.mem_support_iff.2 h.2)
  have hPfin : {p | (r p).d.support ⊆ U.erase i}.Finite := by
    choose f hf using fun j => exists_d_ne (hd j)
    refine Set.Finite.of_injOn (f := f) (t := ↑(U.erase i)) ?_ ?_ (Finset.finite_toSet _)
    · intro p hp
      exact hp (Finsupp.mem_support_iff.2 (hf p))
    · intro p hp p' hp' hpp
      by_contra hne
      rcases hPdisj p p' hne hp hp' (f p) with h | h
      · exact hf p h
      · exact hf p' (hpp ▸ h)
  obtain ⟨PF, hPF⟩ : ∃ PF : Finset J, ∀ p, p ∈ PF ↔ (r p).d.support ⊆ U.erase i :=
    ⟨hPfin.toFinset, fun p => by simp⟩
  have hPmem : ∀ p ∈ PF, ∀ l, (r p).d l ≠ 0 → l ∈ U ∧ l ≠ i := fun p hp l hl => by
    have := (hPF p).1 hp (Finsupp.mem_support_iff.2 hl)
    exact ⟨Finset.mem_of_mem_erase this, Finset.ne_of_mem_erase this⟩
  have hPout : ∀ q, q ∉ PF → ∃ l, (r q).d l ≠ 0 ∧ (l = i ∨ l ∉ U) := fun q hq => by
    obtain ⟨l, hl, hl'⟩ := Finset.not_subset.1 (mt (hPF q).2 hq)
    refine ⟨l, Finsupp.mem_support_iff.1 hl, ?_⟩
    by_contra h
    push Not at h
    exact hl' (Finset.mem_erase.2 h)
  let A : I → ℕ := fun l => ∑ p ∈ PF, (r p).a l
  let B : I → ℕ := fun l => ∑ p ∈ PF, (r p).d l
  let D : I → ℕ := fun l => max 1 (B l)
  have hB : ∀ p ∈ PF, ∀ l, (r p).d l ≠ 0 → B l = (r p).d l := fun p hp l hl =>
    Finset.sum_eq_single_of_mem p hp fun p' hp' hpp =>
      (hPdisj p' p hpp ((hPF p').1 hp') ((hPF p).1 hp) l).resolve_right hl
  have hBi : B i = 0 := Finset.sum_eq_zero fun p hp => by
    by_contra h
    exact (hPmem p hp i h).2 rfl
  have hD1 : ∀ l, 1 ≤ D l := fun l => le_max_left _ _
  have hDB : ∀ l, B l ≤ D l := fun l => le_max_right _ _
  have hD : ∀ p ∈ PF, ∀ l, (r p).d l ≠ 0 → D l = (r p).d l := fun p hp l hl => by
    have h1 := hB p hp l hl
    simp only [D, h1]
    omega
  -- the test states
  let st : (I → ℕ) → ℕ → ℕ → I →₀ ℕ := fun c M N =>
    Finsupp.onFinset U (fun l => if l = i then N else if l ∈ U then M * c l * D l else 0) (by
      intro l hl
      by_contra h
      have : l ≠ i := fun h' => h (h' ▸ hiU)
      simp [this, h] at hl)
  have sti : ∀ c M N, st c M N i = N := fun c M N => by simp [st]
  have stU : ∀ c M N l, l ∈ U → l ≠ i → st c M N l = M * c l * D l := fun c M N l hl hl' => by
    simp [st, hl, hl']
  have stO : ∀ c M N l, l ∉ U → st c M N l = 0 := fun c M N l hl => by
    have : l ≠ i := fun h' => hl (h' ▸ hiU)
    simp [st, hl, this]
  have countP : ∀ c M N, (∀ l, 1 ≤ c l) → (∀ p ∈ PF, ∃ l, (r p).d l ≠ 0 ∧ c l = 1) →
      ∀ p ∈ PF, firingCount (r p) (st c M N) = M := by
    intro c M N hc hc' p hp
    apply le_antisymm
    · obtain ⟨l, hl, hl1⟩ := hc' p hp
      obtain ⟨h1, h2⟩ := hPmem p hp l hl
      have h3 := firingCount_mul_le (hd p) (st c M N) l
      rw [stU c M N l h1 h2, hl1, hD p hp l hl, mul_one] at h3
      exact Nat.le_of_mul_le_mul_right h3 (Nat.pos_of_ne_zero hl)
    · rw [le_firingCount (hd p)]
      intro l
      by_cases hl : (r p).d l = 0
      · simp [hl]
      · obtain ⟨h1, h2⟩ := hPmem p hp l hl
        rw [stU c M N l h1 h2, hD p hp l hl]
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (hc l))
  have countO : ∀ c M N q, firingCount (r q) (st c M N) ≠ 0 → ∀ l, (r q).d l ≠ 0 → l ∈ U := by
    intro c M N q hq l hl
    by_contra h
    have h1 := (firingCount_ne_zero (hd q)).1 hq l
    rw [stO c M N l h] at h1
    omega
  have countI : ∀ c M N q, q ∉ PF → firingCount (r q) (st c M N) ≠ 0 → (r q).d i ≠ 0 := by
    intro c M N q hq hq'
    obtain ⟨l, hl, rfl | hl'⟩ := hPout q hq
    · exact hl
    · exact absurd (countO c M N q hq' l hl) hl'
  have count0 : ∀ c M q, q ∉ PF → firingCount (r q) (st c M 0) = 0 := by
    intro c M q hq
    by_contra h
    have h1 := (firingCount_ne_zero (hd q)).1 h i
    rw [sti] at h1
    exact countI c M 0 q hq h (by omega)
  -- the predicted state when register `i` is empty
  have F0 : ∀ c M, (∀ l, 1 ≤ c l) → (∀ p ∈ PF, ∃ l, (r p).d l ≠ 0 ∧ c l = 1) → ∀ l,
      finalState r (st c M 0) l = st c M 0 l + (M : ℤ) * (A l - B l) := by
    intro c M hc hc' l
    obtain ⟨E, hE1, -, hE3⟩ := finalState_split (he (st c M 0)).1 (countP c M 0 hc hc')
    have h0 : ∑ q ∈ E, (firingCount (r q) (st c M 0) : ℤ) * (r q).disp l = 0 :=
      Finset.sum_eq_zero fun q hq => by rw [count0 c M q (hE1 q hq)]; simp
    rw [hE3 l, h0, add_zero]
  have hone : ∀ p ∈ PF, ∃ l, (r p).d l ≠ 0 ∧ (fun _ : I => 1) l = 1 := fun p _ => by
    obtain ⟨l, hl⟩ := exists_d_ne (hd p)
    exact ⟨l, hl, rfl⟩
  have hjP : j ∉ PF := fun h => (hPmem j h i hij).2 rfl
  have htP : t ∉ PF := fun h => (hPmem t h i hit).2 rfl
  obtain ⟨Mj, hMj1, hMj⟩ := exists_bound (r j).d
  obtain ⟨Mt, hMt1, hMt⟩ := exists_bound (r t).d
  -- (I) register `i` receives something
  have hAi : 1 ≤ A i := by
    by_contra hA
    have hA0 : A i = 0 := by omega
    set N := (r j).d i * (r t).d i with hN
    have hNpos : 0 < N := Nat.mul_pos (Nat.pos_of_ne_zero hij) (Nat.pos_of_ne_zero hit)
    set s := st (fun _ => 1) (Mj * Mt) N with hs
    obtain ⟨E, hE1, hE2, hE3⟩ := finalState_split (he s).1
      (countP (fun _ => 1) (Mj * Mt) N (fun _ => le_rfl) hone)
    have h1 := (he s).2.1 i
    have h2 : ∑ q ∈ E, (firingCount (r q) s : ℤ) * (r q).disp i =
        -(∑ q ∈ E, firingCount (r q) s * (r q).d i : ℕ) := by
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases h : firingCount (r q) s = 0
      · simp [h]
      · rw [disp, (Nat.mul_eq_zero.1 (hred q i)).resolve_right (countI _ _ _ q (hE1 q hq) h)]
        push_cast; ring
    have hqj : (r t).d i ≤ firingCount (r j) s := by
      rw [le_firingCount (hd j)]
      intro l
      by_cases hl : (r j).d l = 0
      · simp [hl]
      · by_cases hli : l = i
        · subst hli
          rw [hs, sti, hN, mul_comm]
        · rw [hs, stU _ _ _ l (hjU l hl) hli, mul_one, mul_comm Mj Mt]
          exact (Nat.mul_le_mul (hMt i) (hMj l)).trans (Nat.le_mul_of_pos_right _ (hD1 l))
    have hqt : (r j).d i ≤ firingCount (r t) s := by
      rw [le_firingCount (hd t)]
      intro l
      by_cases hl : (r t).d l = 0
      · simp [hl]
      · by_cases hli : l = i
        · subst hli
          rw [hs, sti, hN]
        · rw [hs, stU _ _ _ l (htU l hl) hli, mul_one]
          exact (Nat.mul_le_mul (hMj i) (hMt l)).trans (Nat.le_mul_of_pos_right _ (hD1 l))
    have h3 : 2 * N ≤ ∑ q ∈ E, firingCount (r q) s * (r q).d i := by
      calc 2 * N ≤ firingCount (r j) s * (r j).d i + firingCount (r t) s * (r t).d i := by
            have h4 : N ≤ firingCount (r j) s * (r j).d i := by
              rw [hN, mul_comm]; exact Nat.mul_le_mul_right _ hqj
            have h5 : N ≤ firingCount (r t) s * (r t).d i := Nat.mul_le_mul_right _ hqt
            omega
        _ = ∑ q ∈ {j, t}, firingCount (r q) s * (r q).d i := by rw [Finset.sum_pair hjt]
        _ ≤ _ := by
            refine Finset.sum_le_sum_of_subset fun q hq => ?_
            rw [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact hE2 q hjP (by omega)
            · exact hE2 q htP (by omega)
    rw [hE3 i, h2] at h1
    change 0 ≤ (s i : ℤ) + _ * ((A i : ℤ) - (B i : ℤ)) + _ at h1
    rw [hA0, hBi, hs, sti] at h1
    push_cast at h1 h3
    have h6 : ((2 * N : ℕ) : ℤ) ≤ (∑ q ∈ E, firingCount (r q) s * (r q).d i : ℕ) := by
      exact_mod_cast h3
    push_cast at h6
    have h7 : (0 : ℤ) < N := by exact_mod_cast hNpos
    simp only [hs] at h6
    linarith
  -- (II) a guard through `i` inside `U` is all of `U`
  have hfull : ∀ q, (r q).d i ≠ 0 → (∀ l, (r q).d l ≠ 0 → l ∈ U) → ∀ l ∈ U, (r q).d l ≠ 0 := by
    intro q hqi hqU
    obtain ⟨p, hp, hpq⟩ : ∃ p ∈ PF, ∀ l, (r p).d l ≠ 0 → (r q).d l ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨M, hM1, hM⟩ := exists_bound (r q).d
      let c : I → ℕ := fun l => if (r q).d l ≠ 0 then 2 else 1
      have hc : ∀ l, 1 ≤ c l := fun l => by simp only [c]; split_ifs <;> omega
      have hc' : ∀ p ∈ PF, ∃ l, (r p).d l ≠ 0 ∧ c l = 1 := fun p hp => by
        obtain ⟨l, hl, hl'⟩ := hcon p hp
        exact ⟨l, hl, by simp [c, hl']⟩
      refine (he (st c M 0)).2.2 q fun l => ?_
      by_cases hl : (r q).d l = 0
      · rw [hl]; exact (he (st c M 0)).2.1 l
      · rw [F0 c M hc hc' l]
        have h1 : ((r q).d l : ℤ) ≤ M := by exact_mod_cast hM l
        have h2 : (0 : ℤ) ≤ M := by positivity
        by_cases hli : l = i
        · subst hli
          rw [sti, hBi]
          have h3 : (1 : ℤ) ≤ A l := by exact_mod_cast hAi
          push_cast
          nlinarith
        · rw [stU c M 0 l (hqU l hl) hli]
          have h3 : c l = 2 := by simp [c, hl]
          have h4 : (1 : ℤ) ≤ D l := by exact_mod_cast hD1 l
          have h5 : (B l : ℤ) ≤ D l := by exact_mod_cast hDB l
          have h6 : (0 : ℤ) ≤ A l := by positivity
          rw [h3]
          push_cast
          nlinarith
    have hpqne : p ≠ q := fun h => (hPmem p hp i (h ▸ hqi)).2 rfl
    have hsub : (r p).d.support ∪ (r q).d.support = (r q).d.support :=
      Finset.union_eq_right.2 fun l hl =>
        Finsupp.mem_support_iff.2 (hpq l (Finsupp.mem_support_iff.1 hl))
    have hqU' : (r q).d.support ⊆ U := fun l hl => hqU l (Finsupp.mem_support_iff.1 hl)
    have heq : (r q).d.support = U := by
      by_contra hne
      have h1 := IH p q hpqne (by
        rw [hsub]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hqU', hne⟩))
      obtain ⟨l, hl⟩ := exists_d_ne (hd p)
      exact Finset.disjoint_left.1 h1 (Finsupp.mem_support_iff.2 hl)
        (Finsupp.mem_support_iff.2 (hpq l hl))
    intro l hl
    rw [← heq] at hl
    exact Finsupp.mem_support_iff.1 hl
  -- (III) the contradiction
  have hF0 := F0 (fun _ => 1) Mj (fun _ => le_rfl) hone
  obtain ⟨l, hl⟩ := not_forall.1 ((he (st (fun _ => 1) Mj 0)).2.2 j)
  rw [not_le, hF0 l] at hl
  have hMjl : ((r j).d l : ℤ) ≤ Mj := by exact_mod_cast hMj l
  have hMj0 : (1 : ℤ) ≤ Mj := by exact_mod_cast hMj1
  have hlj : (r j).d l ≠ 0 := by
    intro h0
    have h1 := (he (st (fun _ => 1) Mj 0)).2.1 l
    rw [hF0 l] at h1
    rw [h0] at hl
    push_cast at hl
    linarith
  have hli : l ≠ i := by
    rintro rfl
    rw [sti, hBi] at hl
    have h3 : (1 : ℤ) ≤ A l := by exact_mod_cast hAi
    push_cast at hl
    nlinarith
  have hlU := hjU l hlj
  rw [stU _ _ _ l hlU hli] at hl
  set s := st (fun _ => 1) Mj ((r j).d i) with hs
  obtain ⟨E, hE1, hE2, hE3⟩ := finalState_split (he s).1
    (countP (fun _ => 1) Mj ((r j).d i) (fun _ => le_rfl) hone)
  have h1 := (he s).2.1 l
  have h2 : ∑ q ∈ E, (firingCount (r q) s : ℤ) * (r q).disp l =
      -(∑ q ∈ E, firingCount (r q) s * (r q).d l : ℕ) := by
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    by_cases h : firingCount (r q) s = 0
    · simp [h]
    · have h3 := hfull q (countI _ _ _ q (hE1 q hq) h) (countO _ _ _ q h) l hlU
      rw [disp, (Nat.mul_eq_zero.1 (hred q l)).resolve_right h3]
      push_cast; ring
  have hqj : firingCount (r j) s ≠ 0 := by
    rw [firingCount_ne_zero (hd j)]
    intro m
    by_cases hm : (r j).d m = 0
    · simp [hm]
    · by_cases hmi : m = i
      · subst hmi; rw [hs, sti]
      · rw [hs, stU _ _ _ m (hjU m hm) hmi, mul_one]
        exact (hMj m).trans (Nat.le_mul_of_pos_right _ (hD1 m))
  have h3 : 1 ≤ ∑ q ∈ E, firingCount (r q) s * (r q).d l := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun q => firingCount (r q) s * (r q).d l)
      (fun _ _ => Nat.zero_le _) (hE2 j hjP hqj))
    exact Nat.mul_pos (Nat.pos_of_ne_zero hqj) (Nat.pos_of_ne_zero hlj)
  have h4 : (1 : ℤ) ≤ (∑ q ∈ E, firingCount (r q) s * (r q).d l : ℕ) := by exact_mod_cast h3
  rw [hE3 l, h2] at h1
  change 0 ≤ (s l : ℤ) + _ * ((A l : ℤ) - (B l : ℤ)) + _ at h1
  rw [hs, stU _ _ _ l hlU hli] at h1
  simp only [hs] at h4
  push_cast at h1 hl h4
  have h5 : (Mj : ℤ) * (D l + (A l - B l)) < Mj * 1 := by linarith
  have h6 : (D l : ℤ) + (A l - B l) < 1 := lt_of_mul_lt_mul_left h5 (by linarith)
  have h7 : (Mj : ℤ) * (D l + (A l - B l)) ≤ Mj * 0 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

private theorem sep_of_predicts (hred : ∀ j, (r j).Reduced) (hd : ∀ j, (r j).d ≠ 0)
    (he : Predicts r) : Separated r := by
  classical
  have step1 : ∀ n, ∀ j t, j ≠ t → ((r j).d.support ∪ (r t).d.support).card = n →
      Disjoint (r j).d.support (r t).d.support := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j t hjt hn
      by_contra hcon
      obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.1 hcon
      exact no_minimal_pair hred hd he hjt (Finsupp.mem_support_iff.1 hi)
        (Finsupp.mem_support_iff.1 hi') fun p p' hpp hlt => ih _ (hn ▸ hlt) p p' hpp rfl
  have hS1 : ∀ j t, j ≠ t → ∀ i, (r j).d i = 0 ∨ (r t).d i = 0 := by
    intro j t hjt i
    by_contra h
    push Not at h
    exact Finset.disjoint_left.1 (step1 _ j t hjt rfl) (Finsupp.mem_support_iff.2 h.1)
      (Finsupp.mem_support_iff.2 h.2)
  refine ⟨hS1, fun t j i => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨hti, hji⟩ := h
  have hdj : (r j).d i = 0 := (Nat.mul_eq_zero.1 (hred j i)).resolve_left hji
  have hjt : j ≠ t := by rintro rfl; exact hti hdj
  obtain ⟨M, hM1, hM⟩ := exists_bound (r t).d
  set s : I →₀ ℕ := M • (r j).d + M • ((r t).d.erase i) with hs
  have hsl : ∀ l, s l = M * (r j).d l + M * (r t).d.erase i l := fun l => by simp [hs]
  have hq : ∀ q, q ≠ j → firingCount (r q) s = 0 := by
    intro q hq
    by_contra h0
    have h1 := (firingCount_ne_zero (hd q)).1 h0
    by_cases hqt : q = t
    · subst hqt
      have h2 := h1 i
      rw [hsl, hdj, Finsupp.erase_same] at h2
      omega
    · obtain ⟨l, hl⟩ := exists_d_ne (hd q)
      have h2 := h1 l
      have h3 : (r t).d.erase i l = 0 := by
        by_cases hli : l = i
        · rw [hli, Finsupp.erase_same]
        · rw [Finsupp.erase_ne hli]
          exact (hS1 q t hqt l).resolve_left hl
      rw [hsl, (hS1 q j hq l).resolve_left hl, h3] at h2
      omega
  have hqj : firingCount (r j) s = M := by
    apply le_antisymm
    · obtain ⟨l, hl⟩ := exists_d_ne (hd j)
      have h1 := firingCount_mul_le (hd j) s l
      have h3 : (r t).d.erase i l = 0 := by
        by_cases hli : l = i
        · rw [hli, Finsupp.erase_same]
        · rw [Finsupp.erase_ne hli]
          exact (hS1 j t hjt l).resolve_left hl
      rw [hsl, h3, mul_zero, add_zero] at h1
      exact Nat.le_of_mul_le_mul_right h1 (Nat.pos_of_ne_zero hl)
    · rw [le_firingCount (hd j)]
      intro l
      rw [hsl]
      omega
  refine (he s).2.2 t fun l => ?_
  have hF : finalState r s l = (M : ℤ) * (r j).a l + M * (r t).d.erase i l := by
    rw [finalState, finsum_eq_single _ j fun q hqj => by rw [hq q hqj]; simp, hqj, hsl, disp]
    push_cast; ring
  rw [hF]
  by_cases hli : l = i
  · subst hli
    rw [Finsupp.erase_same]
    have h1 : (r t).d l ≤ M * (r j).a l :=
      (hM l).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hji))
    push_cast
    have h2 : ((r t).d l : ℤ) ≤ M * (r j).a l := by exact_mod_cast h1
    linarith
  · rw [Finsupp.erase_ne hli]
    have h1 : (r t).d l ≤ M * (r j).a l + M * (r t).d l :=
      (Nat.le_mul_of_pos_left _ hM1).trans (Nat.le_add_left _ _)
    exact_mod_cast h1

open Function in
/-- For a family, finite or infinite and with repetitions allowed, of reduced rules the following
are equivalent, where `k_j(s) = firingCount (r j) s` is the smallest quotient `⌊s_i / d_j(i)⌋` over
the registers of the guard and `F(s) = s + ∑ k_j(s) (a_j - d_j)`:

1. every guard is nonzero, the guards have pairwise disjoint supports, and they meet no numerator;
2. every guard is nonzero, and the rules are pairwise distinct and commute pairwise;
3. from every `s` no firing sequence is infinite, and the maximal ones are exactly the words with
   letter counts `k_j(s)`;
4. from every `s` no firing sequence is infinite, and every maximal one ends in `F(s)`;
5. for every `s` the vector `F(s)` is nonnegative and no rule is enabled at it.

Conditions 4 and 5 include that only finitely many `k_j(s)` are nonzero, which is automatic for a
finite family. -/
theorem commuting_tfae [DecidableEq J] (hred : ∀ j, (r j).Reduced) :
    List.TFAE [
      (∀ j, (r j).d ≠ 0) ∧ Pairwise (Disjoint on fun j => (r j).d.support) ∧
        ∀ j t, Disjoint (r j).d.support (r t).a.support,
      (∀ j, (r j).d ≠ 0) ∧ Injective r ∧ Pairwise fun j t => Function.Commute (r j).T (r t).T,
      ∀ s, (¬ ∃ σ, IsInfiniteFiring r s σ) ∧
        ∀ w, IsMaximalWord r s w ↔ ∀ j, w.count j = firingCount (r j) s,
      ∀ s, {j | firingCount (r j) s ≠ 0}.Finite ∧ (¬ ∃ σ, IsInfiniteFiring r s σ) ∧
        ∀ w, IsMaximalWord r s w → ∀ i, (run r w s i : ℤ) = finalState r s i,
      ∀ s, {j | firingCount (r j) s ≠ 0}.Finite ∧ (∀ i, 0 ≤ finalState r s i) ∧
        ∀ j, ¬ ∀ i, ((r j).d i : ℤ) ≤ finalState r s i] := by
  have hsep : (Pairwise (Disjoint on fun j => (r j).d.support) ∧
      ∀ j t, Disjoint (r j).d.support (r t).a.support) ↔ Separated r := by
    simp only [Pairwise, onFun, Finset.disjoint_left, Finsupp.mem_support_iff, Separated, not_not]
    refine and_congr (forall_congr' fun j => forall_congr' fun t => forall_congr' fun _ =>
      forall_congr' fun i => ?_) (forall_congr' fun j => forall_congr' fun t =>
      forall_congr' fun i => ?_) <;> tauto
  tfae_have 1 ↔ 2 := and_congr_right fun hd => hsep.trans (separated_iff.trans
    ⟨fun ⟨_, h, h'⟩ => ⟨fun j t e => by_contra fun hne => hd j (h' j t hne e), h⟩,
      fun ⟨h, h'⟩ => ⟨hred, h', fun _ _ hne e => absurd (h e) hne⟩⟩)
  tfae_have 2 → 3 := by
    rintro ⟨hd, hinj, hcomm⟩ s
    obtain ⟨-, -, h1, -, h2, -⟩ := (halts_of_commuting hred hinj hcomm).2 hd s
    exact ⟨h1, h2⟩
  tfae_have 3 → 4 := by
    intro h s
    obtain ⟨h1, h2⟩ := h s
    obtain ⟨w0, hw0⟩ := (exists_maximalWord_or_infiniteFiring r s).resolve_right h1
    refine ⟨w0.toFinset.finite_toSet.subset fun j hj => ?_, h1, fun w hw i => ?_⟩
    · have h3 := (h2 w0).1 hw0 j
      rw [Set.mem_ofPred_eq, ← h3] at hj
      by_contra h4
      exact hj (List.count_eq_zero_of_not_mem fun h5 => h4 (by simpa using h5))
    · rw [run_of_firable hw.1, finalState]
      simp only [(h2 w).1 hw]
  tfae_have 4 → 5 := by
    intro h s
    obtain ⟨h0, h1, h2⟩ := h s
    obtain ⟨w, hw⟩ := (exists_maximalWord_or_infiniteFiring r s).resolve_right h1
    have h3 := h2 w hw
    refine ⟨h0, fun i => h3 i ▸ Int.natCast_nonneg _, fun j hj => hw.2 j fun i => ?_⟩
    have := hj i
    rw [← h3 i] at this
    exact_mod_cast this
  tfae_have 5 → 1 := fun h => by
    have hd : ∀ j, (r j).d ≠ 0 := fun j hj =>
      (h 0).2.2 j fun i => by rw [hj]; exact (h 0).2.1 i
    exact ⟨hd, hsep.2 (sep_of_predicts hred hd h)⟩
  tfae_finish

private theorem isInfiniteFiring_cons {s : I →₀ ℕ} {j : J} (hj : (r j).d ≤ s) {σ : ℕ → J}
    (h : IsInfiniteFiring r ((r j).T s) σ) :
    IsInfiniteFiring r s fun n => Nat.casesOn n j σ := by
  rintro (_ | n)
  · trivial
  · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    exact ⟨hj, h n⟩

/-- For a family of arbitrary guarded rules, finite or infinite and with repetitions allowed, the
following are equivalent. From every state `s` no firing sequence is infinite, and the maximal ones
are exactly the words in which each `j` occurs `firingCount (r j) s` times. The rules are reduced,
have nonzero guards, are pairwise distinct and commute pairwise. -/
theorem letter_counts_iff [DecidableEq J] (r : J → Rule I) :
    (∀ s, (¬ ∃ σ, IsInfiniteFiring r s σ) ∧
        ∀ w, IsMaximalWord r s w ↔ ∀ j, w.count j = firingCount (r j) s) ↔
      (∀ j, (r j).Reduced) ∧ (∀ j, (r j).d ≠ 0) ∧ Function.Injective r ∧
        Pairwise fun j t => Function.Commute (r j).T (r t).T := by
  refine ⟨fun h => ?_, fun ⟨hred, h⟩ => ((commuting_tfae hred).out 2 3).1 h⟩
  have hd : ∀ j, (r j).d ≠ 0 := fun j hj =>
    (exists_maximalWord_or_infiniteFiring r 0).elim
      (fun ⟨w, hw⟩ => hw.2 j (by rw [hj]; exact zero_le)) (h 0).1
  have hred : ∀ j, (r j).Reduced := by
    intro j
    -- from `d + (d - a)` rule `j` fires twice, so its firing count there is at least two
    set s := (r j).d + ((r j).d - (r j).a) with hs
    have h1 : (r j).d ≤ s := le_self_add
    have h2 : (r j).d ≤ (r j).T s := by
      intro i
      have e : (r j).T s i = s i - (r j).d i + (r j).a i := by simp [T, h1]
      rw [e, hs, Finsupp.add_apply, Finsupp.tsub_apply]
      omega
    obtain ⟨w, hw⟩ := (exists_maximalWord_or_infiniteFiring r
      ((r j).T ((r j).T s))).resolve_right fun ⟨σ, hσ⟩ =>
        (h s).1 ⟨_, isInfiniteFiring_cons h1 (isInfiniteFiring_cons h2 hσ)⟩
    have h3 : IsMaximalWord r s (j :: j :: w) := ⟨⟨h1, h2, hw.1⟩, hw.2⟩
    have h4 := ((h s).2 _).1 h3 j
    have h5 : 2 ≤ firingCount (r j) s := by rw [← h4]; simp
    intro i
    have h6 := (le_firingCount (hd j)).1 h5 i
    simp only [hs, Finsupp.add_apply, Finsupp.tsub_apply] at h6
    rw [Nat.mul_eq_zero]
    omega
  exact ⟨hred, ((commuting_tfae hred).out 2 3).2 h⟩

end D5.S0.Computability.GuardedRules.ScheduleCharacterisation
