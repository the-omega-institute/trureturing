/- GID: D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection
   mirror-E: none(waiver:pure-finite-group-theorem)
   anchors: []
   utility: none
   digest: Invariant finite selections and cyclic difference classes. -/

import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic

namespace D5.S3.FiniteGroups.GeneralizedCayley.Selection

open Set Function

variable {X : Type*} [Finite X]

def Stable (j : X → X) (S : Set X) : Prop := ∀ x, j x ∈ S ↔ x ∈ S

omit [Finite X] in
private lemma stable_pair {j : X → X} (hj : Involutive j) (x : X) :
    Stable j {x, j x} := by
  intro y
  change (j y = x ∨ j y = j x) ↔ (y = x ∨ y = j x)
  rw [hj.eq_iff, hj.injective.eq_iff, or_comm]

private lemma even_of_fixed_free_aux {j : X → X} (hj : Involutive j) (n : ℕ) (S : Set X)
    (hcard : S.ncard = n) (hS : Stable j S) (hf : ∀ x ∈ S, j x ≠ x) : n % 2 = 0 := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨x, hx⟩ := hs
      let P : Set X := {x, j x}
      have hP : P ⊆ S := by
        intro y hy
        rcases show y = x ∨ y = j x from hy with rfl | rfl
        · exact hx
        · exact (hS _).2 hx
      have htwo : P.ncard = 2 := Set.ncard_pair (hf x hx).symm
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hP
      rw [htwo, hcard] at hadd
      have he := ih (S \ P).ncard (by omega) (S \ P) rfl
        (fun y => by change (_ ∧ ¬ _) ↔ (_ ∧ ¬ _); rw [hS y, stable_pair hj x y])
        (fun y hy => hf y hy.1)
      omega
    · have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
      simp [he] at hcard
      omega

theorem even_of_fixed_free {j : X → X} (hj : Involutive j) {S : Set X}
    (hS : Stable j S) (hf : ∀ x ∈ S, j x ≠ x) : S.ncard % 2 = 0 :=
  even_of_fixed_free_aux hj _ S rfl hS hf

private lemma choose_aux {j : X → X} (hj : Involutive j) (n : ℕ) (S : Set X)
    (hcard : S.ncard = n) (hS : Stable j S) (k : ℕ) (hk : k ≤ n)
    (hp : k % 2 = 0 ∨ ∃ x ∈ S, j x = x) :
    ∃ T ⊆ S, Stable j T ∧ T.ncard = k := by
  classical
  induction n using Nat.strong_induction_on generalizing S k with
  | h n ih =>
    by_cases hzero : k = 0
    · exact ⟨∅, empty_subset _, fun _ => by simp, by simp [hzero]⟩
    by_cases hone : k = 1
    · obtain ⟨x, hx, he⟩ := hp.resolve_left (by omega)
      refine ⟨{x}, singleton_subset_iff.mpr hx, fun y => ?_, by simp [hone]⟩
      simp only [mem_singleton_iff]
      rw [hj.eq_iff, he]
    by_cases hnf : ∃ x ∈ S, j x ≠ x
    · obtain ⟨x, hx, hneq⟩ := hnf
      let P : Set X := {x, j x}
      have hP : P ⊆ S := by
        intro y hy
        rcases show y = x ∨ y = j x from hy with rfl | rfl
        · exact hx
        · exact (hS _).2 hx
      have htwo : P.ncard = 2 := Set.ncard_pair hneq.symm
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hP
      rw [htwo, hcard] at hadd
      have hSp : Stable j (S \ P) := fun y => by
        change (_ ∧ ¬ _) ↔ (_ ∧ ¬ _)
        rw [hS y, stable_pair hj x y]
      have hp' : (k - 2) % 2 = 0 ∨ ∃ y ∈ S \ P, j y = y := by
        rcases hp with he | ⟨y, hy, hyf⟩
        · exact Or.inl (by omega)
        · refine Or.inr ⟨y, ⟨hy, ?_⟩, hyf⟩
          rintro (rfl | rfl)
          · exact hneq hyf
          · exact hneq (by rw [hj x] at hyf; exact hyf.symm)
      obtain ⟨T, hT, hTi, hTk⟩ :=
        ih (S \ P).ncard (by omega) (S \ P) rfl hSp (k - 2) (by omega) hp'
      refine ⟨T ∪ P, union_subset (hT.trans sdiff_subset) hP, ?_, ?_⟩
      · intro y
        change (j y ∈ T ∨ j y ∈ P) ↔ (y ∈ T ∨ y ∈ P)
        rw [hTi y, show j y ∈ P ↔ y ∈ P from stable_pair hj x y]
      · have hd : Disjoint T P := Set.disjoint_left.mpr fun y hy hpy => (hT hy).2 hpy
        rw [Set.ncard_union_eq hd, hTk, htwo]
        omega
    · obtain ⟨T, hT, hTk⟩ := Set.exists_subset_card_eq (hcard ▸ hk)
      refine ⟨T, hT, fun y => ?_, hTk⟩
      have hf : ∀ x ∈ S, j x = x := fun x hx =>
        not_not.mp (fun hne => hnf ⟨x, hx, hne⟩)
      constructor
      · intro hy
        have he : y = j y := (hj y).symm.trans (hf (j y) (hT hy))
        rwa [he]
      · intro hy
        rwa [hf y (hT hy)]

theorem invariant_subset_iff {j : X → X} (hj : Involutive j) {S : Set X}
    (hS : Stable j S) (k : ℕ) :
    (∃ T ⊆ S, Stable j T ∧ T.ncard = k) ↔
      k ≤ S.ncard ∧ (k % 2 = 0 ∨ ∃ x ∈ S, j x = x) := by
  classical
  constructor
  · rintro ⟨T, hT, hTi, rfl⟩
    refine ⟨Set.ncard_le_ncard hT, or_iff_not_imp_right.mpr ?_⟩
    intro hnf
    exact even_of_fixed_free hj hTi (fun x hx hfix => hnf ⟨x, hT hx, hfix⟩)
  · rintro ⟨hk, hp⟩
    exact choose_aux hj _ S rfl hS k hk hp

section Cyclic

variable (n : ℕ) [NeZero n]

abbrev Offset := {x : ZMod n // x ≠ 0}

def flipOffset (x : Offset n) : Offset n := ⟨-x.1, neg_ne_zero.mpr x.2⟩

omit [NeZero n] in
lemma flipOffset_involutive : Involutive (flipOffset n) := by
  intro x
  apply Subtype.ext
  exact neg_neg x.1

lemma card_offset : Nat.card (Offset n) = n - 1 := by
  change Nat.card (↥(({0} : Set (ZMod n))ᶜ)) = _
  rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card,
    ZMod.card]

theorem offset_fixed_iff : (∃ x, flipOffset n x = x) ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    by_contra hn
    have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    exact ZMod.ne_neg_self hodd x.2 (congrArg Subtype.val hx).symm
  · intro hn
    have hn0 := NeZero.ne n
    have hlt : n / 2 < n := by omega
    let a : ZMod n := (n / 2 : ℕ)
    have hne : a ≠ 0 := by
      intro h
      have he : a.val = n / 2 := ZMod.val_natCast_of_lt hlt
      rw [h, ZMod.val_zero] at he
      omega
    refine ⟨⟨a, hne⟩, Subtype.ext ?_⟩
    change -a = a
    rw [neg_eq_iff_add_eq_zero]
    change ((n / 2 : ℕ) : ZMod n) + _ = _
    rw [← Nat.cast_add, show n / 2 + n / 2 = n by omega, ZMod.natCast_self]

variable {Y : Type*} [Finite Y]

/-- A cyclic model of a stable block. A dot on the diagonal carries its given involution. -/
abbrev Slot (c : ℕ) (Y : Type*) := Offset n × Fin c ⊕ Y

def flipSlot (c : ℕ) (j : Y → Y) : Slot n c Y → Slot n c Y :=
  Sum.map (fun p => (flipOffset n p.1, p.2)) j

omit [Finite Y] [NeZero n] in
lemma flipSlot_involutive (c : ℕ) {j : Y → Y} (hj : Involutive j) :
    Involutive (flipSlot n c j) := by
  intro x
  cases x with
  | inl p => rcases p with ⟨o, k⟩; simp [flipSlot, flipOffset_involutive n o]
  | inr y => simp [flipSlot, hj y]

lemma card_slot (c : ℕ) : Nat.card (Slot n c Y) = (n - 1) * c + Nat.card Y := by
  classical
  let := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
    ← Nat.card_eq_fintype_card (α := Offset n), card_offset, Fintype.card_fin,
    ← Nat.card_eq_fintype_card (α := Y)]

theorem stable_slots (c : ℕ) (hc : 0 < c) {j : Y → Y} (hj : Involutive j) (b : ℕ) :
    (∃ T : Set (Slot n c Y), Stable (flipSlot n c j) T ∧ T.ncard = b) ↔
      b ≤ (n - 1) * c + Nat.card Y ∧ (b % 2 = 0 ∨ n % 2 = 0 ∨ ∃ y, j y = y) := by
  classical
  let := Fintype.ofFinite Y
  let : Fintype (Slot n c Y) := inferInstanceAs (Fintype (Offset n × Fin c ⊕ Y))
  have hfix : (∃ x, flipSlot n c j x = x) ↔ n % 2 = 0 ∨ ∃ y, j y = y := by
    constructor
    · rintro ⟨x, hx⟩
      cases x with
      | inl p =>
        exact Or.inl ((offset_fixed_iff n).mp ⟨p.1,
          congrArg Prod.fst (Sum.inl.inj hx)⟩)
      | inr y => exact Or.inr ⟨y, Sum.inr.inj hx⟩
    · rintro (hn | ⟨y, hy⟩)
      · obtain ⟨o, ho⟩ := (offset_fixed_iff n).mpr hn
        exact ⟨Sum.inl (o, ⟨0, hc⟩), by simp [flipSlot, ho]⟩
      · exact ⟨Sum.inr y, by simp [flipSlot, hy]⟩
  simpa only [subset_univ, true_and, mem_univ, Set.ncard_univ, card_slot, hfix] using
    (invariant_subset_iff (flipSlot_involutive n c hj) (S := univ)
      (fun _ => iff_of_true trivial trivial) b)

/-- The endpoint of a slot in row x, with diagonal slots kept in row x. -/
def finish (c : ℕ) (x : ZMod n) : Slot n c Y → ZMod n
  | Sum.inl p => x + p.1.1
  | Sum.inr _ => x

def reverseSlot (c : ℕ) (j : Y → Y) (p : ZMod n × Slot n c Y) :
    ZMod n × Slot n c Y := (finish n c p.1 p.2, flipSlot n c j p.2)

end Cyclic

end D5.S3.FiniteGroups.GeneralizedCayley.Selection
