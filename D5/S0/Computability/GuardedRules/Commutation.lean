/- GID: D5/S0/Computability/GuardedRules/Commutation
   generality: G
   mirror-B: D5/B/S0/Computability/GuardedRules/Commutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact criterion for the maps of two guarded counter rules to commute on every state. -/

import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Commuting guarded counter rules

A state assigns a natural number to every register and is zero outside a finite set of registers.
A guarded rule `(a, d)` acts on states by `s ↦ s - d + a` when `d ≤ s` and fixes every other state.
The guard `d` is also the amount removed, so a register with `0 < a i` and `0 < d i` is tested and
partly restored, as a catalyst is.

* `commute_iff` decides when the total maps of two arbitrary rules commute.
* `commute_iff_of_reduced` is the simpler criterion for rules without catalysts, together with an
  explicit state at which the two orders of application differ.
* `separated_iff` reads off the pairwise commuting families of such rules from their supports; only
  rules with zero guard may be repeated in them.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.GuardedRules.Commutation

/-- A guarded rule `(a, d)` on a set `I` of registers. -/
@[ext] structure Rule (I : Type*) where
  /-- the amounts added -/
  a : I →₀ ℕ
  /-- the guard, which is also the amount removed -/
  d : I →₀ ℕ

variable {I J : Type*}

namespace Rule

/-- The displacement `a - d`, with integer coordinates. -/
def disp (r : Rule I) (i : I) : ℤ := (r.a i : ℤ) - (r.d i : ℤ)

/-- A rule is reduced if no register is both tested and restored: `a i * d i = 0` for all `i`. -/
def Reduced (r : Rule I) : Prop := ∀ i, r.a i * r.d i = 0

open Classical in
/-- The total map of a rule: `s ↦ s - d + a` if `d ≤ s`, and `s ↦ s` otherwise. -/
noncomputable def T (r : Rule I) (s : I →₀ ℕ) : I →₀ ℕ :=
  if r.d ≤ s then s - r.d + r.a else s

private theorem T_of_le {r : Rule I} {s : I →₀ ℕ} (h : r.d ≤ s) (i : I) :
    r.T s i = s i - r.d i + r.a i := by
  simp [T, h]

private theorem T_of_not_le {r : Rule I} {s : I →₀ ℕ} (h : ¬ r.d ≤ s) : r.T s = s := by
  simp [T, h]

private theorem T_eq_self {r : Rule I} {s : I →₀ ℕ} (h : r.d ≤ s) (hT : r.T s = s) :
    r.a = r.d := by
  ext i
  have h1 := T_of_le h i
  rw [hT] at h1
  have := h i
  omega

private theorem T_of_trivial {r : Rule I} (h : r.a = r.d) (s : I →₀ ℕ) : r.T s = s := by
  by_cases hs : r.d ≤ s
  · ext i
    rw [T_of_le hs, h]
    have := hs i
    omega
  · exact T_of_not_le hs

/-- The first rule never enables the second. -/
private theorem never_enables {r r' : Rule I} (hc : Function.Commute r.T r'.T)
    (h' : r'.a ≠ r'.d) {s : I →₀ ℕ} (hs' : r'.d ≤ r.T s) : r'.d ≤ s := by
  by_contra hn
  have h1 : r.T (r'.T s) = r'.T (r.T s) := hc s
  rw [T_of_not_le hn] at h1
  exact h' (T_eq_self hs' h1.symm)

/-- If the first rule disables the second at a state where both are enabled, then the
two displacements agree. -/
private theorem never_disables {r r' : Rule I} (hc : Function.Commute r.T r'.T)
    (h' : r'.a ≠ r'.d) {s : I →₀ ℕ} (hs : r.d ≤ s) (hs' : r'.d ≤ s) (hA : ¬ r'.d ≤ r.T s) :
    ¬ r.d ≤ r'.T s ∧ ∀ i, r.a i + r'.d i = r'.a i + r.d i := by
  have h1 : r.T (r'.T s) = r'.T (r.T s) := hc s
  rw [T_of_not_le hA] at h1
  by_cases hB : r.d ≤ r'.T s
  · exfalso
    apply h'
    ext i
    have h2 := DFunLike.congr_fun h1 i
    rw [T_of_le hB, T_of_le hs', T_of_le hs] at h2
    have := hs i; have := hs' i; have := hB i
    rw [T_of_le hs'] at this
    omega
  · refine ⟨hB, fun i => ?_⟩
    have h2 := DFunLike.congr_fun h1 i
    have := hs i; have := hs' i
    rw [T_of_not_le hB, T_of_le hs, T_of_le hs'] at h2
    omega

/-- Lemma 0 for a commuting pair with different displacements. -/
private theorem criterion_half {r r' : Rule I} (hc : Function.Commute r.T r'.T)
    (h' : r'.a ≠ r'.d) (hne : ¬ ∀ i, r.a i + r'.d i = r'.a i + r.d i) (i : I)
    (hi : r.a i ≠ r.d i) : r'.d i ≤ r.a i ∧ r'.d i ≤ r.d i := by
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hs : r.d ≤ r.d ⊔ r'.d := le_sup_left
    have hs' : r'.d ≤ r.d ⊔ r'.d := le_sup_right
    have h2 : r'.d ≤ r.T (r.d ⊔ r'.d) := by
      by_contra hA
      exact hne (never_disables hc h' hs hs' hA).2
    have h3 := h2 i
    rw [T_of_le hs, Finsupp.sup_apply] at h3
    omega
  · have hs : r.d ≤ (r.a ⊔ r'.d) - r.a + r.d := le_add_self
    have h2 : r'.d ≤ r.T ((r.a ⊔ r'.d) - r.a + r.d) := by
      intro l
      rw [T_of_le hs]
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.sup_apply]
      omega
    have h3 := never_enables hc h' h2 i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.sup_apply] at h3
    omega

private theorem equal_disp_half {r r' : Rule I} (hc : Function.Commute r.T r'.T)
    (h' : r'.a ≠ r'.d) (heq : ∀ i, r.a i + r'.d i = r'.a i + r.d i) (i : I)
    (hi : r.a i ≠ r.d i) : r'.d i ≤ r.d i := by
  classical
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · by_contra hcon
    push Not at hcon
    set s : I →₀ ℕ := (r.d + r'.d + (r.d - r.a)).update i (max (r'.d i) (r.d i + (r.d i - r.a i)))
      with hsdef
    have hsi : s i = max (r'.d i) (r.d i + (r.d i - r.a i)) := by simp [hsdef]
    have hsl : ∀ l, l ≠ i → s l = r.d l + r'.d l + (r.d l - r.a l) := by
      intro l hl
      simp [hsdef, Finsupp.update_apply, hl]
    have hs : r.d ≤ s := by
      intro l
      by_cases hl : l = i
      · subst hl; rw [hsi]; omega
      · rw [hsl l hl]; omega
    have hs' : r'.d ≤ s := by
      intro l
      by_cases hl : l = i
      · subst hl; rw [hsi]; omega
      · rw [hsl l hl]; omega
    have hA : ¬ r'.d ≤ r.T s := by
      intro h
      have := h i
      rw [T_of_le hs, hsi] at this
      omega
    apply (never_disables hc h' hs hs' hA).1
    intro l
    have h1 := heq l
    rw [T_of_le hs']
    by_cases hl : l = i
    · subst hl; rw [hsi]; omega
    · rw [hsl l hl]; omega
  · have hs : r.d ≤ (r.a ⊔ r'.d) - r.a + r.d := le_add_self
    have h2 : r'.d ≤ r.T ((r.a ⊔ r'.d) - r.a + r.d) := by
      intro l
      rw [T_of_le hs]
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.sup_apply]
      omega
    have h3 := never_enables hc h' h2 i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.sup_apply] at h3
    omega

/-- Under (iii), firing the first rule does not change whether the second is enabled. -/
private theorem enabled_iff_of_criterion {r r' : Rule I}
    (h : ∀ i, r.a i ≠ r.d i → r'.d i ≤ r.a i ∧ r'.d i ≤ r.d i) {s : I →₀ ℕ} (hs : r.d ≤ s) :
    r'.d ≤ r.T s ↔ r'.d ≤ s := by
  refine forall_congr' fun i => ?_
  rw [T_of_le hs]
  have h1 := hs i
  by_cases hi : r.a i = r.d i
  · rw [hi]; omega
  · have := h i hi
    omega

private theorem commute_of_criterion {r r' : Rule I}
    (h : ∀ i, r.a i ≠ r.d i → r'.d i ≤ r.a i ∧ r'.d i ≤ r.d i)
    (h' : ∀ i, r'.a i ≠ r'.d i → r.d i ≤ r'.a i ∧ r.d i ≤ r'.d i) :
    Function.Commute r.T r'.T := by
  intro s
  by_cases hs : r.d ≤ s <;> by_cases hs' : r'.d ≤ s
  · ext i
    have h1 := (enabled_iff_of_criterion h hs).2 hs'
    have h2 := (enabled_iff_of_criterion h' hs').2 hs
    rw [T_of_le h1, T_of_le h2, T_of_le hs, T_of_le hs']
    have := h1 i; have := h2 i
    rw [T_of_le hs] at *
    rw [T_of_le hs'] at *
    have := hs i; have := hs' i
    omega
  · have h1 := mt (enabled_iff_of_criterion h hs).1 hs'
    rw [T_of_not_le hs', T_of_not_le h1]
  · have h2 := mt (enabled_iff_of_criterion h' hs').1 hs
    rw [T_of_not_le hs, T_of_not_le h2]
  · rw [T_of_not_le hs, T_of_not_le hs', T_of_not_le hs]

private theorem commute_of_equal_disp {r r' : Rule I}
    (heq : ∀ i, r.a i + r'.d i = r'.a i + r.d i)
    (h : ∀ i, r.a i ≠ r.d i → r.d i = r'.d i) :
    Function.Commute r.T r'.T := by
  have hle : ∀ i, r.a i = r.d i ∨ r.d i = r'.d i := fun i => by
    by_cases hi : r.a i = r.d i
    · exact Or.inl hi
    · exact Or.inr (h i hi)
  intro s
  by_cases hs : r.d ≤ s <;> by_cases hs' : r'.d ≤ s
  · have hT : r.T s = r'.T s := by
      ext i
      rw [T_of_le hs, T_of_le hs']
      have := heq i; have := hs i; have := hs' i
      omega
    have hiff : r.d ≤ r.T s ↔ r'.d ≤ r.T s := by
      refine forall_congr' fun i => ?_
      rw [T_of_le hs]
      have := hs i; have := hs' i
      rcases hle i with h1 | h1 <;> omega
    rw [← hT]
    by_cases h1 : r.d ≤ r.T s
    · have h2 := hiff.1 h1
      ext i
      rw [T_of_le h1, T_of_le h2]
      have := heq i; have := h1 i; have := h2 i
      omega
    · rw [T_of_not_le h1, T_of_not_le (mt hiff.2 h1)]
  · rw [T_of_not_le hs']
    refine (T_of_not_le fun h1 => hs' ?_).symm
    intro i
    have h2 := h1 i
    rw [T_of_le hs] at h2
    have := hs i
    rcases hle i with h3 | h3 <;> omega
  · rw [T_of_not_le hs, T_of_not_le]
    intro h1
    apply hs
    intro i
    have h2 := h1 i
    rw [T_of_le hs'] at h2
    have := hs' i; have := heq i
    rcases hle i with h3 | h3 <;> omega
  · rw [T_of_not_le hs, T_of_not_le hs', T_of_not_le hs]

end Rule

open Rule

/-- Two guarded rules commute as total maps on all states exactly in three cases: one of the
displacements is zero; or the displacements are equal and the guards agree on their support; or
on the support of each displacement the guard of the other rule is at most both entries of the
rule, so that neither rule can enable or disable the other. -/
theorem commute_iff (r r' : Rule I) :
    Function.Commute r.T r'.T ↔
      (r.disp = 0 ∨ r'.disp = 0) ∨
      (r.disp = r'.disp ∧ ∀ i, r.disp i ≠ 0 → r.d i = r'.d i) ∨
      ((∀ i, r.disp i ≠ 0 → r'.d i ≤ min (r.a i) (r.d i)) ∧
        ∀ i, r'.disp i ≠ 0 → r.d i ≤ min (r'.a i) (r'.d i)) := by
  have e0 : ∀ q : Rule I, q.disp = 0 ↔ q.a = q.d := fun q => by
    rw [funext_iff, Finsupp.ext_iff]
    refine forall_congr' fun i => ?_
    simp only [disp, Pi.zero_apply]; omega
  have e1 : ∀ (q : Rule I) (i : I), q.disp i ≠ 0 ↔ q.a i ≠ q.d i := fun q i => by
    simp only [disp]; omega
  have e2 : r.disp = r'.disp ↔ ∀ i, r.a i + r'.d i = r'.a i + r.d i := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    simp only [disp]; omega
  simp only [e0, e1, e2, le_min_iff]
  constructor
  · intro hc
    by_cases h0 : r.a = r.d
    · exact Or.inl (Or.inl h0)
    by_cases h0' : r'.a = r'.d
    · exact Or.inl (Or.inr h0')
    right
    by_cases heq : ∀ i, r.a i + r'.d i = r'.a i + r.d i
    · refine Or.inl ⟨heq, fun i hi => le_antisymm ?_ (equal_disp_half hc h0' heq i hi)⟩
      refine equal_disp_half hc.symm h0 (fun l => (heq l).symm) i ?_
      have := heq i
      omega
    · exact Or.inr ⟨criterion_half hc h0' heq,
        criterion_half hc.symm h0 (fun h => heq fun l => (h l).symm)⟩
  · rintro ((h | h) | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · intro s; rw [T_of_trivial h, T_of_trivial h]
    · intro s; rw [T_of_trivial h, T_of_trivial h]
    · exact commute_of_equal_disp h1 h2
    · exact commute_of_criterion h1 h2
/-! ### Reduced rules -/

/-- The registers at which two rules interfere:
`(supp d ∩ supp d') ∪ (supp a ∩ supp d') ∪ (supp a' ∩ supp d)`. Two numerators may overlap. -/
def conflictSet (r r' : Rule I) : Set I :=
  (↑r.d.support ∩ ↑r'.d.support) ∪ (↑r.a.support ∩ ↑r'.d.support) ∪
    (↑r'.a.support ∩ ↑r.d.support)

namespace Rule

private theorem mem_conflictSet {r r' : Rule I} {i : I} :
    i ∈ conflictSet r r' ↔ (r.d i ≠ 0 ∧ r'.d i ≠ 0) ∨ (r.a i ≠ 0 ∧ r'.d i ≠ 0) ∨
      (r'.a i ≠ 0 ∧ r.d i ≠ 0) := by
  simp [conflictSet, or_assoc]

private theorem Reduced.zero {r : Rule I} (h : r.Reduced) (i : I) : r.a i = 0 ∨ r.d i = 0 :=
  Nat.mul_eq_zero.1 (h i)

private theorem Reduced.eq_of_disp {r r' : Rule I} (h : r.Reduced) (h' : r'.Reduced)
    (heq : ∀ i, r.a i + r'.d i = r'.a i + r.d i) : r = r' := by
  have key : ∀ i, r.a i = r'.a i ∧ r.d i = r'.d i := fun i => by
    have := heq i
    rcases h.zero i with h1 | h1 <;> rcases h'.zero i with h2 | h2 <;> omega
  exact Rule.ext (Finsupp.ext fun i => (key i).1) (Finsupp.ext fun i => (key i).2)

private theorem Reduced.ne_trivial {r : Rule I} (h : r.Reduced) {i : I}
    (hi : r.a i ≠ 0 ∨ r.d i ≠ 0) : r.a ≠ r.d := fun he => by
  have h1 := DFunLike.congr_fun he i
  rcases h.zero i with h2 | h2 <;> omega

open Finsupp in
/-- The case where the first rule may enable the second at `d + d' - e_i`. -/
private theorem differ_of_enables {r r' : Rule I} (h' : r'.Reduced) {i : I}
    (ha : r.a i ≠ 0) (hd : r.d i = 0) (hd' : r'.d i ≠ 0) :
    r.T (r'.T (r.d + r'.d - single i 1)) ≠ r'.T (r.T (r.d + r'.d - single i 1)) := by
  classical
  set s := r.d + r'.d - single i 1 with hsdef
  have hsi : s i = r'.d i - 1 := by simp [hsdef, hd]
  have hsl : ∀ l, l ≠ i → s l = r.d l + r'.d l := fun l hl => by
    simp [hsdef, Ne.symm hl]
  have hs' : ¬ r'.d ≤ s := fun h => by have := h i; omega
  have hs : r.d ≤ s := fun l => by
    by_cases hl : l = i
    · subst hl; omega
    · rw [hsl l hl]; omega
  have h1 : r'.d ≤ r.T s := fun l => by
    rw [T_of_le hs]
    by_cases hl : l = i
    · subst hl; omega
    · rw [hsl l hl]; omega
  rw [T_of_not_le hs']
  exact fun h => h'.ne_trivial (Or.inr hd') (T_eq_self h1 h.symm)

open Finsupp in
/-- For different reduced rules and a register `i` in the conflict set the two orders of
application differ at the state `d + d' - e_i`. -/
private theorem T_T_ne_of_mem_conflictSet {r r' : Rule I} (h : r.Reduced) (h' : r'.Reduced)
    (hne : r ≠ r') {i : I} (hi : i ∈ conflictSet r r') :
    r.T (r'.T (r.d + r'.d - single i 1)) ≠ r'.T (r.T (r.d + r'.d - single i 1)) := by
  classical
  by_cases hb : r.d i ≠ 0 ∧ r'.d i ≠ 0
  · obtain ⟨hd, hd'⟩ := hb
    set s := r.d + r'.d - single i 1 with hsdef
    have hsi : s i = r.d i + r'.d i - 1 := by simp [hsdef]
    have hsl : ∀ l, l ≠ i → s l = r.d l + r'.d l := fun l hl => by
      simp [hsdef, Ne.symm hl]
    have hs : r.d ≤ s := fun l => by
      by_cases hl : l = i
      · subst hl; omega
      · rw [hsl l hl]; omega
    have hs' : r'.d ≤ s := fun l => by
      by_cases hl : l = i
      · subst hl; omega
      · rw [hsl l hl]; omega
    have ha := (h.zero i).resolve_right hd
    have ha' := (h'.zero i).resolve_right hd'
    have h1 : ¬ r'.d ≤ r.T s := fun hl => by
      have := hl i
      rw [T_of_le hs] at this; omega
    have h2 : ¬ r.d ≤ r'.T s := fun hl => by
      have := hl i
      rw [T_of_le hs'] at this; omega
    rw [T_of_not_le h1, T_of_not_le h2]
    intro he
    apply hne
    refine h.eq_of_disp h' fun l => ?_
    have := DFunLike.congr_fun he l
    rw [T_of_le hs, T_of_le hs'] at this
    have := hs l; have := hs' l
    omega
  · rcases mem_conflictSet.1 hi with h1 | h1 | h1
    · exact absurd h1 hb
    · exact differ_of_enables h' h1.1 (by tauto) h1.2
    · rw [add_comm r.d r'.d]
      exact (differ_of_enables h h1.1 (by tauto) h1.2).symm

end Rule

open Finsupp in
/-- Two reduced rules commute iff they are equal or their conflict set is empty. If they are
different and `i` lies in the conflict set, then the two orders of application already differ at the
single state `d + d' - e_i`. The trivial rule `(0, 0)` is included. -/
theorem commute_iff_of_reduced {r r' : Rule I} (h : r.Reduced) (h' : r'.Reduced) :
    (Function.Commute r.T r'.T ↔ r = r' ∨ conflictSet r r' = ∅) ∧
    (r ≠ r' → ∀ i ∈ conflictSet r r',
      r.T (r'.T (r.d + r'.d - single i 1)) ≠ r'.T (r.T (r.d + r'.d - single i 1))) := by
  refine ⟨⟨fun hc => ?_, ?_⟩, fun hne i hi => T_T_ne_of_mem_conflictSet h h' hne hi⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨hne, i, hi⟩ := hcon
    exact T_T_ne_of_mem_conflictSet h h' hne hi (hc _)
  · rintro (rfl | he)
    · exact fun _ => rfl
    · have key : ∀ i, (r.d i = 0 ∨ r'.d i = 0) ∧ (r.a i = 0 ∨ r'.d i = 0) ∧
          (r'.a i = 0 ∨ r.d i = 0) := fun i => by
        have : i ∉ conflictSet r r' := by rw [he]; exact Set.notMem_empty i
        rw [mem_conflictSet] at this
        tauto
      apply commute_of_criterion
      · intro i hi
        have := key i
        omega
      · intro i hi
        have := key i
        omega

/-! ### Families of rules -/

/-- The guards have pairwise disjoint supports, and none of them meets the support of a
numerator: no register lies in two guards, and no register lies in a guard and in a numerator. -/
def Separated (r : J → Rule I) : Prop :=
  (∀ j t, j ≠ t → ∀ i, (r j).d i = 0 ∨ (r t).d i = 0) ∧ ∀ j t i, (r j).d i = 0 ∨ (r t).a i = 0

/-- A family is separated iff its rules are reduced, commute pairwise, and only rules with zero
guard are repeated. For nonzero guards the last condition says that the rules are pairwise
distinct. -/
theorem separated_iff {r : J → Rule I} :
    Separated r ↔ (∀ j, (r j).Reduced) ∧
      (Pairwise fun j t => Function.Commute (r j).T (r t).T) ∧
      ∀ j t, j ≠ t → r j = r t → (r j).d = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hred : ∀ j, (r j).Reduced := fun j i => by
      rcases h2 j j i with h | h <;> simp [h]
    refine ⟨hred, fun j t hjt => ?_, fun j t hjt h => ?_⟩
    · refine (commute_iff_of_reduced (hred j) (hred t)).1.2 (Or.inr ?_)
      rw [Set.eq_empty_iff_forall_notMem]
      intro i hi
      have h3 := h1 j t hjt i
      have h4 := h2 j t i
      have h5 := h2 t j i
      rcases mem_conflictSet.1 hi with h6 | h6 | h6 <;> tauto
    · ext i
      have h3 := h1 j t hjt i
      rw [← h] at h3
      exact h3.elim id id
  · rintro ⟨hred, hc, hrep⟩
    have key : ∀ j t, j ≠ t → ∀ i, (r j).d i = 0 ∨ i ∉ conflictSet (r j) (r t) :=
      fun j t hjt i => by
        rcases (commute_iff_of_reduced (hred j) (hred t)).1.1 (hc hjt) with h | h
        · exact Or.inl (by rw [hrep j t hjt h]; rfl)
        · exact Or.inr (by rw [h]; exact Set.notMem_empty i)
    simp only [mem_conflictSet] at key
    refine ⟨fun j t hjt i => ?_, fun j t i => ?_⟩
    · have := key j t hjt i
      tauto
    · by_cases hjt : j = t
      · subst hjt
        exact ((hred j).zero i).symm
      · have := key j t hjt i
        tauto

end D5.S0.Computability.GuardedRules.Commutation
