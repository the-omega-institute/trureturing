/- GID: D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence
   mirror-E: none(waiver:pure-structural-proof)
   anchors: [munoznuno2026exactstructure]
   utility: none
   digest: Recurrence classes for the synchronous Muñoz–Nuño automaton at p = 1. -/

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fintype

/-!
# Recurrence at the keep-on-disagreement edge

Muñoz–Nuño, arXiv:2611.39857v1, equations (1)–(2), Proposition 9, §9(ii), and Appendix A.2.
The ring has length `n + 1`. At `p = 1`, all local kernels use values from the same input
configuration. Closed communicating classes are defined by positive paths and positive exits.
-/

namespace MunozNuno

section Model

abbrev Site (n : ℕ) := Fin (n + 1)
abbrev Config (n : ℕ) := Site n → Bool

def next {n : ℕ} (i : Site n) : Site n := i + 1

def prev {n : ℕ} (i : Site n) : Site n := i - 1

@[simp] private theorem next_prev {n : ℕ} (i : Site n) : next (prev i) = i := by
  simp [next, prev]

@[simp] private theorem prev_next {n : ℕ} (i : Site n) : prev (next i) = i := by
  simp [next, prev]

private def nextEquiv (n : ℕ) : Equiv.Perm (Site n) :=
  ⟨next, prev, prev_next, next_prev⟩

@[simp] private theorem nextEquiv_apply (n : ℕ) (i : Site n) : nextEquiv n i = next i := rfl

@[simp] private theorem next_castSucc {n : ℕ} (i : Fin n) : next i.castSucc = i.succ := by
  apply Fin.ext
  simp [next]

@[simp] private theorem next_last (n : ℕ) : next (Fin.last n) = 0 := by
  apply Fin.ext
  simp [next]

@[simp] private theorem prev_zero (n : ℕ) : prev (0 : Site n) = Fin.last n := by
  rw [← next_last n, prev_next]

@[simp] private theorem prev_succ {n : ℕ} (i : Fin n) : prev i.succ = i.castSucc := by
  rw [← next_castSucc i, prev_next]

def kernel (r : ℝ) (left old right output : Bool) : ℝ :=
  if left = right then (if output = left then r else 1 - r)
  else (if output = old then 1 else 0)

def transition {n : ℕ} (r : ℝ) (x y : Config n) : ℝ :=
  ∏ i : Site n, kernel r (x (prev i)) (x i) (x (next i)) (y i)

def Edge {n : ℕ} (x y : Config n) : Prop :=
  ∀ i, x (prev i) ≠ x (next i) → y i = x i

private abbrev Reach {n : ℕ} := Relation.ReflTransGen (@Edge n)

def Frozen {n : ℕ} (x : Config n) : Prop :=
  ∀ i, x (prev i) ≠ x (next i)

def Absorbing {n : ℕ} (r : ℝ) (x : Config n) : Prop :=
  ∀ y, 0 < transition r x y → y = x

def consensus (n : ℕ) (b : Bool) : Config n := fun _ => b

private def flip {n : ℕ} (x : Config n) (s : Finset (Site n)) : Config n :=
  fun i => x i ^^ decide (i ∈ s)

private theorem edge_flip {n : ℕ} {x : Config n} {s : Finset (Site n)}
    (h : ∀ i ∈ s, x (prev i) = x (next i)) : Edge x (flip x s) := by
  intro i hi
  have hn : i ∉ s := fun hs => hi (h i hs)
  simp [flip, hn]

private theorem support_iff {n : ℕ} {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (x y : Config n) :
    0 < transition r x y ↔ Edge x y := by
  constructor
  · intro hp i hne
    by_contra he
    have hz : kernel r (x (prev i)) (x i) (x (next i)) (y i) = 0 := by
      simp [kernel, hne, he]
    exact (ne_of_gt hp) (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  · intro h
    apply Finset.prod_pos
    intro i _
    by_cases hi : x (prev i) = x (next i)
    · unfold kernel
      rw [ite_eq_left hi]
      split
      · exact hr₀
      · exact sub_pos.mpr hr₁
    · simp [kernel, hi, h i hi]

private theorem transition_row_sum {n : ℕ} (r : ℝ) (x : Config n) :
    (∑ y : Config n, transition r x y) = 1 := by
  unfold transition
  rw [← Fintype.prod_sum]
  have hk (i : Site n) :
      (∑ b : Bool, kernel r (x (prev i)) (x i) (x (next i)) b) = 1 := by
    rw [Fintype.sum_bool]
    generalize x (prev i) = a
    generalize x (next i) = c
    generalize x i = b
    cases a <;> cases b <;> cases c <;> simp [kernel, sub_add_cancel]
  simp_rw [hk]
  simp

private theorem transition_nonneg {n : ℕ} {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (x y : Config n) :
    0 ≤ transition r x y := by
  apply Finset.prod_nonneg
  intro i _
  unfold kernel
  split <;> split <;>
    first | exact hr₀ | exact sub_nonneg.mpr hr₁ | exact zero_le_one | exact le_rfl

private theorem absorbing_iff_frozen {n : ℕ} {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (x : Config n) :
    Absorbing r x ↔ Frozen x := by
  constructor
  · intro h i hi
    let y := flip x {i}
    have hxy : Edge x y := edge_flip (by simpa using hi)
    have he := congrFun (h y ((support_iff hr₀ hr₁ x y).mpr hxy)) i
    cases hb : x i <;> simp [y, flip, hb] at he
  · intro h y hy
    funext i
    exact (support_iff hr₀ hr₁ x y).mp hy i (h i)

private theorem edge_consensus {n : ℕ} (b : Bool) (x : Config n) : Edge (consensus n b) x := by
  simp [Edge, consensus]

private theorem reach_from_frozen {n : ℕ} {x y : Config n} (hx : Frozen x) (h : Reach x y) :
    y = x := by
  induction h with
  | refl => rfl
  | tail _ he ih =>
    subst_vars
    exact funext fun i => he i (hx i)

private theorem frozen_of_reach {n : ℕ} {x y : Config n} (hx : Frozen x) (h : Reach x y) :
    Frozen y := (reach_from_frozen hx h).symm ▸ hx

end Model

section Walls

private def wall {n : ℕ} (x : Config n) (i : Site n) : Bool := x i ^^ x (next i)

private def parity {L : ℕ} (i : Fin L) : Bool := decide (i.val % 2 = 1)

private def stagger {n : ℕ} (x : Config n) (i : Site n) : Bool := wall x i ^^ parity i

private def weight {L : ℕ} (z : Fin L → Bool) : ℕ := ∑ i, (z i).toNat

private def peel {n : ℕ} (s : Finset (Site n)) : Site n → Bool :=
  fun i => decide (i ∈ s) ^^ decide (next i ∈ s)

private theorem wall_eq_stagger {n : ℕ} (x : Config n) (i : Site n) :
    wall x i = (stagger x i ^^ parity i) := by
  unfold stagger
  cases wall x i <;> cases parity i <;> rfl

private theorem eligible_iff_wall {n : ℕ} (x : Config n) (i : Site n) :
    x (prev i) = x (next i) ↔ wall x (prev i) = wall x i := by
  simp only [wall, next_prev]
  cases x (prev i) <;> cases x i <;> cases x (next i) <;> decide

private theorem xor_exchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem stagger_flip {n : ℕ} (x : Config n) (s : Finset (Site n)) (i : Site n) :
    stagger (flip x s) i = (stagger x i ^^ peel s i) := by
  simp only [stagger, wall, flip, peel, xor_exchange (x i)]
  generalize (x i ^^ x (next i)) = a
  generalize (decide (i ∈ s) ^^ decide (next i ∈ s)) = b
  generalize parity i = c
  cases a <;> cases b <;> cases c <;> rfl

private theorem parity_adjacent {n : ℕ} (i : Fin n) :
    parity i.succ = !parity i.castSucc := by
  simp only [parity, Fin.val_succ, Fin.val_castSucc]
  have : (i.val + 1) % 2 = 1 ↔ ¬ i.val % 2 = 1 := by omega
  simp only [this, decide_not]

@[simp] private theorem parity_zero (n : ℕ) : parity (0 : Site n) = false := rfl

private theorem eligible_adjacent {n : ℕ} (x : Config n) (i : Fin n) :
    x (prev i.succ) = x (next i.succ) ↔
      stagger x i.castSucc ≠ stagger x i.succ := by
  rw [eligible_iff_wall, prev_succ]
  simp only [stagger, parity_adjacent]
  cases wall x i.castSucc <;> cases wall x i.succ <;> cases parity i.castSucc <;> decide

private theorem weight_parity_word (L : ℕ) : weight (parity : Fin L → Bool) = L / 2 := by
  induction L with
  | zero => simp [weight]
  | succ L ih =>
    rw [weight, Fin.sum_univ_castSucc]
    change weight (parity : Fin L → Bool) + (decide (L % 2 = 1)).toNat = (L + 1) / 2
    rw [ih]
    by_cases h : L % 2 = 1 <;> simp [h] <;> omega

private theorem xor_toNat_mod (a b : Bool) :
    (a ^^ b).toNat ≡ a.toNat + b.toNat [MOD 2] := by
  cases a <;> cases b <;> decide

private theorem wall_weight_even {n : ℕ} (x : Config n) : weight (wall x) ≡ 0 [MOD 2] := by
  have h := Nat.ModEq.sum (s := (Finset.univ : Finset (Site n)))
    (fun i _ => xor_toNat_mod (x i) (x (next i)))
  change weight (wall x) ≡ _ [MOD 2] at h
  rw [Finset.sum_add_distrib, show (∑ i : Site n, (x (next i)).toNat) = weight x from
    Equiv.sum_comp (nextEquiv n) (fun i => (x i).toNat)] at h
  exact h.trans (by change (weight x + weight x) % 2 = 0 % 2; omega)

private theorem stagger_weight_parity {n : ℕ} (x : Config n) :
    weight (stagger x) % 2 = ((n + 1) / 2) % 2 := by
  have h := Nat.ModEq.sum (s := (Finset.univ : Finset (Site n)))
    (fun i _ => xor_toNat_mod (wall x i) (parity i))
  change weight (stagger x) ≡ _ [MOD 2] at h
  rw [Finset.sum_add_distrib]
    at h
  have hp : weight (stagger x) ≡ weight (wall x) + weight (parity : Site n → Bool) [MOD 2] := h
  rw [weight_parity_word] at hp
  exact hp.trans (by simpa only [zero_add] using
    (wall_weight_even x).add (Nat.ModEq.refl ((n + 1) / 2)))

private theorem ones_card {L : ℕ} (z : Fin L → Bool) :
    (Finset.univ.filter (fun i => z i = true)).card = weight z := by
  rw [weight]
  calc
    _ = ∑ i : Fin L, (if z i = true then (1 : ℕ) else 0) := by simp
    _ = _ := Finset.sum_congr rfl (fun i _ => by cases z i <;> rfl)

private theorem weight_eq_zero {L : ℕ} (z : Fin L → Bool) : weight z = 0 ↔ ∀ i, z i = false := by
  rw [← ones_card, Finset.card_eq_zero]
  simp [Finset.ext_iff]

private theorem weight_eq_full {L : ℕ} (z : Fin L → Bool) : weight z = L ↔ ∀ i, z i = true := by
  rw [← ones_card]
  have hc : (Finset.univ : Finset (Fin L)).card = L := by simp
  constructor
  · intro h
    have e := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Finset.univ)
      (h.trans hc.symm).ge
    intro i
    have hi : i ∈ Finset.univ.filter (fun i => z i = true) := by rw [e]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · intro h
    simp [h]

private theorem const_of_adjacent {n : ℕ} {f : Site n → Bool}
    (h : ∀ i : Fin n, f i.castSucc = f i.succ) (i : Site n) : f i = f 0 := by
  induction i using Fin.induction
  case zero => rfl
  case succ i ih => exact (h i).symm.trans ih

private theorem eq_of_wall_eq {n : ℕ} {x y : Config n}
    (h : wall x = wall y) (h₀ : x 0 = y 0) : x = y := by
  funext i
  induction i using Fin.induction
  case zero => exact h₀
  case succ i ih =>
    have he := congrFun h i.castSucc
    simp only [wall, next_castSucc, ih] at he
    generalize y i.castSucc = b at he
    cases b <;> simpa using he

private theorem stagger_consensus {n : ℕ} (b : Bool) : stagger (consensus n b) = parity := by
  funext i
  cases b <;> simp [stagger, wall, consensus]

private theorem eq_consensus_of_stagger {n : ℕ} {x : Config n}
    (h : stagger x = parity) : x = consensus n (x 0) := by
  refine eq_of_wall_eq ?_ (show x 0 = consensus n (x 0) 0 from rfl)
  funext i
  rw [wall_eq_stagger x i, wall_eq_stagger (consensus n (x 0)) i, h, stagger_consensus]

end Walls

section Frozen

private theorem frozen_iff_constant_even {n : ℕ} (x : Config n) :
    Frozen x ↔ (n + 1) % 2 = 0 ∧ ∀ i, stagger x i = stagger x 0 := by
  constructor
  · intro hx
    have hconst := const_of_adjacent
      (fun i => Classical.not_not.mp (fun h => hx i.succ ((eligible_adjacent x i).mpr h)))
    refine ⟨?_, hconst⟩
    by_contra hn
    have hp : parity (Fin.last n) = false := by
      change decide (n % 2 = 1) = false
      exact decide_eq_false (by omega)
    apply hx 0
    apply (eligible_iff_wall x 0).mpr
    rw [prev_zero, wall_eq_stagger x (Fin.last n), wall_eq_stagger x 0,
      hconst, hp, parity_zero]
  · rintro ⟨hn, hc⟩ i hi
    induction i using Fin.cases with
    | zero =>
      have hp : parity (Fin.last n) = true := by
        change decide (n % 2 = 1) = true
        exact decide_eq_true (by omega)
      rw [eligible_iff_wall, prev_zero, wall_eq_stagger x (Fin.last n),
        wall_eq_stagger x 0, hc, hp, parity_zero] at hi
      generalize stagger x 0 = b at hi
      cases b <;> simp at hi
    | succ i =>
      exact ((eligible_adjacent x i).mp hi) ((hc _).trans (hc _).symm)

private theorem frozen_iff_extreme_even {n : ℕ} (x : Config n) :
    Frozen x ↔ (n + 1) % 2 = 0 ∧
      (weight (stagger x) = 0 ∨ weight (stagger x) = n + 1) := by
  rw [frozen_iff_constant_even, weight_eq_zero, weight_eq_full]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h
    cases hz : stagger x 0
    · exact Or.inl fun i => (h i).trans hz
    · exact Or.inr fun i => (h i).trans hz
  · rintro (h | h) i <;> exact (h i).trans (h 0).symm

private theorem four_dvd_of_frozen {n : ℕ} {x : Config n} (hx : Frozen x) : 4 ∣ n + 1 := by
  obtain ⟨he, h | h⟩ := (frozen_iff_extreme_even x).mp hx
  all_goals have hp := stagger_weight_parity x
  all_goals omega

/-- The phase-s rotation of the repeated word 0011. -/
def rotation (n : ℕ) (s : Fin 4) : Config n :=
  fun i => decide (2 ≤ (i.val + s.val) % 4)

private theorem stagger_rotation {n : ℕ} (hfour : 4 ∣ n + 1) (s : Fin 4) (i : Site n) :
    stagger (rotation n s) i = decide (s.val % 2 = 1) := by
  have hnext : ((next i).val + s.val) % 4 = (i.val + 1 + s.val) % 4 := by
    induction i using Fin.lastCases with
    | last =>
      rw [next_last]
      have hfour' : (n + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hfour
      simp only [Fin.val_zero, zero_add, Fin.val_last]
      omega
    | cast i =>
      rw [next_castSucc]
      rfl
  simp only [stagger, wall, rotation, parity, hnext]
  by_cases a : 2 ≤ (i.val + s.val) % 4 <;>
    by_cases b : 2 ≤ (i.val + 1 + s.val) % 4 <;>
    by_cases c : i.val % 2 = 1 <;>
    by_cases d : s.val % 2 = 1 <;>
    simp [a, b, c, d] <;> omega

private theorem rotation_zero (n : ℕ) (s : Fin 4) :
    rotation n s 0 = decide (2 ≤ s.val) := by
  simp [rotation, Nat.mod_eq_of_lt s.isLt]

private theorem rotation_frozen {n : ℕ} (hfour : 4 ∣ n + 1) (s : Fin 4) :
    Frozen (rotation n s) :=
  (frozen_iff_constant_even _).mpr ⟨by omega, fun i => by
    rw [stagger_rotation hfour, stagger_rotation hfour]⟩

private theorem frozen_iff_rotation {n : ℕ} (x : Config n) :
    Frozen x ↔ 4 ∣ n + 1 ∧ ∃ s : Fin 4, x = rotation n s := by
  constructor
  · intro hx
    have hf := four_dvd_of_frozen hx
    have hc := ((frozen_iff_constant_even x).mp hx).2
    have phase (a b : Bool) :
        ∃ s : Fin 4, a = decide (2 ≤ s.val) ∧ b = decide (s.val % 2 = 1) := by
      cases a <;> cases b
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨2, rfl, rfl⟩
      · exact ⟨3, rfl, rfl⟩
    obtain ⟨s, h₀, hs⟩ := phase (x 0) (stagger x 0)
    refine ⟨hf, s, eq_of_wall_eq ?_ (h₀.trans (rotation_zero n s).symm)⟩
    funext i
    rw [wall_eq_stagger x i, wall_eq_stagger (rotation n s) i,
      hc i, hs, stagger_rotation hf s i]
  · rintro ⟨hf, s, rfl⟩
    exact rotation_frozen hf s

private theorem rotation_injective {n : ℕ} (hfour : 4 ∣ n + 1) :
    Function.Injective (rotation n) := by
  intro s t hst
  have h₀ := congrFun hst 0
  rw [rotation_zero, rotation_zero] at h₀
  have hs := congrArg (fun x : Config n => stagger x 0) hst
  change stagger (rotation n s) 0 = stagger (rotation n t) 0 at hs
  rw [stagger_rotation hfour, stagger_rotation hfour] at hs
  have e₀ : (2 ≤ s.val) ↔ (2 ≤ t.val) := by
    simpa only [decide_eq_decide] using h₀
  have es : (s.val % 2 = 1) ↔ (t.val % 2 = 1) := by
    simpa only [decide_eq_decide] using hs
  apply Fin.ext
  have := s.isLt
  have := t.isLt
  omega

end Frozen

section Swaps

private theorem peel_single {n : ℕ} (a b j : Site n) (hab : next a = b) (hne : a ≠ b) :
    peel {b} j = decide (j ∈ ({a, b} : Finset (Site n))) := by
  have he : next j = b ↔ j = a := by
    rw [← hab]
    exact (nextEquiv n).injective.eq_iff
  simp only [peel, Finset.mem_singleton, Finset.mem_insert, he]
  by_cases ha : j = a
  · subst j; simp [hne]
  · by_cases hb : j = b
    · subst j; simp [hne.symm]
    · simp [ha, hb]

private theorem peel_double {n : ℕ} (a b c j : Site n)
    (hab : next a = b) (hbc : next b = c) (hne₁ : a ≠ b) (hne₂ : b ≠ c) (hne₃ : a ≠ c) :
    peel {b, c} j = decide (j ∈ ({a, c} : Finset (Site n))) := by
  have he₁ : next j = b ↔ j = a := by
    rw [← hab]
    exact (nextEquiv n).injective.eq_iff
  have he₂ : next j = c ↔ j = b := by
    rw [← hbc]
    exact (nextEquiv n).injective.eq_iff
  simp only [peel, Finset.mem_insert, Finset.mem_singleton, he₁, he₂]
  by_cases hb : j = b
  · subst j; simp [hne₁.symm, hne₂]
  · by_cases ha : j = a
    · subst j; simp [hne₁, hne₃]
    · by_cases hc : j = c
      · subst j; simp [hne₂.symm, hne₃.symm]
      · simp [ha, hb, hc]

private theorem xor_change_of_ne {a b : Bool} (h : a ≠ b) : (a ^^ true) = b := by
  cases a <;> cases b <;> simp_all

private theorem lift_adjacent_swap {n : ℕ} (x : Config n) (i : Fin n) :
    ∃ y, Reach x y ∧ stagger y = stagger x ∘ Equiv.swap i.castSucc i.succ := by
  have hn : i.castSucc ≠ i.succ := by
    intro e
    have := congrArg Fin.val e
    simp at this
  by_cases hb : stagger x i.castSucc = stagger x i.succ
  · refine ⟨x, .refl, ?_⟩
    funext j
    by_cases h₁ : j = i.castSucc
    · subst j; simpa using hb
    · by_cases h₂ : j = i.succ
      · subst j; simpa using hb.symm
      · simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · refine ⟨flip x {i.succ}, .single (edge_flip ?_), ?_⟩
    · simpa using (eligible_adjacent x i).mpr hb
    · funext j
      rw [stagger_flip, peel_single _ _ _ (next_castSucc i) hn]
      by_cases h₁ : j = i.castSucc
      · subst j
        simpa using xor_change_of_ne hb
      · by_cases h₂ : j = i.succ
        · subst j
          simpa using xor_change_of_ne (Ne.symm hb)
        · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

private theorem lift_permutation {n : ℕ} (σ : Equiv.Perm (Site n)) (x : Config n) :
    ∃ y, Reach x y ∧ stagger y = stagger x ∘ σ := by
  have hm : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top _
  revert x
  refine Submonoid.closure_induction (motive := fun (τ : Equiv.Perm (Site n)) _ =>
    ∀ x : Config n, ∃ y, Reach x y ∧ stagger y = stagger x ∘ τ) ?_ ?_ ?_ hm
  · rintro _ ⟨i, rfl⟩ x
    exact lift_adjacent_swap x i
  · exact fun x => ⟨x, .refl, rfl⟩
  · intro a b _ _ ha hb x
    obtain ⟨y, hxy, hy⟩ := ha x
    obtain ⟨z, hyz, hz⟩ := hb y
    refine ⟨z, hxy.trans hyz, ?_⟩
    rw [hz, hy]
    rfl

private theorem rearrange {n : ℕ} (x : Config n) (z : Site n → Bool)
    (h : weight (stagger x) = weight z) : ∃ y, Reach x y ∧ stagger y = z := by
  classical
  let u := Finset.univ.filter (fun i => z i = true)
  let v := Finset.univ.filter (fun i => stagger x i = true)
  have hc : u.card = v.card := by
    dsimp only [u, v]
    rw [ones_card, ones_card, h]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq u v hc
  obtain ⟨y, hxy, hy⟩ := lift_permutation σ x
  refine ⟨y, hxy, ?_⟩
  rw [hy]
  funext i
  have he : σ i ∈ v ↔ i ∈ u := by
    rw [← hσ, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  have hb : stagger x (σ i) = true ↔ z i = true := by simpa [u, v] using he
  change stagger x (σ i) = z i
  generalize stagger x (σ i) = a at hb ⊢
  generalize z i = b at hb ⊢
  cases a <;> cases b <;> simp_all

end Swaps

section Moves

/-- Extend a prescription of distinct one and zero positions to a word of weight k. -/
private theorem prescribed_word {L k : ℕ} (ones zeros : Finset (Fin L))
    (hd : Disjoint ones zeros) (hlo : ones.card ≤ k) (hhi : k + zeros.card ≤ L) :
    ∃ z : Fin L → Bool, weight z = k ∧
      (∀ i ∈ ones, z i = true) ∧ (∀ i ∈ zeros, z i = false) := by
  let rest := Finset.univ \ (ones ∪ zeros)
  have hr : rest.card = L - (ones.card + zeros.card) := by
    rw [show rest = _ from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_union_of_disjoint hd]
    simp
  obtain ⟨extra, hextra, hcard⟩ := Finset.exists_subset_card_eq
    (show k - ones.card ≤ rest.card by omega)
  have hextra' (i : Fin L) (hi : i ∈ extra) : i ∉ ones ∧ i ∉ zeros := by
    simpa [rest] using hextra hi
  have hdis : Disjoint ones extra := Finset.disjoint_left.mpr
    (fun i hi hie => (hextra' i hie).1 hi)
  let z : Fin L → Bool := fun i => decide (i ∈ ones ∪ extra)
  have hz : Finset.univ.filter (fun i => z i = true) = ones ∪ extra := by
    ext i
    simp [z]
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [← ones_card, hz, Finset.card_union_of_disjoint hdis, hcard]
    omega
  · intro i hi
    simp [z, hi]
  · intro i hi
    have ho : i ∉ ones := fun ho => Finset.disjoint_left.mp hd ho hi
    have he : i ∉ extra := fun he => (hextra' i he).2 hi
    simp [z, ho, he]

private theorem toggle_weight {L : ℕ} (z y : Fin L → Bool) (a c : Fin L)
    (hn : a ≠ c) (bit : Bool) (ha : z a = bit) (hc : z c = bit)
    (hy : ∀ i, y i = (z i ^^ decide (i ∈ ({a, c} : Finset (Fin L))))) :
    if bit then weight z = weight y + 2 else weight y = weight z + 2 := by
  let rest := ((Finset.univ : Finset (Fin L)).erase a).erase c
  have hsum : (∑ i ∈ rest, (y i).toNat) = ∑ i ∈ rest, (z i).toNat := by
    apply Finset.sum_congr rfl
    intro i hi
    have hneq := Finset.mem_erase.mp (show i ∈ (Finset.univ.erase a).erase c from hi)
    have hna := (Finset.mem_erase.mp hneq.2).1
    rw [hy i]
    simp [hna, hneq.1]
  have split_weight (f : Fin L → Bool) :
      weight f = (∑ i ∈ rest, (f i).toNat) + (f c).toNat + (f a).toNat := by
    rw [weight, ← Finset.sum_erase_add _ _ (Finset.mem_univ a),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hn.symm, Finset.mem_univ c⟩)]
  have hya : y a = !bit := by rw [hy, ha]; simp
  have hyc : y c = !bit := by rw [hy, hc]; simp
  rw [split_weight y, split_weight z, hsum, hya, hyc, ha, hc]
  cases bit <;> simp

private theorem weight_bounds {L : ℕ} (z : Fin L → Bool) : weight z ≤ L := by
  rw [← ones_card]
  simpa using Finset.card_le_card (Finset.filter_subset (fun i => z i = true) Finset.univ)

private theorem odd_boundary_move {n : ℕ} (hn : 3 ≤ n + 1) (hodd : (n + 1) % 2 = 1)
    (x : Config n) (bit : Bool)
    (hk : if bit then 2 ≤ weight (stagger x) else weight (stagger x) + 2 ≤ n + 1) :
    ∃ y, Reach x y ∧
      (if bit then weight (stagger x) = weight (stagger y) + 2
       else weight (stagger y) = weight (stagger x) + 2) := by
  let a : Site n := Fin.last n
  let c : Site n := 0
  have hnac : a ≠ c := by
    intro e
    have h := congrArg Fin.val e
    change n = 0 at h
    omega
  have hpair : ({a, c} : Finset (Site n)).card = 2 := by simp [hnac]
  have hword : ∃ z : Site n → Bool, weight z = weight (stagger x) ∧ z a = bit ∧ z c = bit := by
    cases bit
    · obtain ⟨z, hz, _, hzero⟩ := prescribed_word ∅ {a, c}
        (by simp) (by simp) (by simpa [hpair] using hk)
      exact ⟨z, hz, hzero a (by simp), hzero c (by simp)⟩
    · obtain ⟨z, hz, hone, _⟩ := prescribed_word {a, c} ∅
        (by simp) (by simpa [hpair] using hk) (by simpa using weight_bounds (stagger x))
      exact ⟨z, hz, hone a (by simp), hone c (by simp)⟩
  obtain ⟨z, hz, ha, hc⟩ := hword
  obtain ⟨u, hxu, hu⟩ := rearrange x z hz.symm
  let y := flip u {c}
  have hpa : parity a = false := by
    change decide (n % 2 = 1) = false
    exact decide_eq_false (by omega)
  have hpc : parity c = false := parity_zero n
  have hprev : prev c = a := prev_zero n
  have he : Edge u y := edge_flip (by
    intro i hi
    have he : i = c := Finset.mem_singleton.mp hi
    subst i
    rw [eligible_iff_wall, hprev, wall_eq_stagger u a, wall_eq_stagger u c, hu, ha, hc, hpa, hpc])
  refine ⟨y, hxu.tail he, ?_⟩
  have hw := toggle_weight (stagger u) (stagger y) a c hnac bit
    (by rwa [hu]) (by rwa [hu]) (by
      intro i
      rw [show y = flip u {c} from rfl, stagger_flip,
        peel_single a c i (next_last n) hnac])
  rwa [hu, hz] at hw

private theorem even_pair_move {n : ℕ} (hn : 3 ≤ n + 1) (x : Config n) (bit : Bool)
    (hk : if bit then 2 ≤ weight (stagger x) ∧ weight (stagger x) + 1 ≤ n + 1
          else 1 ≤ weight (stagger x) ∧ weight (stagger x) + 2 ≤ n + 1) :
    ∃ y, Reach x y ∧
      (if bit then weight (stagger x) = weight (stagger y) + 2
       else weight (stagger y) = weight (stagger x) + 2) := by
  let a : Site n := ⟨0, by omega⟩
  let b : Site n := ⟨1, by omega⟩
  let c : Site n := ⟨2, by omega⟩
  have hab : a ≠ b := by intro h; cases congrArg Fin.val h
  have hbc : b ≠ c := by intro h; cases congrArg Fin.val h
  have hac : a ≠ c := by intro h; cases congrArg Fin.val h
  have hnext₁ : next a = b := next_castSucc (⟨0, by omega⟩ : Fin n)
  have hnext₂ : next b = c := next_castSucc (⟨1, by omega⟩ : Fin n)
  have hpair : ({a, c} : Finset (Site n)).card = 2 := by simp [hac]
  have hd : Disjoint ({a, c} : Finset (Site n)) {b} := by simp [hab.symm, hbc]
  have hword : ∃ z : Site n → Bool, weight z = weight (stagger x) ∧
      z a = bit ∧ z b = !bit ∧ z c = bit := by
    cases bit
    · have hk' : 1 ≤ weight (stagger x) ∧ weight (stagger x) + 2 ≤ n + 1 := hk
      obtain ⟨z, hz, hone, hzero⟩ := prescribed_word {b} {a, c}
        hd.symm (by simpa using hk'.1) (by simpa [hpair] using hk'.2)
      exact ⟨z, hz, hzero a (by simp), hone b (by simp), hzero c (by simp)⟩
    · have hk' : 2 ≤ weight (stagger x) ∧ weight (stagger x) + 1 ≤ n + 1 := hk
      obtain ⟨z, hz, hone, hzero⟩ := prescribed_word {a, c} {b}
        hd (by simpa [hpair] using hk'.1) (by simpa using hk'.2)
      exact ⟨z, hz, hone a (by simp), hzero b (by simp), hone c (by simp)⟩
  obtain ⟨z, hz, ha, hb, hc⟩ := hword
  obtain ⟨u, hxu, hu⟩ := rearrange x z hz.symm
  let y := flip u {b, c}
  have hwa : wall u a = bit := by rw [wall_eq_stagger, hu, ha]; cases bit <;> rfl
  have hwb : wall u b = bit := by rw [wall_eq_stagger, hu, hb]; cases bit <;> rfl
  have hwc : wall u c = bit := by
    have hpc : parity c = false := by
      change decide ((2 : ℕ) % 2 = 1) = false
      decide
    rw [wall_eq_stagger, hu, hc, hpc]
    cases bit <;> rfl
  have hp₁ : prev b = a := by rw [← hnext₁, prev_next]
  have hp₂ : prev c = b := by rw [← hnext₂, prev_next]
  have he : Edge u y := edge_flip (by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [eligible_iff_wall]
    rcases hi with rfl | rfl
    · rw [hp₁, hwa, hwb]
    · rw [hp₂, hwb, hwc])
  refine ⟨y, hxu.tail he, ?_⟩
  have hw := toggle_weight (stagger u) (stagger y) a c hac bit
    (by rwa [hu]) (by rwa [hu]) (by
      intro i
      rw [show y = flip u {b, c} from rfl, stagger_flip,
        peel_double a b c i hnext₁ hnext₂ hab hbc hac])
  rwa [hu, hz] at hw

private def weightDistance (k m : ℕ) : ℕ := (k - m) + (m - k)

private theorem move_toward_target {n : ℕ} (hn : 3 ≤ n + 1) (x : Config n)
    (hx : ¬ Frozen x) (hne : weight (stagger x) ≠ (n + 1) / 2) :
    ∃ y, Reach x y ∧ ¬ Frozen y ∧
      weightDistance (weight (stagger y)) ((n + 1) / 2) <
        weightDistance (weight (stagger x)) ((n + 1) / 2) := by
  have hmod := stagger_weight_parity x
  have hbound := weight_bounds (stagger x)
  by_cases he : (n + 1) % 2 = 0
  · have h₀ : 0 < weight (stagger x) := by
      by_contra h
      exact hx ((frozen_iff_extreme_even x).mpr ⟨he, Or.inl (by omega)⟩)
    have hL : weight (stagger x) < n + 1 := by
      by_contra h
      exact hx ((frozen_iff_extreme_even x).mpr ⟨he, Or.inr (by omega)⟩)
    by_cases hlt : weight (stagger x) < (n + 1) / 2
    · obtain ⟨y, hxy, hw⟩ := even_pair_move hn x false (by
        change 1 ≤ weight (stagger x) ∧ weight (stagger x) + 2 ≤ n + 1
        omega)
      change weight (stagger y) = weight (stagger x) + 2 at hw
      refine ⟨y, hxy, ?_, ?_⟩
      · intro hy
        obtain ⟨_, h | h⟩ := (frozen_iff_extreme_even y).mp hy <;> omega
      · unfold weightDistance
        omega
    · obtain ⟨y, hxy, hw⟩ := even_pair_move hn x true (by
        change 2 ≤ weight (stagger x) ∧ weight (stagger x) + 1 ≤ n + 1
        omega)
      change weight (stagger x) = weight (stagger y) + 2 at hw
      refine ⟨y, hxy, ?_, ?_⟩
      · intro hy
        obtain ⟨_, h | h⟩ := (frozen_iff_extreme_even y).mp hy <;> omega
      · unfold weightDistance
        omega
  · have ho : (n + 1) % 2 = 1 := by omega
    have hnf (y : Config n) : ¬ Frozen y :=
      fun hy => he ((frozen_iff_constant_even y).mp hy).1
    by_cases hlt : weight (stagger x) < (n + 1) / 2
    · obtain ⟨y, hxy, hw⟩ := odd_boundary_move hn ho x false (by
        change weight (stagger x) + 2 ≤ n + 1
        omega)
      change weight (stagger y) = weight (stagger x) + 2 at hw
      refine ⟨y, hxy, hnf y, ?_⟩
      unfold weightDistance
      omega
    · obtain ⟨y, hxy, hw⟩ := odd_boundary_move hn ho x true (by
        change 2 ≤ weight (stagger x)
        omega)
      change weight (stagger x) = weight (stagger y) + 2 at hw
      refine ⟨y, hxy, hnf y, ?_⟩
      unfold weightDistance
      omega

private theorem nonfrozen_reaches_consensus {n : ℕ} (hn : 3 ≤ n + 1) (x : Config n)
    (hx : ¬ Frozen x) :
    ∃ b : Bool, Reach x (consensus n b) := by
  by_cases hw : weight (stagger x) = (n + 1) / 2
  · obtain ⟨y, hxy, hy⟩ := rearrange x parity (hw.trans (weight_parity_word (n + 1)).symm)
    exact ⟨y 0, eq_consensus_of_stagger hy ▸ hxy⟩
  · obtain ⟨y, hxy, hy, hd⟩ := move_toward_target hn x hx hw
    obtain ⟨b, hb⟩ := nonfrozen_reaches_consensus hn y hy
    exact ⟨b, hxy.trans hb⟩
termination_by weightDistance (weight (stagger x)) ((n + 1) / 2)

end Moves

section Recurrence

/-- Reachability in the positive support of the synchronous stochastic matrix. -/
abbrev PositiveReach {n : ℕ} (r : ℝ) :=
  Relation.ReflTransGen (fun x y : Config n => 0 < transition r x y)

private theorem positiveReach_iff {n : ℕ} {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (x y : Config n) :
    PositiveReach r x y ↔ Reach x y :=
  ⟨Relation.ReflTransGen.mono (fun a b => (support_iff hr₀ hr₁ a b).mp) x y,
   Relation.ReflTransGen.mono (fun a b => (support_iff hr₀ hr₁ a b).mpr) x y⟩

/-- The communicating class through x in the actual positive support. -/
def communicatingClass {n : ℕ} (r : ℝ) (x : Config n) : Set (Config n) :=
  { y | PositiveReach r x y ∧ PositiveReach r y x }

/-- A recurrent class is a communicating class closed under positive transitions. -/
def ClosedClass {n : ℕ} (r : ℝ) (C : Set (Config n)) : Prop :=
  (∃ x, C = communicatingClass r x) ∧
    ∀ x ∈ C, ∀ y, 0 < transition r x y → y ∈ C

/-- Finite-chain recurrence, expressed as membership in a closed communicating class. -/
private def Recurrent {n : ℕ} (r : ℝ) (x : Config n) : Prop :=
  ∃ C, ClosedClass r C ∧ x ∈ C

private theorem closed_under_paths {n : ℕ} {r : ℝ} {C : Set (Config n)}
    (hC : ClosedClass r C) {x y : Config n} (hx : x ∈ C) (h : PositiveReach r x y) :
    y ∈ C := by
  induction h with
  | refl => exact hx
  | tail _ hs ih => exact hC.2 _ ih _ hs

private theorem recurrent_iff_return_from_reachable {n : ℕ} {r : ℝ} (x : Config n) :
    Recurrent r x ↔ ∀ y, PositiveReach r x y → PositiveReach r y x := by
  constructor
  · rintro ⟨C, hC, hx⟩ y hxy
    have hy := closed_under_paths hC hx hxy
    obtain ⟨a, rfl⟩ := hC.1
    exact hy.2.trans hx.1
  · intro h
    refine ⟨communicatingClass r x, ⟨⟨x, rfl⟩, ?_⟩, ⟨.refl, .refl⟩⟩
    intro a ha b hab
    have hxb : PositiveReach r x b := ha.1.tail hab
    exact ⟨hxb, h b hxb⟩

private theorem nonfrozen_positive_reaches_consensus {n : ℕ} (hn : 3 ≤ n + 1)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (x : Config n) (hx : ¬ Frozen x) :
    ∃ b : Bool, PositiveReach r x (consensus n b) := by
  obtain ⟨b, hb⟩ := nonfrozen_reaches_consensus hn x hx
  exact ⟨b, (positiveReach_iff hr₀ hr₁ _ _).mpr hb⟩

private theorem positive_from_consensus {n : ℕ} {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (b : Bool) (x : Config n) : 0 < transition r (consensus n b) x :=
  (support_iff hr₀ hr₁ _ _).mpr (edge_consensus b x)

/-- Every nonfrozen configuration reaches either prescribed consensus state. -/
private theorem positive_reaches_consensus_iff {n : ℕ} (hn : 3 ≤ n + 1)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (x : Config n) (b : Bool) :
    PositiveReach r x (consensus n b) ↔ ¬ Frozen x := by
  constructor
  · intro h hx
    have hf := frozen_of_reach hx ((positiveReach_iff hr₀ hr₁ _ _).mp h)
    exact hf 0 rfl
  · intro hx
    obtain ⟨a, ha⟩ := nonfrozen_positive_reaches_consensus hn hr₀ hr₁ x hx
    exact ha.tail (positive_from_consensus hr₀ hr₁ a (consensus n b))

private theorem absorbing_iff_rotation {n : ℕ} {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (x : Config n) :
    Absorbing r x ↔ 4 ∣ n + 1 ∧ ∃! s : Fin 4, x = rotation n s := by
  rw [absorbing_iff_frozen hr₀ hr₁, frozen_iff_rotation]
  constructor
  · rintro ⟨hf, s, hs⟩
    exact ⟨hf, s, hs, fun t ht => rotation_injective hf (ht.symm.trans hs)⟩
  · rintro ⟨hf, s, hs, _⟩
    exact ⟨hf, s, hs⟩

private theorem frozen_class_eq {n : ℕ} {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    {x : Config n} (hx : Frozen x) : communicatingClass r x = {x} := by
  ext y
  change (PositiveReach r x y ∧ PositiveReach r y x) ↔ y = x
  constructor
  · exact fun h => reach_from_frozen hx ((positiveReach_iff hr₀ hr₁ x y).mp h.1)
  · rintro rfl
    exact ⟨.refl, .refl⟩

private theorem recurrent_iff_frozen_of_four_dvd {n : ℕ} (hn : 3 ≤ n + 1)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hf : 4 ∣ n + 1) (x : Config n) :
    Recurrent r x ↔ Frozen x := by
  rw [recurrent_iff_return_from_reachable]
  constructor
  · intro h
    by_contra hx
    obtain ⟨b, hb⟩ := nonfrozen_positive_reaches_consensus hn hr₀ hr₁ x hx
    have hxf := hb.tail (positive_from_consensus hr₀ hr₁ b (rotation n 0))
    have hfx := h (rotation n 0) hxf
    have hxe := reach_from_frozen (rotation_frozen hf 0)
      ((positiveReach_iff hr₀ hr₁ _ _).mp hfx)
    exact hx (hxe.symm ▸ rotation_frozen hf 0)
  · intro hx y hxy
    have h := reach_from_frozen hx ((positiveReach_iff hr₀ hr₁ x y).mp hxy)
    subst y
    exact .refl

private theorem closedClass_iff_singleton_rotation_of_four_dvd {n : ℕ} (hn : 3 ≤ n + 1)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hf : 4 ∣ n + 1) (C : Set (Config n)) :
    ClosedClass r C ↔ ∃! s : Fin 4, C = {rotation n s} := by
  constructor
  · intro hC
    obtain ⟨x, hCx⟩ := hC.1
    have hx : x ∈ C := hCx.symm ▸
      (show x ∈ communicatingClass r x from ⟨.refl, .refl⟩)
    have hfroz := (recurrent_iff_frozen_of_four_dvd hn hr₀ hr₁ hf x).mp ⟨C, hC, hx⟩
    obtain ⟨_, s, hs⟩ := (frozen_iff_rotation x).mp hfroz
    have hcs : C = {rotation n s} := by rw [hCx, frozen_class_eq hr₀ hr₁ hfroz, hs]
    refine ⟨s, hcs, fun t ht => rotation_injective hf ?_⟩
    have hm : rotation n t ∈ C := ht.symm ▸ Set.mem_singleton _
    rwa [hcs, Set.mem_singleton_iff] at hm
  · rintro ⟨s, rfl, _⟩
    have hfroz := rotation_frozen hf s
    refine ⟨⟨rotation n s, (frozen_class_eq hr₀ hr₁ hfroz).symm⟩, ?_⟩
    intro x hx y hy
    have h : x = rotation n s := hx
    subst x
    exact (absorbing_iff_frozen hr₀ hr₁ _).mpr hfroz y hy

private theorem irreducible_of_not_four_dvd {n : ℕ} (hn : 3 ≤ n + 1)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hf : ¬ 4 ∣ n + 1) (x y : Config n) :
    PositiveReach r x y := by
  obtain ⟨b, hb⟩ := nonfrozen_positive_reaches_consensus hn hr₀ hr₁ x
    (fun hx => hf (four_dvd_of_frozen hx))
  exact hb.tail (positive_from_consensus hr₀ hr₁ b y)

private theorem closedClass_iff_univ_of_not_four_dvd {n : ℕ} (hn : 3 ≤ n + 1)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hf : ¬ 4 ∣ n + 1) (C : Set (Config n)) :
    ClosedClass r C ↔ C = Set.univ := by
  have hc (x : Config n) : communicatingClass r x = Set.univ := by
    ext y
    simp [communicatingClass, irreducible_of_not_four_dvd hn hr₀ hr₁ hf]
  constructor
  · rintro ⟨⟨x, rfl⟩, _⟩
    exact hc x
  · rintro rfl
    exact ⟨⟨consensus n false, (hc _).symm⟩, fun _ _ _ _ => Set.mem_univ _⟩

end Recurrence

/-- The positive support and recurrence classification of the synchronous chain at `p = 1`.
For each `n + 1 ≥ 3` and `0 < r < 1`, the closed classes are the four absorbing rotations
of `0011` if four divides the ring length, and the whole space otherwise. -/
theorem all_ring_classification {n : ℕ} (hn : 3 ≤ n + 1)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    (∀ x y : Config n, 0 < transition r x y ↔ Edge x y) ∧
    (∀ x y : Config n, 0 ≤ transition r x y) ∧
    (∀ x : Config n, (∑ y : Config n, transition r x y) = 1) ∧
    (∀ (b : Bool) (x : Config n), 0 < transition r (consensus n b) x) ∧
    (∀ (x : Config n) (b : Bool), PositiveReach r x (consensus n b) ↔ ¬ Frozen x) ∧
    (∀ x : Config n, Absorbing r x ↔ 4 ∣ n + 1 ∧ ∃! s : Fin 4, x = rotation n s) ∧
    (4 ∣ n + 1 → ∀ C : Set (Config n), ClosedClass r C ↔ ∃! s : Fin 4, C = {rotation n s}) ∧
    (¬ 4 ∣ n + 1 → (∀ x y : Config n, PositiveReach r x y) ∧
      ∀ C : Set (Config n), ClosedClass r C ↔ C = Set.univ) :=
  ⟨support_iff hr₀ hr₁, transition_nonneg hr₀.le hr₁.le, transition_row_sum r,
    positive_from_consensus hr₀ hr₁, fun x b => positive_reaches_consensus_iff hn hr₀ hr₁ x b,
    absorbing_iff_rotation hr₀ hr₁, closedClass_iff_singleton_rotation_of_four_dvd hn hr₀ hr₁,
    fun hf => ⟨irreducible_of_not_four_dvd hn hr₀ hr₁ hf,
      closedClass_iff_univ_of_not_four_dvd hn hr₀ hr₁ hf⟩⟩

end MunozNuno
