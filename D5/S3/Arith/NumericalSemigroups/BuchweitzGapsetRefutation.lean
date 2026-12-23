/- GID: D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation
   generality: I
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Algebra.Group.Pointwise.Finset.Basic]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.claim; result=D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.result; claim=D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.claim
   digest: A numerical semigroup has Buchweitz set {2, 6} and a nonunimodal Buchweitz function. -/

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

/-!
# A noninterval Buchweitz set

Questions 4.1 and 4.2 of Eliahou, García-García, Marín-Aragón and Vigneron-Tenorio,
*The Buchweitz set of a numerical semigroup* (arXiv:2011.09187v2), ask about
intervality of the positive support and unimodality of the signed cardinality
function. A single gapset answers both questions.
-/

set_option autoImplicit false

namespace D5.S3.Arith.NumericalSemigroups.BuchweitzGapsetRefutation

open scoped Pointwise

/-- Buchweitz's signed excess. Pointwise `n • G` sums exactly `n` elements of `G`
with repetitions, as in `Finset.mem_nsmul`. -/
def beta (G : Finset ℕ) (n : ℕ) : ℤ :=
  ((n • G).card : ℤ) - (2 * (n : ℤ) - 1) * ((G.card : ℤ) - 1)

/-- The positive support of the Buchweitz function at indices at least two. -/
def buchweitzSet (G : Finset ℕ) : Set ℕ := {n | 2 ≤ n ∧ 0 < beta G n}

/-- Weak increase up to a peak and weak decrease afterwards, on positive indices. -/
def WeaklyUnimodal (f : ℕ → ℤ) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ MonotoneOn f (Set.Icc 1 p) ∧ AntitoneOn f (Set.Ici p)

/-- Question 4.1 for numerical-semigroup gapsets. -/
def intervalClaim : Prop :=
  ∀ (S : AddSubmonoid ℕ) (G : Finset ℕ), (G : Set ℕ) = (S : Set ℕ)ᶜ →
    (buchweitzSet G).OrdConnected

/-- Question 4.2 for numerical-semigroup gapsets. -/
def unimodalityClaim : Prop :=
  ∀ (S : AddSubmonoid ℕ) (G : Finset ℕ), (G : Set ℕ) = (S : Set ℕ)ᶜ →
    WeaklyUnimodal (beta G)

/-- At least one of the two universal assertions for gapsets holds. -/
def claim : Prop := intervalClaim ∨ unimodalityClaim

private def gapList : List ℕ := List.range' 1 86 ++ [102, 104, 106, 162, 163, 172, 173]

/-- The initial interval of gaps and the seven additional gaps. -/
def gaps : Finset ℕ := gapList.toFinset

private theorem mem_gaps {x : ℕ} :
    x ∈ gaps ↔ (1 ≤ x ∧ x ≤ 86) ∨
      x = 102 ∨ x = 104 ∨ x = 106 ∨ x = 162 ∨ x = 163 ∨ x = 172 ∨ x = 173 := by
  simp only [gaps, gapList, List.mem_toFinset, List.mem_append, List.mem_range'_1,
    List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The complement of the finite gapset is closed under addition because its
positive elements are at least 87 and all gaps are at most 173. -/
def semigroup : AddSubmonoid ℕ where
  carrier := (gaps : Set ℕ)ᶜ
  zero_mem' := by
    change 0 ∉ gaps
    simp [mem_gaps]
  add_mem' := by
    intro a b ha hb
    change a ∉ gaps at ha
    change b ∉ gaps at hb
    change a + b ∉ gaps
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using hb
    rcases eq_or_ne b 0 with rfl | hb0
    · simpa using ha
    simp only [mem_gaps] at ha hb ⊢
    omega

private theorem gaps_eq_complement : (gaps : Set ℕ) = (semigroup : Set ℕ)ᶜ :=
  (compl_compl (gaps : Set ℕ)).symm

/-- The minimum and maximum possible summands bound every repeated sum. -/
private theorem sumset_subset (n : ℕ) : n • gaps ⊆ Finset.Icc n (173 * n) := by
  induction n with
  | zero =>
    intro x hx
    rw [zero_nsmul, Finset.mem_zero] at hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  | succ n ih =>
    intro x hx
    rw [succ_nsmul] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    have hy' := Finset.mem_Icc.mp (ih hy)
    have hz' := mem_gaps.mp hz
    apply Finset.mem_Icc.mpr
    omega

/-- For each allowed summand, shift the old mask by that summand and take the union. -/
private def addMask (m : ℕ) (summands : List ℕ) : ℕ :=
  summands.foldr (fun y acc => (m <<< y) ||| acc) 0

private theorem testBit_addMask (m x : ℕ) (summands : List ℕ) :
    (addMask m summands).testBit x = true ↔
      ∃ y ∈ summands, y ≤ x ∧ m.testBit (x - y) = true := by
  induction summands with
  | nil => simp [addMask]
  | cons y ys ih =>
    change ((m <<< y) ||| addMask m ys).testBit x = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (⟨hle, hb⟩ | ⟨z, hz, hle, hb⟩)
      · exact ⟨y, Or.inl rfl, hle, hb⟩
      · exact ⟨z, Or.inr hz, hle, hb⟩
    · rintro ⟨z, rfl | hz, hle, hb⟩
      · exact Or.inl ⟨hle, hb⟩
      · exact Or.inr ⟨z, hz, hle, hb⟩

/-- Bit zero represents the empty sum. Each step adds exactly one gap. -/
private def sumsetMask : ℕ → ℕ
  | 0 => 1
  | n + 1 => addMask (sumsetMask n) gapList

private theorem testBit_sumsetMask (n x : ℕ) :
    (sumsetMask n).testBit x = true ↔ x ∈ n • gaps := by
  induction n generalizing x with
  | zero =>
    rw [sumsetMask, Nat.testBit_one_eq_true_iff_self_eq_zero, zero_nsmul, Finset.mem_zero]
  | succ n ih =>
    rw [sumsetMask, testBit_addMask, succ_nsmul, Finset.mem_add]
    simp only [ih, ← List.mem_toFinset (l := gapList)]
    change (∃ z ∈ gaps, z ≤ x ∧ x - z ∈ n • gaps) ↔
      ∃ y ∈ n • gaps, ∃ z ∈ gaps, y + z = x
    constructor
    · rintro ⟨z, hz, hzx, hy⟩
      exact ⟨x - z, hy, z, hz, by omega⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨z, hz, Nat.le_add_left z y, by simpa using hy⟩

private def maskCard (n : ℕ) : ℕ :=
  ((Finset.range (173 * n + 1)).filter fun x => (sumsetMask n).testBit x).card

private theorem sumset_card (n : ℕ) : (n • gaps).card = maskCard n := by
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, testBit_sumsetMask]
  exact ⟨fun hx => ⟨Nat.lt_succ_of_le (Finset.mem_Icc.mp (sumset_subset n hx)).2, hx⟩,
    And.right⟩

set_option maxRecDepth 1024 in
private theorem gaps_card : gaps.card = 93 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem small_sumset_cards :
    (2 • gaps).card = 279 ∧ (3 • gaps).card = 460 ∧ (4 • gaps).card = 643 ∧
      (5 • gaps).card = 828 ∧ (6 • gaps).card = 1015 ∧ (7 • gaps).card = 1193 := by
  simp only [sumset_card]
  decide +kernel

private theorem small_beta :
    beta gaps 2 = 3 ∧ beta gaps 3 = 0 ∧ beta gaps 4 = -1 ∧
      beta gaps 5 = 0 ∧ beta gaps 6 = 3 ∧ beta gaps 7 = -3 := by
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := small_sumset_cards
  simp only [beta, gaps_card, h2, h3, h4, h5, h6, h7]
  decide

private theorem beta_nonpos {n : ℕ} (hn : 8 ≤ n) : beta gaps n ≤ 0 := by
  have hc := Finset.card_le_card (sumset_subset n)
  rw [Nat.card_Icc] at hc
  have hcast : ((n • gaps).card : ℤ) ≤ 172 * (n : ℤ) + 1 := by omega
  rw [beta, gaps_card]
  omega

private theorem buchweitzSet_gaps : buchweitzSet gaps = {2, 6} := by
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := small_beta
  ext n
  change (2 ≤ n ∧ 0 < beta gaps n) ↔ n ∈ ({2, 6} : Set ℕ)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hpos⟩
    have hupper : n < 8 := by
      by_contra! h
      exact (not_lt_of_ge (beta_nonpos h)) hpos
    have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rintro (rfl | rfl) <;> omega

/-- The same gapset refutes both claims, with Buchweitz set `{2, 6}` and signed
excesses `3, 0, 3` at indices `2, 3, 6`. -/
theorem result : ¬ claim := by
  rintro (hinterval | hunimodal)
  · have h := hinterval semigroup gaps gaps_eq_complement
    rw [buchweitzSet_gaps] at h
    have h3 := h.out' (x := 2) (y := 6) (by simp) (by simp)
      (show 3 ∈ Set.Icc (2 : ℕ) 6 by decide)
    simp at h3
  · obtain ⟨p, _, hinc, hdec⟩ := hunimodal semigroup gaps gaps_eq_complement
    obtain ⟨h2, h3, _, _, h6, _⟩ := small_beta
    by_cases hp : 3 ≤ p
    · have h := hinc (a := 2) (b := 3) ⟨by decide, by omega⟩ ⟨by decide, hp⟩ (by decide)
      omega
    · have h := hdec (a := 3) (b := 6) (by show p ≤ 3; omega) (by show p ≤ 6; omega) (by decide)
      omega

end D5.S3.Arith.NumericalSemigroups.BuchweitzGapsetRefutation
