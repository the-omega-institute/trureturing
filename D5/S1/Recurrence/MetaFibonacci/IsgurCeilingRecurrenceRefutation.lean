/- GID: D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrenceRefutation
   generality: G
   mirror-B: D5/B/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrenceRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrenceRefutation.claim; result=D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrenceRefutation.isgur_ceiling_recurrence_refutation; claim=D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrenceRefutation.claim
   digest: A homogeneous nested recurrence generates a ceiling sequence of reduced slope 3/8. -/

import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# A nested recurrence with reduced ceiling slope three eighths

The four outer summands and sixteen positive initial values give a counterexample to
Isgur–Kuznetsov–Tanny, arXiv:1204.6714v1, Conjecture 3.3. Integer indices keep every
subtraction signed. The recursive conditions and uniqueness refer to positive indices.
-/

set_option autoImplicit false

namespace D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrenceRefutation

/-- An outer shift and the list of inner lags in one summand of (1.1). -/
abbrev Term := ℤ × List ℕ

/-- The outer index formed after reading the inner values. -/
def outerIndex (R : ℤ → ℤ) (n : ℤ) (term : Term) : ℤ :=
  n - term.1 - (term.2.map fun (lag : ℕ) => R (n - (lag : ℤ))).sum

/-- The right-hand side of (1.1), including its constant term. -/
def rhs (terms : List Term) (constant : ℤ) (R : ℤ → ℤ) (n : ℤ) : ℤ :=
  (terms.map fun term => R (outerIndex R n term)).sum + constant

/-- Every inner and outer lookup uses a positive index strictly below the current index. -/
def LegalAt (terms : List Term) (R : ℤ → ℤ) (n : ℤ) : Prop :=
  ∀ term ∈ terms, (∀ lag ∈ term.2, 0 < n - (lag : ℤ) ∧ n - (lag : ℤ) < n) ∧
    (0 < outerIndex R n term ∧ outerIndex R n term < n)

/-- The supplied initial values and all subsequent legal recursive steps. -/
structure Follows (terms : List Term) (constant : ℤ) (initial : List ℤ) (R : ℤ → ℤ) : Prop where
  seed : ∀ n : ℤ, 0 < n → n ≤ initial.length → R n = initial[(n - 1).toNat]?.getD 0
  legal : ∀ n : ℤ, (initial.length : ℤ) < n → LegalAt terms R n
  step : ∀ n : ℤ, (initial.length : ℤ) < n → R n = rhs terms constant R n

/-- Generation includes uniqueness on the domain of the source sequence. -/
def Generates (terms : List Term) (constant : ℤ) (initial : List ℤ) (R : ℤ → ℤ) : Prop :=
  Follows terms constant initial R ∧
    ∀ S : ℤ → ℤ, Follows terms constant initial S → ∀ n : ℤ, 0 < n → S n = R n

/-- Conjecture 3.3 with the positive rational slope written in lowest terms. -/
def claim : Prop :=
  ∀ r q : ℕ, 0 < r → 0 < q → r.Coprime q →
    ∀ (terms : List Term) (constant : ℤ) (initial : List ℤ),
      terms ≠ [] →
      (∀ term ∈ terms, term.2 ≠ [] ∧ ∀ lag ∈ term.2, 0 < lag) →
      (∀ value ∈ initial, 0 < value) →
      Generates terms constant initial (fun n : ℤ => ⌈(r : ℚ) * n / q⌉) →
      r = 1

/-- The four summands in the homogeneous counterexample. -/
def terms : List Term := [(0, [1, 2]), (4, [1, 2]), (2, [6, 7]), (6, [6, 7])]

/-- The sixteen seed values, listed from index one. -/
def initial : List ℤ := [1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6]

/-- An integer formula for the ceiling of three eighths of the index. -/
def ceiling (n : ℤ) : ℤ := (3 * n + 7) / 8

private theorem ceiling_eq (n : ℤ) : ceiling n = ⌈(3 : ℚ) * n / 8⌉ := by
  symm
  apply Int.ceil_eq_iff.mpr
  have hlo : 8 * (ceiling n - 1) < 3 * n := by unfold ceiling; omega
  have hhi : 3 * n ≤ 8 * ceiling n := by unfold ceiling; omega
  have hlo' : (8 : ℚ) * ((ceiling n : ℚ) - 1) < 3 * (n : ℚ) := by exact_mod_cast hlo
  have hhi' : 3 * (n : ℚ) ≤ 8 * (ceiling n : ℚ) := by exact_mod_cast hhi
  constructor <;> linarith

/-- The exact recurrence identity on all integer indices. -/
theorem ceiling_recurrence (n : ℤ) : ceiling n = rhs terms 0 ceiling n := by
  have lower : 0 ≤ n % 16 := Int.emod_nonneg _ (by decide)
  have upper : n % 16 < 16 := Int.emod_lt_of_pos _ (by decide)
  have residues (d : ℤ) (hd : d = n % 16) : n = 16 * (n / 16) + d := by omega
  simp only [rhs, terms, outerIndex, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  generalize h : n % 16 = d at lower upper
  have hn := residues d h.symm
  interval_cases d <;> simp only [ceiling] <;> omega

private theorem legal_calls {n : ℤ} (hn : 16 < n) : LegalAt terms ceiling n := by
  intro term hterm
  simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hterm
  rcases hterm with rfl | rfl | rfl | rfl
  all_goals
    constructor
    · intro lag hlag
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlag
      rcases hlag with rfl | rfl <;> omega
    · simp only [outerIndex, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, sub_zero, ceiling]
      by_cases hsmall : n < 20
      · interval_cases n <;> decide
      · omega

private theorem follows_initial : Follows terms 0 initial ceiling := by
  constructor
  · intro n hpos hle
    change n ≤ 16 at hle
    interval_cases n <;> decide
  · intro n hn
    exact legal_calls hn
  · intro n _
    exact ceiling_recurrence n

private theorem follows_unique {terms : List Term} {constant : ℤ} {initial : List ℤ}
    {R S : ℤ → ℤ} (hR : Follows terms constant initial R)
    (hS : Follows terms constant initial S) (n : ℤ) (hn : 0 < n) : R n = S n := by
  suffices all : ∀ m : ℕ, 0 < (m : ℤ) → R m = S m by
    simpa only [Int.toNat_of_nonneg (le_of_lt hn)] using
      (all n.toNat (by simpa only [Int.toNat_of_nonneg (le_of_lt hn)] using hn))
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hseed : (m : ℤ) ≤ initial.length
    · rw [hR.seed m hm hseed, hS.seed m hm hseed]
    have hnext := lt_of_not_ge hseed
    have previous (j : ℤ) (hj : 0 < j ∧ j < m) : R j = S j := by
      have hcast := Int.toNat_of_nonneg (le_of_lt hj.1)
      have hlt : j.toNat < m := by omega
      simpa only [hcast] using (ih j.toNat hlt (by omega))
    rw [hR.step m hnext, hS.step m hnext, rhs, rhs]
    congr 2
    apply List.map_congr_left
    intro term hterm
    obtain ⟨inner, outer⟩ := hR.legal m hnext term hterm
    have hagree : outerIndex R m term = outerIndex S m term := by
      unfold outerIndex
      congr 2
      apply List.map_congr_left
      intro lag hlag
      exact previous _ (inner lag hlag)
    rw [← hagree]
    exact previous _ outer

private theorem three_eighths_generation :
    Generates terms 0 initial (fun n : ℤ => ⌈(3 : ℚ) * n / 8⌉) := by
  have hceil : (fun n : ℤ => ⌈(3 : ℚ) * n / 8⌉) = ceiling := funext fun n =>
    (ceiling_eq n).symm
  rw [hceil]
  exact ⟨follows_initial, fun S hS n hn => follows_unique hS follows_initial n hn⟩

/-- A reduced-slope counterexample to Isgur–Kuznetsov–Tanny Conjecture 3.3. -/
theorem isgur_ceiling_recurrence_refutation : ¬ claim := by
  intro conjecture
  have h : (3 : ℕ) = 1 :=
    conjecture 3 8 (by decide) (by decide) (by decide) terms 0 initial (by decide)
      (by decide) (by decide) three_eighths_generation
  omega

end D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrenceRefutation
