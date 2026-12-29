/- GID: D5/S0/Automata/CyclicBoundedCut
   generality: G
   mirror-B: D5/B/S0/Automata/CyclicBoundedCut
   mirror-E: none(waiver:exact-bounded-cut-and-subset-sum)
   anchors: []
   utility: none
   digest: Bounded-cut periodicity and exact mixed-orbit subset-sum recurrence. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Automata.CyclicBoundedCut

/-- A translation period of a natural-indexed cyclic extension. -/
def ShiftPeriod {α : Type} (f : ℕ → α) (p : ℕ) : Prop :=
  ∀ i, f (i + p) = f i

/-- Primitivity of the q-periodic extension, expressed without a least-period choice. -/
def PrimitiveAt {α : Type} (f : ℕ → α) (q : ℕ) : Prop :=
  ∀ p, 0 < p → p < q → ¬ ShiftPeriod f p

private theorem shift_period_mul {α : Type} {f : ℕ → α} {p : ℕ}
    (h : ShiftPeriod f p) (i k : ℕ) : f (i + p * k) = f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

/-- Agreement on one full period forces the same agreement everywhere. -/
theorem prefix_agreement_forces_period {α : Type} {f : ℕ → α} {p s : ℕ}
    (hp : 0 < p) (hper : ShiftPeriod f p)
    (hAgree : ∀ i < p, f (i + s) = f i) : ShiftPeriod f s := by
  intro n
  have hdecomp := Nat.mod_add_div n p
  have h₁ : n + s = n % p + s + p * (n / p) := by omega
  calc
    f (n + s) = f (n % p + s + p * (n / p)) := congrArg f h₁
    _ = f (n % p + s) := shift_period_mul hper _ _
    _ = f (n % p) := hAgree _ (Nat.mod_lt _ hp)
    _ = f (n % p + p * (n / p)) := (shift_period_mul hper _ _).symm
    _ = f n := congrArg f hdecomp

/-- The complementary shift is also a period of a cyclic extension. -/
theorem complementary_period {α : Type} {f : ℕ → α} {p q : ℕ}
    (hle : p ≤ q) (hp : ShiftPeriod f p) (hq : ShiftPeriod f q) :
    ShiftPeriod f (q - p) := by
  intro i
  calc
    f (i + (q - p)) = f (i + (q - p) + p) := (hp _).symm
    _ = f (i + q) := congrArg f (by omega)
    _ = f i := hq i

/-- The bounded-cut lemma: agreement on q-L consecutive positions, with L≤q/2,
    and a genuinely disagreeing shift force primitivity. The interval origin has
    been rotated to zero. -/
theorem bounded_cut_primitive {α : Type} {f : ℕ → α} {q L s : ℕ}
    (hq : ShiftPeriod f q) (hL : 2 * L ≤ q)
    (hAgree : ∀ i < q - L, f (i + s) = f i)
    (hNot : ¬ ShiftPeriod f s) : PrimitiveAt f q := by
  intro p hp hpq hper
  by_cases hsmall : p ≤ q - L
  · exact hNot (prefix_agreement_forces_period hp hper
      (fun i hi => hAgree i (lt_of_lt_of_le hi hsmall)))
  · have hcpos : 0 < q - p := by omega
    have hcle : q - p ≤ q - L := by omega
    exact hNot (prefix_agreement_forces_period hcpos
      (complementary_period (by omega) hper hq)
      (fun i hi => hAgree i (lt_of_lt_of_le hi hcle)))

/-- The exact cyclic table version uses the same `ZMod q → α` interface as
    `PeriodicReport`. No least-positive-period theorem is assumed. -/
theorem zmod_bounded_cut_primitive {α : Type} {q L : ℕ} [NeZero q]
    (A : ZMod q → α) (s : ZMod q) (hL : 2 * L ≤ q)
    (hAgree : ∀ i : ℕ, i < q - L → A ((i : ZMod q) + s) = A i)
    (hNot : ∃ x, A (x + s) ≠ A x) :
    ∀ z : ZMod q, (∀ a, A (a + z) = A a) → z = 0 := by
  let f : ℕ → α := fun i => A (i : ZMod q)
  have hq : ShiftPeriod f q := by
    intro i
    simp [f, Nat.cast_add]
  have ha : ∀ i < q - L, f (i + s.val) = f i := by
    intro i hi
    simpa [f, Nat.cast_add, ZMod.natCast_zmod_val] using hAgree i hi
  have hn : ¬ ShiftPeriod f s.val := by
    intro h
    obtain ⟨x, hx⟩ := hNot
    exact hx (by simpa [f, Nat.cast_add, ZMod.natCast_zmod_val] using h x.val)
  have hprim := bounded_cut_primitive hq hL ha hn
  intro z hz
  by_contra hne
  have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hne ((ZMod.val_eq_zero z).mp h))
  apply hprim z.val hpos (ZMod.val_lt z)
  intro i
  simpa [f, Nat.cast_add, ZMod.natCast_zmod_val] using hz (i : ZMod q)

/-- A subset choice for a list of path sizes; multiplicity is respected. -/
inductive PathPick : List ℕ → ℕ → Prop
  | nil : PathPick [] 0
  | skip {x n : ℕ} {xs : List ℕ} : PathPick xs n → PathPick (x :: xs) n
  | take {x n : ℕ} {xs : List ℕ} : PathPick xs n → PathPick (x :: xs) (n + x)

/-- Exact local subset-sum states, as a recursive set specification. -/
def orbitTotals : List ℕ → Set ℕ
  | [] => {0}
  | x :: xs => {n | n ∈ orbitTotals xs ∨ ∃ k ∈ orbitTotals xs, n = k + x}

/-- Local subset-sum recursion accepts exactly the literal subset choices. -/
theorem orbitTotals_iff_pick (xs : List ℕ) (n : ℕ) :
    n ∈ orbitTotals xs ↔ PathPick xs n := by
  induction xs generalizing n with
  | nil =>
    constructor
    · intro h
      have hn : n = 0 := h
      subst n
      exact PathPick.nil
    · intro h
      cases h
      rfl
  | cons x xs ih =>
    change (n ∈ orbitTotals xs ∨ ∃ k ∈ orbitTotals xs, n = k + x) ↔ _
    constructor
    · rintro (h | ⟨k, h, rfl⟩)
      · exact PathPick.skip ((ih _).mp h)
      · exact PathPick.take ((ih _).mp h)
    · intro h
      cases h with
      | skip h => exact Or.inl ((ih _).mpr h)
      | take h => exact Or.inr ⟨_, (ih _).mpr h, rfl⟩

/-- The empty subset is always locally reachable. -/
theorem zero_mem_orbitTotals (xs : List ℕ) : 0 ∈ orbitTotals xs := by
  apply (orbitTotals_iff_pick xs 0).mpr
  induction xs with
  | nil => exact PathPick.nil
  | cons x xs ih => exact PathPick.skip ih

/-- Selecting every path is always locally reachable. -/
theorem sum_mem_orbitTotals (xs : List ℕ) : xs.sum ∈ orbitTotals xs := by
  apply (orbitTotals_iff_pick xs xs.sum).mpr
  induction xs with
  | nil => exact PathPick.nil
  | cons x xs ih =>
    simpa [List.sum_cons, Nat.add_comm] using (PathPick.take (x := x) ih)

/-- Reachable local sums stay within the total orbit size. -/
theorem orbitTotals_le_sum {xs : List ℕ} {n : ℕ} (h : n ∈ orbitTotals xs) :
    n ≤ xs.sum := by
  have hp := (orbitTotals_iff_pick xs n).mp h
  clear h
  induction hp with
  | nil => simp
  | skip _ ih => simp [List.sum_cons]; omega
  | take _ ih => simp [List.sum_cons]; omega

/-- Reachability by selected path counts with a flag for at least one mixed orbit.
    Each list describes the positive path sizes of an original shift orbit. -/
def orbitReach : List (List ℕ) → ℕ → Bool → Prop
  | [], n, b => n = 0 ∧ b = false
  | xs :: xss, n, b => ∃ (u v : ℕ) (old : Bool), orbitReach xss u old ∧
      v ∈ orbitTotals xs ∧ n = u + v ∧
      (b = true ↔ old = true ∨ (v ≠ 0 ∧ v ≠ xs.sum))

/-- A literal sequence of path choices. The flag is true precisely if some
    orbit has a strict interior selected count (for positive path sizes). -/
def literalReach : List (List ℕ) → ℕ → Bool → Prop
  | [], n, b => n = 0 ∧ b = false
  | xs :: xss, n, b => ∃ (u v : ℕ) (old : Bool), literalReach xss u old ∧
      PathPick xs v ∧ n = u + v ∧
      (b = true ↔ old = true ∨ (v ≠ 0 ∧ v ≠ xs.sum))

/-- The recursive mixed-flag state is equivalent to actual path selection. -/
theorem orbitReach_iff_literalReach (xss : List (List ℕ)) (n : ℕ) (b : Bool) :
    orbitReach xss n b ↔ literalReach xss n b := by
  induction xss generalizing n b with
  | nil => rfl
  | cons xs xss ih =>
    change (∃ (u v : ℕ) (old : Bool), orbitReach xss u old ∧
      v ∈ orbitTotals xs ∧ n = u + v ∧
      (b = true ↔ old = true ∨ (v ≠ 0 ∧ v ≠ xs.sum))) ↔
      (∃ (u v : ℕ) (old : Bool), literalReach xss u old ∧
        PathPick xs v ∧ n = u + v ∧
        (b = true ↔ old = true ∨ (v ≠ 0 ∧ v ≠ xs.sum)))
    constructor
    · rintro ⟨u, v, old, hu, hv, hn, hf⟩
      exact ⟨u, v, old, (ih _ _).mp hu, (orbitTotals_iff_pick _ _).mp hv, hn, hf⟩
    · rintro ⟨u, v, old, hu, hv, hn, hf⟩
      exact ⟨u, v, old, (ih _ _).mpr hu, (orbitTotals_iff_pick _ _).mpr hv, hn, hf⟩

/-- Ordinary sumset, used in the global two-state recurrence. -/
def sumset (A B : Set ℕ) : Set ℕ :=
  {n | ∃ u ∈ A, ∃ v ∈ B, n = u + v}

def unmixed (xss : List (List ℕ)) : Set ℕ := {n | orbitReach xss n false}
def mixed (xss : List (List ℕ)) : Set ℕ := {n | orbitReach xss n true}
def endpoints (xs : List ℕ) : Set ℕ := {v | v = 0 ∨ v = xs.sum}
def interiorTotals (xs : List ℕ) : Set ℕ :=
  {v | v ∈ orbitTotals xs ∧ v ≠ 0 ∧ v ≠ xs.sum}

/-- Initial state: unmixed total zero, no mixed total. -/
theorem unmixed_nil : unmixed [] = {0} := by
  ext n
  change (n = 0 ∧ false = false) ↔ n = 0
  simp

theorem mixed_nil : mixed [] = ∅ := by
  ext n
  change (n = 0 ∧ true = false) ↔ False
  simp

/-- Add one orbit without introducing a mixed orbit. -/
theorem unmixed_cons (xs : List ℕ) (xss : List (List ℕ)) :
    unmixed (xs :: xss) = sumset (unmixed xss) (endpoints xs) := by
  ext n
  change (∃ (u v : ℕ) (old : Bool), orbitReach xss u old ∧ v ∈ orbitTotals xs ∧
    n = u + v ∧ (false = true ↔ old = true ∨ (v ≠ 0 ∧ v ≠ xs.sum))) ↔
    (∃ u, orbitReach xss u false ∧ ∃ v, (v = 0 ∨ v = xs.sum) ∧ n = u + v)
  constructor
  · rintro ⟨u, v, old, hu, hv, hn, hf⟩
    cases old with
    | true => cases (hf.mpr (Or.inl rfl))
    | false =>
      have he : v = 0 ∨ v = xs.sum := by
        by_cases h₀ : v = 0
        · exact Or.inl h₀
        by_cases hs : v = xs.sum
        · exact Or.inr hs
        cases (hf.mpr (Or.inr ⟨h₀, hs⟩))
      exact ⟨u, hu, v, he, hn⟩
  · rintro ⟨u, hu, v, he, hn⟩
    have hv : v ∈ orbitTotals xs := by
      rcases he with rfl | rfl
      · exact zero_mem_orbitTotals xs
      · exact sum_mem_orbitTotals xs
    refine ⟨u, v, false, hu, hv, hn, ?_⟩
    rcases he with rfl | rfl <;> simp

/-- Add one orbit: either a previous mixed flag persists, or a new interior
    local subset introduces the flag. This is the exact two-state sumset rule. -/
theorem mixed_cons (xs : List ℕ) (xss : List (List ℕ)) :
    mixed (xs :: xss) = sumset (mixed xss) (orbitTotals xs) ∪
      sumset (unmixed xss) (interiorTotals xs) := by
  ext n
  change (∃ (u v : ℕ) (old : Bool), orbitReach xss u old ∧ v ∈ orbitTotals xs ∧
    n = u + v ∧ (true = true ↔ old = true ∨ (v ≠ 0 ∧ v ≠ xs.sum))) ↔
    ((∃ u, orbitReach xss u true ∧ ∃ v, v ∈ orbitTotals xs ∧ n = u + v) ∨
     (∃ u, orbitReach xss u false ∧ ∃ v, (v ∈ orbitTotals xs ∧ v ≠ 0 ∧ v ≠ xs.sum) ∧ n = u + v))
  constructor
  · rintro ⟨u, v, old, hu, hv, hn, hf⟩
    cases old with
    | true => exact Or.inl ⟨u, hu, v, hv, hn⟩
    | false =>
      have hi : v ≠ 0 ∧ v ≠ xs.sum := by simpa using hf.mp rfl
      exact Or.inr ⟨u, hu, v, ⟨hv, hi⟩, hn⟩
  · rintro (⟨u, hu, v, hv, hn⟩ | ⟨u, hu, v, ⟨hv, h0, hs⟩, hn⟩)
    · exact ⟨u, v, true, hu, hv, hn, by simp⟩
    · exact ⟨u, v, false, hu, hv, hn, by simp [h0, hs]⟩

#print axioms prefix_agreement_forces_period
#print axioms complementary_period
#print axioms bounded_cut_primitive
#print axioms zmod_bounded_cut_primitive
#print axioms orbitTotals_iff_pick
#print axioms zero_mem_orbitTotals
#print axioms sum_mem_orbitTotals
#print axioms orbitTotals_le_sum
#print axioms orbitReach_iff_literalReach
#print axioms unmixed_nil
#print axioms mixed_nil
#print axioms unmixed_cons
#print axioms mixed_cons

end D5.S0.Automata.CyclicBoundedCut
