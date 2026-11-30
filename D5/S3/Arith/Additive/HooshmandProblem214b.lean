/- GID: D5/S3/Arith/Additive/HooshmandProblem214b
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/HooshmandProblem214b
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: One subset admits both a two-choice and an infinite maximal right subfactor run. -/

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Hooshmand’s Problem 2.14(b)

Two quadratic sheets yield a two-choice run and an infinite maximal run for the same subset.
-/

set_option autoImplicit false

namespace D5.S3.Arith.Additive.HooshmandProblem214b

open scoped Pointwise

/-- At each choice, every translate from an earlier choice is forbidden. -/
def Greedy {G : Type*} [Group G] {ι : Type*} [LT ι] (A : Set G) (f : ι → G) : Prop :=
  ∀ ⦃i j : ι⦄, i < j → f j ∉ (A⁻¹ * A) * {f i}

/-- Every group element belongs to the right translate from some choice. -/
def Covers {G : Type*} [Group G] {ι : Type*} (A : Set G) (f : ι → G) : Prop :=
  ∀ x : G, ∃ i : ι, x ∈ (A⁻¹ * A) * {f i}

/-- A finite run with least covering index N, hence N+1 choices. -/
def FiniteRSFA {G : Type*} [Group G] (A : Set G) (N : ℕ) (f : Fin (N + 1) → G) : Prop :=
  Greedy A f ∧ Covers A f ∧
    ∀ n : Fin (N + 1), n.val < N →
      ∃ x : G, ∀ i ≤ n, x ∉ (A⁻¹ * A) * {f i}

/-- A countably infinite run, with every finite prefix non-covering and total cover. -/
def InfiniteMaximalRSFA {G : Type*} [Group G] (A : Set G) (f : ℕ → G) : Prop :=
  Function.Injective f ∧ Greedy A f ∧ Covers A f ∧
    ∀ n : ℕ, ∃ x : G, ∀ i ≤ n, x ∉ (A⁻¹ * A) * {f i}

/-- A translated rational square realizes every difference when the displacement is nonzero.
At zero displacement it realizes only zero. -/
theorem exists_add_sq_sub_sq_eq_iff (d e : ℚ) :
    (∃ t : ℚ, (t + d) ^ 2 - t ^ 2 = e) ↔ d ≠ 0 ∨ e = 0 := by
  by_cases hd : d = 0
  · subst d
    simp [eq_comm]
  · refine ⟨fun _ => Or.inl hd, fun _ => ?_⟩
    let t := (e - d ^ 2) / (2 * d)
    have ht : t * (2 * d) = e - d ^ 2 :=
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hd)
    refine ⟨t, ?_⟩
    calc
      (t + d) ^ 2 - t ^ 2 = t * (2 * d) + d ^ 2 := by ring
      _ = e := by rw [ht, sub_add_cancel]

private abbrev AddG := ZMod 2 × ℚ × ℚ
private abbrev G := Multiplicative AddG

private def shift (t : ℚ) : ℚ := if t = 0 then 1 else t

private def sheet (e : ZMod 2) (t : ℚ) : AddG :=
  (e, t, t ^ 2 + if e = 0 then 0 else shift t)

private def sheets : Set AddG := {a | ∃ e t, sheet e t = a}

private def A : Set G := Multiplicative.toAdd ⁻¹' sheets

private def differences : Set AddG := {d | ∃ a ∈ sheets, ∃ b ∈ sheets, b - a = d}

/-- This identifies literal multiplicative right translates with the additive test. -/
private theorem translate_iff (x g : AddG) :
    Multiplicative.ofAdd x ∈ (A⁻¹ * A) * {Multiplicative.ofAdd g} ↔
      x - g ∈ differences := by
  simp only [Set.mem_mul, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩
    rw [Set.mem_inv] at ha
    refine ⟨(a⁻¹).toAdd, ha, b.toAdd, hb, ?_⟩
    change a.toAdd + b.toAdd + g = x at h
    change b.toAdd - (-a.toAdd) = x - g
    rw [sub_neg_eq_add, add_comm]
    exact eq_sub_of_add_eq h
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨_, ⟨(Multiplicative.ofAdd a)⁻¹, ?_, Multiplicative.ofAdd b, hb, rfl⟩, ?_⟩
    · rw [Set.mem_inv, inv_inv]
      exact ha
    · change -a + b + g = x
      rw [add_comm (-a) b, ← sub_eq_add_neg]
      exact eq_sub_iff_add_eq.mp h

private theorem parity (e : ZMod 2) : e = 0 ∨ e = 1 := by
  have h : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  exact h e

private theorem sheet_mem (e : ZMod 2) (t : ℚ) : sheet e t ∈ sheets := ⟨e, t, rfl⟩

private theorem shift_ne_zero (t : ℚ) : shift t ≠ 0 := by
  by_cases ht : t = 0 <;> simp [shift, ht]

private theorem zero_mem_differences : (0 : AddG) ∈ differences :=
  ⟨sheet 0 0, sheet_mem 0 0, sheet 0 0, sheet_mem 0 0, sub_self _⟩

private theorem even_fiber_iff (r : ℚ) :
    ((0, 0, r) : AddG) ∈ differences ↔ r = 0 := by
  constructor
  · rintro ⟨a, ⟨e, t, rfl⟩, b, ⟨f, s, rfl⟩, h⟩
    have he : f = e := sub_eq_zero.mp (congrArg Prod.fst h)
    have ht : s = t := sub_eq_zero.mp (congrArg (fun z : AddG => z.2.1) h)
    subst f
    subst s
    have hz := congrArg (fun z : AddG => z.2.2) (sub_self (sheet e t))
    exact (congrArg (fun z : AddG => z.2.2) h).symm.trans hz
  · rintro rfl
    exact zero_mem_differences

private theorem odd_fiber_iff (r : ℚ) :
    ((1, 0, r) : AddG) ∈ differences ↔ r ≠ 0 := by
  constructor
  · rintro ⟨a, ⟨e, t, rfl⟩, b, ⟨f, s, rfl⟩, h⟩
    have ht : s = t := sub_eq_zero.mp (congrArg (fun z : AddG => z.2.1) h)
    have he : f - e = 1 := congrArg Prod.fst h
    subst s
    have hr := congrArg (fun z : AddG => z.2.2) h
    rcases parity e with rfl | rfl <;> rcases parity f with rfl | rfl
    · exact (by decide : (0 : ZMod 2) - 0 ≠ 1) he |>.elim
    · have hr' : shift t = r := by
        simpa [sheet, show (1 : ZMod 2) ≠ 0 by decide] using hr
      exact hr' ▸ shift_ne_zero t
    · have hr' : -shift t = r := by
        simpa [sheet, show (1 : ZMod 2) ≠ 0 by decide] using hr
      exact hr' ▸ neg_ne_zero.mpr (shift_ne_zero t)
    · exact (by decide : (1 : ZMod 2) - 1 ≠ 1) he |>.elim
  · intro hr
    refine ⟨sheet 0 r, sheet_mem 0 r, sheet 1 r, sheet_mem 1 r, ?_⟩
    simp [sheet, shift, hr, show (1 : ZMod 2) ≠ 0 by decide]

private theorem even_nonzero_middle (x r : ℚ) (hx : x ≠ 0) :
    ((0, x, r) : AddG) ∈ differences := by
  obtain ⟨t, hq⟩ := (exists_add_sq_sub_sq_eq_iff x r).mpr (Or.inl hx)
  exact ⟨sheet 0 t, sheet_mem 0 t, sheet 0 (t + x), sheet_mem 0 (t + x), by simp [sheet, hq]⟩

private def flip : AddG := (1, 0, 0)

private theorem flip_not_mem_differences : flip ∉ differences := by
  intro h
  exact (odd_fiber_iff 0).mp h rfl

/-- The union of the translates by 0 and (1,0,0) is the whole group. -/
private theorem two_translates_cover (z : AddG) :
    z ∈ differences ∨ z - flip ∈ differences := by
  obtain ⟨e, x, r⟩ := z
  have h01 : (0 : ZMod 2) - 1 = 1 := by decide
  have lift_zero (h : ((0, x, r) : AddG) ∈ differences) :
      ((e, x, r) : AddG) ∈ differences ∨ ((e, x, r) : AddG) - flip ∈ differences := by
    rcases parity e with rfl | rfl
    · exact Or.inl h
    · exact Or.inr (by simpa [flip] using h)
  by_cases hx : x = 0
  · subst x
    by_cases hr : r = 0
    · subst r
      exact lift_zero zero_mem_differences
    · have h := (odd_fiber_iff r).mpr hr
      rcases parity e with rfl | rfl
      · exact Or.inr (by simpa [flip, h01] using h)
      · exact Or.inl h
  · exact lift_zero (even_nonzero_middle x r hx)

private def finiteChoice (i : Fin 2) : G :=
  if i = 0 then 1 else Multiplicative.ofAdd flip

private theorem finiteChoice_zero : finiteChoice 0 = 1 := by simp [finiteChoice]

private theorem finiteChoice_one : finiteChoice 1 = Multiplicative.ofAdd flip := by
  simp [finiteChoice, show (1 : Fin 2) ≠ 0 by decide]

private theorem finite_run : FiniteRSFA A 1 finiteChoice := by
  have greedy : Greedy A finiteChoice := by
    intro i j hij
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 1 := Fin.ext (by omega)
    subst i
    subst j
    rw [finiteChoice_zero, finiteChoice_one]
    change Multiplicative.ofAdd flip ∉ (A⁻¹ * A) * {Multiplicative.ofAdd 0}
    rw [translate_iff, sub_zero]
    exact flip_not_mem_differences
  refine ⟨greedy, ?_, ?_⟩
  · intro z
    rcases two_translates_cover z.toAdd with h | h
    · refine ⟨0, ?_⟩
      rw [finiteChoice_zero]
      exact (translate_iff z.toAdd 0).mpr (by simpa using h)
    · exact ⟨1, by rw [finiteChoice_one]; exact (translate_iff z.toAdd flip).mpr h⟩
  · intro n hn
    refine ⟨finiteChoice 1, ?_⟩
    intro i hi
    apply greedy
    change i.val ≤ n.val at hi
    change i.val < 1
    omega

private def ratAt (n : ℕ) : ℚ := (Denumerable.eqv ℚ).symm n

private def verticalChoice (n : ℕ) : G := Multiplicative.ofAdd ((0, 0, ratAt n) : AddG)

private theorem infinite_run : InfiniteMaximalRSFA A verticalChoice := by
  have injective : Function.Injective verticalChoice := by
    intro i j h
    exact (Denumerable.eqv ℚ).symm.injective (congrArg (fun z : G => z.toAdd.2.2) h)
  have greedy : Greedy A verticalChoice := by
    intro i j hij h
    have hm := (translate_iff _ _).mp h
    have he := (even_fiber_iff (ratAt j - ratAt i)).mp (by simpa using hm)
    have hij' : j = i := (Denumerable.eqv ℚ).symm.injective (sub_eq_zero.mp he)
    exact (Nat.ne_of_lt hij) hij'.symm
  refine ⟨injective, greedy, ?_, ?_⟩
  · intro g
    obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective g
    obtain ⟨e, x, r⟩ : AddG := z
    let y := (sheet e x).2.2
    obtain ⟨n, hn⟩ := (Denumerable.eqv ℚ).symm.surjective (r - y)
    refine ⟨n, (translate_iff _ _).mpr ?_⟩
    refine ⟨sheet 0 0, sheet_mem 0 0, sheet e x, sheet_mem e x, ?_⟩
    have hzero : sheet 0 0 = 0 := by simp [sheet]
    change sheet e x - sheet 0 0 = ((e, x, r) : AddG) - (0, 0, ratAt n)
    rw [hzero, sub_zero, show ratAt n = r - y from hn]
    change (e, x, y) = (e - 0, x - 0, r - (r - y))
    simp
  · intro n
    exact ⟨verticalChoice (n + 1), fun i hi => greedy (Nat.lt_succ_of_le hi)⟩

/-- One nonempty subset of a countably infinite group admits both a two-choice right subfactor
algorithm run and an infinite maximal run. -/
theorem result :
    ∃ (groupType : Type), Exists (fun [_groupInstance : Group groupType] =>
      Infinite groupType ∧ Countable groupType ∧
      ∃ S : Set groupType, S.Nonempty ∧
        (∃ f : Fin 2 → groupType, FiniteRSFA S 1 f) ∧
        (∃ f : ℕ → groupType, InfiniteMaximalRSFA S f)) := by
  refine ⟨G, inferInstance, ?_, ?_, A, ?_, ⟨finiteChoice, finite_run⟩,
    ⟨verticalChoice, infinite_run⟩⟩
  · exact Infinite.of_injective verticalChoice infinite_run.1
  · change Countable (Fin 2 × ℚ × ℚ)
    infer_instance
  · exact ⟨Multiplicative.ofAdd (sheet 0 0), sheet_mem 0 0⟩

end D5.S3.Arith.Additive.HooshmandProblem214b
