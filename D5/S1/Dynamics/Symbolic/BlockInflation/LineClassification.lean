/- GID: D5/S1/Dynamics/Symbolic/BlockInflation/LineClassification
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/BlockInflation/LineClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The scales of a binary rule on the line: all, the odd ones, the powers of one g, or 1. -/

import D5.S1.Dynamics.Symbolic.BlockInflation.CloseScaleRules
import D5.S1.Dynamics.Symbolic.BlockInflation.NestedExtrema
import D5.S1.Dynamics.Symbolic.LatticeGardenOfEden
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.GCD

/-!
# The scales of binary cellular automata

* `window_or_complement_of_multIndep`: a binary cellular automaton on the line that satisfies the
  scale law at two multiplicatively independent scales, for instance at 2 and 3, is constant, or a
  maximum or a minimum over a nonempty finite interval of shifts, or a shift followed by the
  complement. The last case requires both scales to be odd.
* `scaleSet_classification`: the scales are all positive integers exactly for the rules of the first
  list, and exactly the odd integers for the complemented shifts. For every other rule they are the
  powers of one integer `g ≥ 2`, or 1 alone.
* `axisRule_spec`: a cellular automaton on `ℤ^ι` induces a cellular automaton on the line along
  every axis. The induced rules inherit all scales, so the first theorem applies to them.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Dynamics.Symbolic.BlockInflation.LineClassification

open D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales
open D5.S1.Dynamics.Symbolic.BlockInflation.WallImages
open D5.S1.Dynamics.Symbolic.BlockInflation.CloseScaleRules
open D5.S1.Dynamics.Symbolic.BlockInflation.NestedExtrema
open D5.S1.Dynamics.Symbolic.LatticeGardenOfEden (localMap)

variable {ι : Type*}

open Classical in
/-- `F` is a cellular automaton: there are a finite set `S` of shifts and a function `φ` of the
values on it such that `F x v = φ (x (v + s))_(s ∈ S)` for all `x` and `v`. -/
def IsCellularAutomaton {V A : Type*} [AddCommGroup V] (F : (V → A) → V → A) : Prop :=
  ∃ (S : Finset V) (φ : (S → A) → A), F = localMap S φ

/-- The rule that `F` induces on configurations depending on the coordinate `i` only. -/
def axisRule (F : ((ι → ℤ) → Bool) → (ι → ℤ) → Bool) (i : ι) (x : ℤ → Bool) (n : ℤ) : Bool :=
  F (fun v => x (v i)) fun _ => n

private theorem scaleLaw_axisRule {F : ((ι → ℤ) → Bool) → (ι → ℤ) → Bool} {i : ι}
    (hax : ∀ x : ℤ → Bool, F (fun v => x (v i)) = fun v => axisRule F i x (v i)) {b : ℕ}
    (h : ScaleLaw F b) : ScaleLaw (axisRule F i) b := by
  intro x
  have h1 : ∀ (n : ℕ) (x : ℤ → Bool), F^[n] (fun v => x (v i)) =
      fun v => (axisRule F i)^[n] x (v i) := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hax, Function.iterate_succ_apply']
  funext n
  have h2 := congrFun (h fun v => x (v i)) fun _ => n
  rw [hax] at h2
  exact (congrFun (h1 b (inflate b x)) fun _ => n).symm.trans h2

/-! ### The scales of the rules in the list -/

variable {F : (ℤ → Bool) → ℤ → Bool}

/-- A single maximum or minimum satisfies the scale law at every scale. -/
private theorem scaleLaw_axisRule_nestedRule (q : Quantifier Unit) {b : ℕ} (hb : 1 ≤ b) :
    ScaleLaw (axisRule (nestedRule [q]) ()) b := by
  refine scaleLaw_axisRule (fun x => rfl) ?_
  rcases hb.lt_or_eq with hb | rfl
  · refine (scaleLaw_nestedRule_iff hb [q] (List.nodup_singleton _)).2 fun r hr => ?_
    by_cases h : q.lo < q.hi <;> simp [outsideFirstBlock, h] at hr
  · exact (one_mem (scaleSet _)).2

/-- Constants and maxima and minima over intervals satisfy the scale law at every scale. -/
private theorem scaleSet_of_window (h : IsWindowRule F) : (scaleSet F : Set ℕ) = {b | 1 ≤ b} := by
  refine Set.Subset.antisymm (fun b hb => hb.1) fun b hb => ⟨hb, ?_⟩
  rcases h with ⟨a, rfl⟩ | ⟨m, n, hmn, rfl | rfl⟩
  · intro x
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by have : 1 ≤ b := hb; omega⟩
    rw [Function.iterate_succ_apply']
    rfl
  · convert scaleLaw_axisRule_nestedRule ⟨(), true, m, n, hmn⟩ hb using 1
    funext x i
    exact (Finset.sup'_eq_sup (Finset.nonempty_Icc.2 hmn) fun j => x (i + j)).symm
  · convert scaleLaw_axisRule_nestedRule ⟨(), false, m, n, hmn⟩ hb using 1
    funext x i
    exact (Finset.inf'_eq_inf (Finset.nonempty_Icc.2 hmn) fun j => x (i + j)).symm

/-- The complement of a shift satisfies the scale law exactly at the odd scales. -/
private theorem scaleSet_of_complement (h : IsComplementShift F) :
    (scaleSet F : Set ℕ) = {b | Odd b} := by
  obtain ⟨p, rfl⟩ := h
  have hiter : ∀ (b : ℕ) (x : ℤ → Bool), (fun (x : ℤ → Bool) i => !(x (i + p)))^[b] x =
      fun i => not^[b] (x (i + b * p)) := by
    intro b x
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Function.iterate_succ_apply', ih]
      funext i
      rw [Function.iterate_succ_apply']
      change (!(not^[b] (x (i + p + b * p)))) = _
      rw [add_assoc, show p + b * p = ((b + 1 : ℕ) : ℤ) * p by push_cast; ring]
  ext b
  constructor
  · rintro ⟨-, hb⟩
    have h1 := congrFun (hb fun _ => true) 0
    rw [hiter] at h1
    change not^[b] true = !true at h1
    by_contra h2
    rw [Bool.involutive_not.iterate_even (Nat.not_odd_iff_even.1 h2)] at h1
    exact absurd h1 (by simp)
  · intro hb
    have hb' : Odd b := hb
    have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast hb'.pos.ne'
    refine ⟨hb'.pos, fun x => ?_⟩
    rw [hiter]
    funext i
    rw [Bool.involutive_not.iterate_odd hb']
    change (!(x ((i + b * p) / (b : ℤ)))) = !(x (i / (b : ℤ) + p))
    rw [Int.add_mul_ediv_left _ _ hb0]

/-! ### Two independent scales -/

private theorem exists_hasRadius (hF : IsCellularAutomaton F) : ∃ r, HasRadius r F := by
  obtain ⟨S, φ, rfl⟩ := hF
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ u ∈ S, u.natAbs ≤ R := ⟨∑ u ∈ S, u.natAbs, fun u hu =>
    Finset.single_le_sum (f := fun u : ℤ => u.natAbs) (fun _ _ => Nat.zero_le _) hu⟩
  refine ⟨R, fun x y i h => congrArg φ (funext fun u => ?_), fun p x => funext fun i =>
    congrArg φ (funext fun u => congrArg x ?_)⟩
  · have h1 := hR u u.2
    apply h <;> omega
  · ring

/-- **Two independent scales.** A binary cellular automaton on the line that satisfies the scale
law at two multiplicatively independent scales is constant, or a maximum or a minimum over a
nonempty finite interval of shifts, or a shift followed by the complement. In the last case both
scales are odd. -/
theorem window_or_complement_of_multIndep (hF : IsCellularAutomaton F) {α β : ℕ}
    (hα : α ∈ scaleSet F) (hβ : β ∈ scaleSet F) (hind : MultIndep α β) :
    IsWindowRule F ∨ IsComplementShift F ∧ Odd α ∧ Odd β := by
  obtain ⟨r, hr⟩ := exists_hasRadius hF
  have hα1 : α ≠ 1 := by
    rintro rfl
    exact absurd (hind 1 0 (by simp)).1 one_ne_zero
  have hβ1 : β ≠ 1 := by
    rintro rfl
    exact absurd (hind 0 1 (by simp)).2 one_ne_zero
  have hα0 := hα.1
  have hβ0 := hβ.1
  refine (window_or_complement hr
    fun K B h hh => exists_close_pair hα hβ (by omega) (by omega) hind hh K B).imp id
      fun h => ⟨h, ?_⟩
  have h1 := scaleSet_of_complement h
  exact ⟨h1.subset hα, h1.subset hβ⟩

/-! ### The four cases -/

private theorem multIndep_of_coprime {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : Nat.Coprime a b) :
    MultIndep a b := by
  intro m n hmn
  have h1 : Nat.Coprime (a ^ m) (b ^ n) := h.pow m n
  rw [← hmn, Nat.coprime_self] at h1
  have h2 : b ^ n = 1 := hmn ▸ h1
  constructor
  · by_contra hm
    exact absurd h1 (Nat.one_lt_pow hm (by omega)).ne'
  · by_contra hn
    exact absurd h2 (Nat.one_lt_pow hn (by omega)).ne'

private theorem powers_ne {g a b : ℕ} (hind : MultIndep a b) (ha : 2 ≤ a)
    (h1 : a ∈ Submonoid.powers g) (h2 : b ∈ Submonoid.powers g) : False := by
  obtain ⟨m, rfl⟩ := h1
  obtain ⟨n, rfl⟩ := h2
  have h := hind n m (by simp only [← pow_mul, Nat.mul_comm])
  simp only [h.2, pow_zero] at ha
  omega

/-- **Classification by the set of scales.** Let `F` be a binary cellular automaton on the line.
Its scales are all positive integers if and only if `F` is constant or a maximum or a minimum over
a nonempty finite interval of shifts. They are exactly the odd positive integers if and only if `F`
is a shift followed by the complement. In general exactly one of four cases holds: the scales are
all positive integers, or the odd ones, or the powers of one integer `g ≥ 2`, or 1 alone. -/
theorem scaleSet_classification (hF : IsCellularAutomaton F) :
    ((scaleSet F : Set ℕ) = {b | 1 ≤ b} ↔ IsWindowRule F) ∧
      ((scaleSet F : Set ℕ) = {b | Odd b} ↔ IsComplementShift F) ∧
      ∃! k : Fin 4, ![(scaleSet F : Set ℕ) = {b | 1 ≤ b}, (scaleSet F : Set ℕ) = {b | Odd b},
        ∃ g, 2 ≤ g ∧ scaleSet F = Submonoid.powers g, scaleSet F = ⊥] k := by
  have h23 : MultIndep 2 3 := multIndep_of_coprime le_rfl (by norm_num) (by norm_num)
  have h35 : MultIndep 3 5 := multIndep_of_coprime (by norm_num) (by norm_num) (by norm_num)
  have m1 : ∀ {b : ℕ}, (scaleSet F : Set ℕ) = {b | 1 ≤ b} → 1 ≤ b → b ∈ scaleSet F :=
    fun h hb => h.ge hb
  have m2 : ∀ {b : ℕ}, (scaleSet F : Set ℕ) = {b | Odd b} → Odd b → b ∈ scaleSet F :=
    fun h hb => h.ge hb
  -- the four sets are different
  have e01 : (scaleSet F : Set ℕ) = {b | 1 ≤ b} → ¬ (scaleSet F : Set ℕ) = {b | Odd b} :=
    fun h h' => absurd (h'.le (m1 h one_le_two)) (by decide : ¬ Odd 2)
  have e02 : (scaleSet F : Set ℕ) = {b | 1 ≤ b} → ∀ g, scaleSet F ≠ Submonoid.powers g :=
    fun h g hg => powers_ne h23 le_rfl (hg ▸ m1 h one_le_two) (hg ▸ m1 h (by norm_num))
  have e03 : (scaleSet F : Set ℕ) = {b | 1 ≤ b} → scaleSet F ≠ ⊥ := fun h h' =>
    absurd (Submonoid.mem_bot.1 (h' ▸ m1 h one_le_two)) (by norm_num)
  have e12 : (scaleSet F : Set ℕ) = {b | Odd b} → ∀ g, scaleSet F ≠ Submonoid.powers g :=
    fun h g hg => powers_ne h35 (by norm_num) (hg ▸ m2 h (by decide)) (hg ▸ m2 h (by decide))
  have e13 : (scaleSet F : Set ℕ) = {b | Odd b} → scaleSet F ≠ ⊥ := fun h h' =>
    absurd (Submonoid.mem_bot.1 (h' ▸ m2 h (by decide : Odd 3))) (by norm_num)
  have e23 : ∀ g, 2 ≤ g → scaleSet F = Submonoid.powers g → scaleSet F ≠ ⊥ := fun g hg h h' => by
    have h1 : g = 1 := Submonoid.mem_bot.1 (h'.symm.trans h ▸ Submonoid.mem_powers g)
    omega
  refine ⟨⟨fun h => ?_, scaleSet_of_window⟩, ⟨fun h => ?_, scaleSet_of_complement⟩, ?_⟩
  · refine (window_or_complement_of_multIndep hF (m1 h one_le_two) (m1 h (by norm_num))
      h23).resolve_right fun h1 => absurd h1.2.1 (by decide)
  · refine (window_or_complement_of_multIndep hF (m2 h (by decide)) (m2 h (by decide))
      h35).elim (fun h1 => absurd h (e01 (scaleSet_of_window h1))) fun h1 => h1.1
  have hex : (scaleSet F : Set ℕ) = {b | 1 ≤ b} ∨ (scaleSet F : Set ℕ) = {b | Odd b} ∨
      (∃ g, 2 ≤ g ∧ scaleSet F = Submonoid.powers g) ∨ scaleSet F = ⊥ := by
    rcases scaleSet_trichotomy F with h | h | ⟨a, ha, b, hb, -, -, hind⟩
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · rcases window_or_complement_of_multIndep hF ha hb hind with h | h
      · exact Or.inl (scaleSet_of_window h)
      · exact Or.inr (Or.inl (scaleSet_of_complement h.1))
  rcases hex with h | h | ⟨g, hg, h⟩ | h
  · refine ⟨0, h, fun k hk => ?_⟩
    fin_cases k
    · rfl
    · exact absurd hk (e01 h)
    · obtain ⟨g, -, hk⟩ := hk
      exact absurd hk (e02 h g)
    · exact absurd hk (e03 h)
  · refine ⟨1, h, fun k hk => ?_⟩
    fin_cases k
    · exact absurd h (e01 hk)
    · rfl
    · obtain ⟨g, -, hk⟩ := hk
      exact absurd hk (e12 h g)
    · exact absurd hk (e13 h)
  · refine ⟨2, ⟨g, hg, h⟩, fun k hk => ?_⟩
    fin_cases k
    · exact absurd h (e02 hk g)
    · exact absurd h (e12 hk g)
    · rfl
    · exact absurd hk (e23 g hg h)
  · refine ⟨3, h, fun k hk => ?_⟩
    fin_cases k
    · exact absurd h (e03 hk)
    · exact absurd h (e13 hk)
    · obtain ⟨g, hg, hk⟩ := hk
      exact absurd h (e23 g hg hk)
    · rfl

/-! ### The rules induced on the axes -/

/-- **Several dimensions.** Let `F` be a binary cellular automaton on `ℤ^ι`. It maps configurations
that depend on the coordinate `i` only to configurations of the same kind, and it acts on them by
the rule `axisRule F i`. This rule is a cellular automaton on the line and satisfies the scale law
at every scale of `F`. If `F` has two multiplicatively independent scales, then the induced rule is
constant, or a maximum or a minimum over a nonempty finite interval of shifts, or a shift followed
by the complement, and in the last case both scales are odd. -/
theorem axisRule_spec {F : ((ι → ℤ) → Bool) → (ι → ℤ) → Bool} (hF : IsCellularAutomaton F)
    (i : ι) : IsCellularAutomaton (axisRule F i) ∧
      (∀ x : ℤ → Bool, F (fun v => x (v i)) = fun v => axisRule F i x (v i)) ∧
      scaleSet F ≤ scaleSet (axisRule F i) ∧
      ∀ α ∈ scaleSet F, ∀ β ∈ scaleSet F, MultIndep α β →
        IsWindowRule (axisRule F i) ∨ IsComplementShift (axisRule F i) ∧ Odd α ∧ Odd β := by
  classical
  have hax : ∀ x : ℤ → Bool, F (fun v => x (v i)) = fun v => axisRule F i x (v i) := by
    obtain ⟨U, f, rfl⟩ := hF
    exact fun x => rfl
  have hca : IsCellularAutomaton (axisRule F i) := by
    obtain ⟨U, f, rfl⟩ := hF
    exact ⟨U.image fun u => u i, fun y => f fun u => y ⟨(u : ι → ℤ) i,
      Finset.mem_image_of_mem (fun u : ι → ℤ => u i) u.2⟩, rfl⟩
  have hle : scaleSet F ≤ scaleSet (axisRule F i) := fun b hb =>
    ⟨hb.1, scaleLaw_axisRule hax hb.2⟩
  exact ⟨hca, hax, hle, fun α hα β hβ hind =>
    window_or_complement_of_multIndep hca (hle hα) (hle hβ) hind⟩

end D5.S1.Dynamics.Symbolic.BlockInflation.LineClassification
