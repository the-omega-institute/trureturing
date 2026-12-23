/- GID: D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero
   generality: I
   mirror-B: D5/B/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A bounded integer recurrence characterizes universal zero reductions. -/

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.Ring
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

namespace HickersonKleber

/-- A full binary tree with one leaf for each input occurrence. -/
inductive Tree (α : Type)
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq

namespace Tree

def leaves : Tree α → Multiset α
  | leaf a => {a}
  | fork l r => l.leaves + r.leaves

def height : Tree α → ℕ
  | leaf _ => 0
  | fork l r => max l.height r.height + 1

private theorem card_pos (t : Tree α) : 0 < t.leaves.card := by
  induction t with
  | leaf => simp [leaves]
  | fork l r hl hr => simp [leaves]; omega

private theorem height_lt_card (t : Tree α) : t.height < t.leaves.card := by
  induction t with
  | leaf => simp [leaves, height]
  | fork l r hl hr => simp [leaves, height]; omega

private def map (f : α → β) : Tree α → Tree β
  | leaf a => leaf (f a)
  | fork l r => fork (l.map f) (r.map f)

@[simp] private theorem leaves_map (f : α → β) (t : Tree α) :
    (t.map f).leaves = t.leaves.map f := by
  induction t <;> simp_all [map, leaves]

def value (x : ℤ) : Tree ℤ → ℤ
  | leaf a => x + a
  | fork l r => |l.value x ^ 2 - r.value x ^ 2|

@[simp] private theorem value_map_shift (x y : ℤ) (t : Tree ℤ) :
    (t.map (y + ·)).value x = t.value (x + y) := by
  induction t <;> simp_all [map, value, add_assoc]

open Polynomial in
private noncomputable def signed : Tree ℤ → ℤ[X]
  | leaf a => X + C a
  | fork l r => l.signed ^ 2 - r.signed ^ 2

private theorem abs_value (t : Tree ℤ) (x : ℤ) : |t.value x| = |t.signed.eval x| := by
  induction t with
  | leaf a => simp [value, signed]
  | fork l r hl hr =>
    have sq (a b : ℤ) (h : |a| = |b|) : a ^ 2 = b ^ 2 := by
      rw [← sq_abs a, ← sq_abs b, h]
    simp [value, signed, abs_abs, sq _ _ hl, sq _ _ hr]

private theorem value_eq_zero_iff (t : Tree ℤ) (x : ℤ) :
    t.value x = 0 ↔ t.signed.eval x = 0 := by
  rw [← abs_eq_zero, abs_value, abs_eq_zero]

private def levelTrees [DecidableEq α] (s : Finset α) : ℕ → Finset (Tree α)
  | 0 => s.image leaf
  | n + 1 => s.image leaf ∪
      ((levelTrees s n).product (levelTrees s n)).image (fun p => fork p.1 p.2)

private theorem mem_levelTrees [DecidableEq α] (s : Finset α) (t : Tree α) (n : ℕ)
    (h : t.height ≤ n) (hs : ∀ a ∈ t.leaves, a ∈ s) : t ∈ levelTrees s n := by
  induction n generalizing t with
  | zero =>
    cases t with
    | leaf a => simp [levelTrees, hs a (by simp [leaves])]
    | fork l r => simp [height] at h
  | succ n ih =>
    cases t with
    | leaf a => simp [levelTrees, hs a (by simp [leaves])]
    | fork l r =>
      have hb : l.height ≤ n ∧ r.height ≤ n := by simpa [height, max_le_iff] using h
      apply Finset.mem_union.mpr
      right
      refine Finset.mem_image.mpr ⟨(l,r), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact ih l hb.1 fun a ha => hs a (by simp [leaves, ha])
      · exact ih r hb.2 fun a ha => hs a (by simp [leaves, ha])

/-- Hickerson and Kleber's finite-family argument for signed reduction polynomials. -/
private theorem all_shifts_iff_identity (A : Multiset ℤ) :
    (∀ x : ℤ, ∃ t : Tree ℤ, t.leaves = A ∧ t.value x = 0) ↔
    ∃ t : Tree ℤ, t.leaves = A ∧ t.signed = 0 := by
  classical
  constructor
  · intro h
    by_contra! hz
    let trees := levelTrees A.toFinset A.card
    let roots := trees.biUnion fun t => t.signed.roots.toFinset
    have hr (x : ℤ) : x ∈ roots := by
      obtain ⟨t, ht, hx⟩ := h x
      have hmem : t ∈ trees := mem_levelTrees _ _ _
        (by rw [← ht]; exact (height_lt_card t).le)
        (by simp [ht])
      exact Finset.mem_biUnion.mpr ⟨t, hmem, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (hz t ht)).mpr ((value_eq_zero_iff t x).mp hx))⟩
    exact Set.infinite_univ.not_finite (roots.finite_toSet.subset (fun x _ => hr x))
  · rintro ⟨t, ht, hz⟩ x
    exact ⟨t, ht, (value_eq_zero_iff t x).mpr (by simp [hz])⟩

end Tree
end HickersonKleber

namespace HickersonKleber

/-- A move consumes two occurrences, including when their values coincide. -/
inductive Step : Multiset ℤ → Multiset ℤ → Prop
  | combine (a b : ℤ) (rest : Multiset ℤ) :
      Step (a ::ₘ b ::ₘ rest) (|a ^ 2 - b ^ 2| ::ₘ rest)

abbrev Reduces := Relation.ReflTransGen Step

private theorem with_context {A B : Multiset ℤ} (h : Reduces A B) (C : Multiset ℤ) :
    Reduces (A + C) (B + C) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    apply ih.tail
    cases hstep with
    | combine a b rest =>
      simpa only [Multiset.cons_add] using Step.combine a b (rest + C)

private theorem reduces_tree_leaves (t : Tree ℤ) :
    Reduces t.leaves {t.value 0} := by
  induction t with
  | leaf a => simpa [Tree.leaves, Tree.value] using (Relation.ReflTransGen.refl : Reduces {a} {a})
  | fork l r hl hr =>
    have hright := with_context hr {l.value 0}
    rw [add_comm r.leaves, add_comm ({r.value 0} : Multiset ℤ)] at hright
    have hstep := Step.combine (l.value 0) (r.value 0) 0
    exact ((with_context hl r.leaves).trans hright).tail (by
      simpa [Tree.value, Multiset.singleton_add] using hstep)

private theorem step_forest {A B : Multiset ℤ} (h : Step A B)
    (F : Multiset (Tree ℤ)) (hF : F.map (Tree.value 0) = A) :
    ∃ G : Multiset (Tree ℤ), G.map (Tree.value 0) = B ∧
      G.bind Tree.leaves = F.bind Tree.leaves := by
  cases h with
  | combine a b rest =>
    obtain ⟨l, hl, hla, hkeep⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hF
    obtain ⟨r, hr, hrb, hrkeep⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hkeep
    refine ⟨Tree.fork l r ::ₘ (F.erase l).erase r, ?_, ?_⟩
    · simp [Tree.value, hla, hrb, hrkeep]
    · conv_rhs => rw [← Multiset.cons_erase hl, ← Multiset.cons_erase hr]
      simp [Tree.leaves, Multiset.cons_bind, add_assoc]

private theorem reduces_forest {A B : Multiset ℤ} (h : Reduces A B) :
    ∃ F : Multiset (Tree ℤ), F.map (Tree.value 0) = B ∧ F.bind Tree.leaves = A := by
  induction h with
  | refl =>
    refine ⟨A.map Tree.leaf, ?_, ?_⟩
    · simp [Multiset.map_map, Function.comp_def, Tree.value]
    · simp only [Multiset.bind_map, Tree.leaves]
      simpa using Multiset.bind_singleton A (id : ℤ → ℤ)
  | tail _ hs ih =>
    obtain ⟨F, hF, hA⟩ := ih
    obtain ⟨G, hG, hGl⟩ := step_forest hs F hF
    exact ⟨G, hG, hGl.trans hA⟩

/-- Sequential reduction and evaluation of a tree use exactly the same occurrences. -/
private theorem reduces_singleton_iff (A : Multiset ℤ) (x q : ℤ) :
    Reduces (A.map (x + ·)) {q} ↔
      ∃ t : Tree ℤ, t.leaves = A ∧ t.value x = q := by
  constructor
  · intro h
    obtain ⟨F, hF, hA⟩ := reduces_forest h
    obtain ⟨t, rfl, ht⟩ := Multiset.map_eq_singleton.mp hF
    rw [Multiset.singleton_bind] at hA
    refine ⟨t.map (-x + ·), ?_, ?_⟩
    · rw [Tree.leaves_map, hA, Multiset.map_map]
      simp [← add_assoc]
    · simpa using ht
  · rintro ⟨t, rfl, hq⟩
    have h := reduces_tree_leaves (t.map (x + ·))
    simpa [hq] using h

/-- The problem's universally zero reduction predicate, on signed translations. -/
private def Universal (A : Multiset ℤ) : Prop :=
  ∀ x : ℤ, Reduces (A.map (x + ·)) {0}

private theorem universal_iff_identity (A : Multiset ℤ) :
    Universal A ↔ ∃ t : Tree ℤ, t.leaves = A ∧ t.signed = 0 := by
  unfold Universal
  simp_rw [reduces_singleton_iff]
  exact Tree.all_shifts_iff_identity A

end HickersonKleber

namespace HickersonKleber.Tree

open Polynomial

private def leafCount : Tree α → ℕ → ℕ
  | leaf _, 0 => 1
  | fork _ _, 0 => 0
  | leaf _, _ + 1 => 0
  | fork l r, n + 1 => l.leafCount n + r.leafCount n

private theorem sq_modTwo (a : ZMod 2) : a ^ 2 = a := by
  revert a
  change ∀ a : Fin 2, a ^ 2 = a
  decide

private theorem coeff_sq_modTwo (p : (ZMod 2)[X]) (n : ℕ) :
    (p ^ 2).coeff n = if 2 ∣ n then p.coeff (n / 2) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have htwo : (2 : (ZMod 2)[X]) = 0 := by exact CharP.cast_eq_zero (ZMod 2)[X] 2
    have hsq : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
      rw [add_sq, show 2 * p * q = 0 by simp [htwo], add_zero]
    rw [hsq, coeff_add, hp, hq, coeff_add]
    split <;> simp_all
  | monomial m a =>
    rw [pow_two, monomial_mul_monomial, ← pow_two, sq_modTwo]
    simp only [coeff_monomial]
    by_cases h : 2 ∣ n
    · rw [ite_eq_left h]
      congr 1
      exact propext (by omega)
    · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- Modulo two, the coefficient at exponent (2^i) counts leaves at depth (i). -/
private theorem parity_coeff (t : Tree ℤ) (n : ℕ) :
    (t.signed.map (Int.castRingHom (ZMod 2))).coeff (2 ^ n) =
      (t.leafCount n : ZMod 2) := by
  induction t generalizing n with
  | leaf a =>
    rw [signed, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, coeff_add, coeff_C]
    cases n with
    | zero => simp [leafCount]
    | succ n =>
      have hn : 0 < (2 : ℕ)^n := by positivity
      have h1 : (2 : ℕ)^(n+1) ≠ 1 := by rw [pow_succ]; omega
      simp [leafCount, coeff_X, Ne.symm h1]
  | fork l r hl hr =>
    rw [signed, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_pow, coeff_sub,
      sub_eq_add_neg, ZMod.neg_eq_self_mod_two, coeff_sq_modTwo, coeff_sq_modTwo]
    cases n with
    | zero => simp [leafCount]
    | succ n =>
      simp [pow_succ, leafCount, ← hl, ← hr]

private theorem leafCount_even (t : Tree ℤ) (hz : t.signed = 0) (n : ℕ) :
    Even (t.leafCount n) := by
  rw [← ZMod.natCast_eq_zero_iff_even, ← parity_coeff, hz, Polynomial.map_zero, coeff_zero]

private def internalCount : Tree α → ℕ → ℕ
  | leaf _, _ => 0
  | fork _ _, 0 => 1
  | fork l r, n + 1 => l.internalCount n + r.internalCount n

private theorem level_balance (t : Tree α) (n : ℕ) :
    t.internalCount (n+1) + t.leafCount (n+1) = 2 * t.internalCount n := by
  induction t generalizing n with
  | leaf => simp [internalCount, leafCount]
  | fork l r hl hr =>
    cases n with
    | zero =>
      have root (t : Tree α) : t.internalCount 0 + t.leafCount 0 = 1 := by
        cases t <;> rfl
      simp only [internalCount, leafCount]
      have := root l
      have := root r
      omega
    | succ n =>
      simp only [internalCount, leafCount]
      have := hl n
      have := hr n
      omega

private theorem internal_pos (t : Tree α) (n : ℕ) (hn : n < t.height) :
    0 < t.internalCount n := by
  induction t generalizing n with
  | leaf => simp [height] at hn
  | fork l r hl hr =>
    cases n with
    | zero => simp [internalCount]
    | succ n =>
      simp only [height, Nat.add_lt_add_iff_right, lt_max_iff] at hn
      rcases hn with h | h
      · exact Nat.add_pos_left (hl n h) _
      · exact Nat.add_pos_right _ (hr n h)

private theorem sum_internal_lt_card (t : Tree α) (n : ℕ) :
    ∑ i ∈ Finset.range n, t.internalCount i < t.leaves.card := by
  induction t generalizing n with
  | leaf => simp [internalCount, leaves]
  | fork l r hl hr =>
    cases n with
    | zero => simpa using card_pos (fork l r)
    | succ n =>
      rw [Finset.sum_range_succ']
      simp [internalCount, leaves, Finset.sum_add_distrib]
      have := hl n
      have := hr n
      omega

private theorem sum_leaves (t : Tree α) (n : ℕ) (hn : t.height < n) :
    ∑ i ∈ Finset.range n, t.leafCount i = t.leaves.card := by
  induction t generalizing n with
  | leaf a =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Finset.sum_range_succ']
    simp [leafCount, leaves]
  | fork l r hl hr =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Finset.sum_range_succ']
    have hmax : max l.height r.height < n := by
      change max l.height r.height + 1 < n + 1 at hn
      omega
    obtain ⟨hl', hr'⟩ := max_lt_iff.mp hmax
    simp [leafCount, leaves, Finset.sum_add_distrib, hl _ hl', hr _ hr']

/-- Every identity tree has even cardinality and height at most half its cardinality. -/
private theorem identity_height (t : Tree ℤ) (hz : t.signed = 0) :
    Even t.leaves.card ∧ 2 * t.height ≤ t.leaves.card := by
  have hlevels := leafCount_even t hz
  have hinternal (n : ℕ) (hn : 0 < n) : Even (t.internalCount n) := by
    have hh := level_balance t (n-1)
    have he := hlevels n
    rw [show n - 1 + 1 = n by omega] at hh
    obtain ⟨k, hk⟩ := he
    exact ⟨t.internalCount (n-1) - k, by omega⟩
  have h0 : t.internalCount 0 = 1 := by
    cases t with
    | leaf a =>
      have := hlevels 0
      simp [leafCount] at this
    | fork => rfl
  have hsum (n : ℕ) (hn : n < t.height) :
      2*n+1 ≤ ∑ i ∈ Finset.range (n+1), t.internalCount i := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      obtain ⟨k, hk⟩ := hinternal (n+1) (by omega)
      have hp := internal_pos t (n+1) hn
      have hi := ih (by omega)
      omega
  refine ⟨?_, ?_⟩
  · rw [← sum_leaves t (t.height + 1) (by omega)]
    induction t.height + 1 with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; exact ih.add (hlevels n)
  cases hh : t.height with
  | zero => simp
  | succ h =>
    have hl : h < t.height := by omega
    have hs := hsum h hl
    have hc := sum_internal_lt_card t (h+1)
    omega

end HickersonKleber.Tree

namespace HickersonKleber

open Polynomial

private def Dominates (p bound : ℤ[X]) : Prop :=
  ∀ n, |p.coeff n| ≤ bound.coeff n

private theorem dominates_mul {p q P Q : ℤ[X]}
    (hp : Dominates p P) (hq : Dominates q Q) : Dominates (p * q) (P * Q) := by
  intro n
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hp i.1) (hq i.2) (abs_nonneg _) ((abs_nonneg _).trans (hp i.1))

private theorem dominates_add {p q P Q : ℤ[X]}
    (hp : Dominates p P) (hq : Dominates q Q) : Dominates (p + q) (P + Q) := by
  intro n
  rw [coeff_add, coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (hp n) (hq n))

private theorem dominates_sub {p q P Q : ℤ[X]}
    (hp : Dominates p P) (hq : Dominates q Q) : Dominates (p - q) (P + Q) := by
  simpa only [sub_eq_add_neg] using
    dominates_add hp (show Dominates (-q) Q from fun n => by simpa using hq n)

private theorem coeff_le_eval_one {p : ℤ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (n : ℕ) :
    p.coeff n ≤ p.eval 1 := by
  rw [eval_eq_sum_range' (n := max (n+1) (p.natDegree+1)) (by omega)]
  simp only [one_pow, mul_one]
  exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_range.mpr (by omega))

/-- A signed base-(x) polynomial with digits strictly between (-x) and (x)
cannot evaluate to zero unless every digit is zero. -/
private theorem eq_zero_of_eval_zero_of_coeff_lt {p : ℤ[X]} {x : ℤ} (hx : 0 < x)
    (hcoeff : ∀ n, |p.coeff n| < x) (heval : p.eval x = 0) : p = 0 := by
  induction hdeg : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases hd : d = 0
    · have hc := eq_C_of_natDegree_eq_zero (hdeg.trans hd)
      rw [hc, eval_C] at heval
      rw [hc, heval, C_0]
    · have hsplit := congrArg (eval x) (divX_mul_X_add p)
      rw [eval_add, eval_mul, eval_X, eval_C, heval] at hsplit
      have hconst : p.coeff 0 = 0 := by
        by_contra hne
        have hdvd : x ∣ p.coeff 0 := ⟨-p.divX.eval x, by linarith [hsplit]⟩
        exact (not_le_of_gt (hcoeff 0)) (Int.le_abs_of_dvd hne hdvd)
      have htail : p.divX.eval x = 0 := by
        rw [hconst, add_zero, mul_eq_zero] at hsplit
        exact hsplit.resolve_right hx.ne'
      have hz := ih p.divX.natDegree (by rw [natDegree_divX_eq_natDegree_tsub_one, hdeg]; omega)
        (p := p.divX) (fun n => by rw [coeff_divX]; exact hcoeff (n+1)) htail rfl
      rw [← divX_mul_X_add p, hz, hconst]
      simp

namespace Tree

private noncomputable def majorant : Tree ℤ → ℤ[X]
  | leaf a => X + C |a|
  | fork l r => l.majorant ^ 2 + r.majorant ^ 2

private theorem majorant_dominates (t : Tree ℤ) : Dominates t.signed t.majorant := by
  induction t with
  | leaf a =>
    intro n
    rw [signed, majorant, coeff_add, coeff_add, coeff_X, coeff_C, coeff_C]
    split_ifs <;> simp_all
  | fork l r hl hr =>
    simpa only [signed, majorant, pow_two] using
      dominates_sub (dominates_mul hl hl) (dominates_mul hr hr)

private theorem eval_majorant_nonneg (t : Tree ℤ) : 0 ≤ t.majorant.eval 1 := by
  induction t with
  | leaf a => simp [majorant]; positivity
  | fork l r => simp only [majorant, eval_add, eval_pow]; positivity

private theorem eval_majorant_bound (t : Tree ℤ) (R : ℤ) (hR : 1 ≤ R)
    (hb : ∀ a ∈ t.leaves, |a| + 1 ≤ R) :
    2 * t.majorant.eval 1 ≤ (2 * R) ^ (2 ^ t.height) := by
  induction t with
  | leaf a =>
    have h := hb a (by simp [leaves])
    simp only [height, majorant, eval_add, eval_X, eval_C, pow_zero, pow_one]
    omega
  | fork l r hl hr =>
    have hl' := hl (fun a ha => hb a (by simp [leaves, ha]))
    have hr' := hr (fun a ha => hb a (by simp [leaves, ha]))
    let m := max l.height r.height
    let C := (2 * R) ^ (2 ^ m)
    have hbase : 1 ≤ 2 * R := by omega
    have hml : (2 * R) ^ (2 ^ l.height) ≤ C :=
      pow_le_pow_right₀ hbase (pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) (le_max_left ..))
    have hmr : (2 * R) ^ (2 ^ r.height) ≤ C :=
      pow_le_pow_right₀ hbase (pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) (le_max_right ..))
    have hsl := pow_le_pow_left₀ (mul_nonneg (by decide : (0 : ℤ) ≤ 2) (eval_majorant_nonneg l)) (hl'.trans hml) 2
    have hsr := pow_le_pow_left₀ (mul_nonneg (by decide : (0 : ℤ) ≤ 2) (eval_majorant_nonneg r)) (hr'.trans hmr) 2
    change 2 * (fork l r).majorant.eval 1 ≤ (2 * R) ^ (2 ^ (m + 1))
    simp only [majorant, eval_add, eval_pow]
    rw [show (2 : ℕ) ^ (m + 1) = 2 ^ m * 2 by exact pow_succ _ _, pow_mul]
    change 2 * (l.majorant.eval 1 ^ 2 + r.majorant.eval 1 ^ 2) ≤ C ^ 2
    nlinarith

/-- The explicit test shift for radius bound (R) and height cap (H). -/
def cutoff (R : ℤ) (H : ℕ) : ℤ := 1 + (2 * R) ^ (2 ^ (H - 1))

/-- Bounded-height numerical zero at the cutoff forces a signed polynomial identity. -/
private theorem identity_of_value_cutoff (t : Tree ℤ) {R : ℤ} (hR : 1 ≤ R)
    {H : ℕ} (hh : t.height ≤ H) (hb : ∀ a ∈ t.leaves, |a| + 1 ≤ R)
    (hz : t.value (cutoff R H) = 0) : t.signed = 0 := by
  have hx : 0 < cutoff R H := by unfold cutoff; positivity
  cases t with
  | leaf a =>
    have h := hb a (by simp [leaves])
    have hpow : 2 * R ≤ (2 * R) ^ (2 ^ (H-1)) := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (by omega : 1 ≤ 2 * R) (show 1 ≤ (2 : ℕ) ^ (H-1) from by
          exact Nat.succ_le_of_lt (pow_pos (by decide) _))
    simp only [value, cutoff] at hz
    have := neg_abs_le a
    omega
  | fork l r =>
    let B := (2 * R) ^ (2 ^ (H-1))
    have hm : max l.height r.height ≤ H-1 := by simp only [height] at hh; omega
    have bound (s : Tree ℤ) (hs : s.height ≤ H-1)
        (hs' : ∀ a ∈ s.leaves, a ∈ (fork l r).leaves) :
        2 * s.majorant.eval 1 ≤ B :=
      (eval_majorant_bound s R hR (fun a ha => hb a (hs' a ha))).trans
        (pow_le_pow_right₀ (by omega) (pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) hs))
    have hl := bound l ((le_max_left ..).trans hm) fun a ha => by simp [leaves, ha]
    have hr := bound r ((le_max_right ..).trans hm) fun a ha => by simp [leaves, ha]
    have separate (p : ℤ[X]) (hp : Dominates p (l.majorant + r.majorant))
        (hv : p.eval (cutoff R H) = 0) : p = 0 := by
      refine eq_zero_of_eval_zero_of_coeff_lt hx (fun n => ?_) hv
      have h := (hp n).trans (coeff_le_eval_one (fun i => (abs_nonneg _).trans (hp i)) n)
      rw [eval_add] at h
      change |p.coeff n| < 1 + B
      omega
    have he := (value_eq_zero_iff (fork l r) _).mp hz
    rw [signed, eval_sub, eval_pow, eval_pow] at he
    have hs : (l.signed.eval (cutoff R H) - r.signed.eval (cutoff R H)) *
        (l.signed.eval (cutoff R H) + r.signed.eval (cutoff R H)) = 0 := by
      rw [mul_comm, ← sq_sub_sq]
      exact he
    rw [signed, sq_sub_sq]
    rcases mul_eq_zero.mp hs with h | h
    · rw [separate _ (dominates_sub (majorant_dominates l) (majorant_dominates r))
        (by rwa [eval_sub]), mul_zero]
    · rw [separate _ (dominates_add (majorant_dominates l) (majorant_dominates r))
        (by rwa [eval_add]), zero_mul]

end Tree
end HickersonKleber

namespace HickersonKleber

abbrev valueBound (T D : ℤ) (j : ℕ) : ℤ := (T + D) ^ (2 ^ j)

/-- Membership in the finite recurrence. The vector indexed by normalized offsets
is represented by a submultiset. The capacity check counts repeated occurrences. -/
def Table (capacity : Multiset ℤ) (T D : ℤ) : ℕ → ℤ → Multiset ℤ → Prop
  | 0, q, m =>
    m ≤ capacity ∧ 0 ≤ q ∧ q ≤ valueBound T D 0 ∧ ∃ b : ℤ, m = {b} ∧ q = T + b
  | j+1, q, m =>
    m ≤ capacity ∧ 0 ≤ q ∧ q ≤ valueBound T D (j+1) ∧
      (Table capacity T D j q m ∨
        (q = 0 ∧ ∃ u : ℤ, 0 ≤ u ∧ u ≤ valueBound T D j ∧
          ∃ m₁ m₂, m₁ + m₂ = m ∧
            Table capacity T D j u m₁ ∧ Table capacity T D j u m₂) ∨
        (0 < q ∧ ∃ d e : ℤ, 1 ≤ d ∧ d ≤ e ∧ e ≤ q ∧ d * e = q ∧ d % 2 = e % 2 ∧
          ∃ m₁ m₂, m₁ + m₂ = m ∧
            Table capacity T D j ((e+d)/2) m₁ ∧
            Table capacity T D j ((e-d)/2) m₂))

private theorem numeric_bounds (t : Tree ℤ) {T D : ℤ} (hbase : 1 ≤ T + D)
    (hb : ∀ b ∈ t.leaves, 0 ≤ T+b ∧ T+b ≤ T+D) {j : ℕ} (hj : t.height ≤ j) :
    0 ≤ t.value T ∧ t.value T ≤ valueBound T D j := by
  induction t generalizing j with
  | leaf b =>
    obtain ⟨h0, h1⟩ := hb b (by simp [Tree.leaves])
    refine ⟨h0, h1.trans ?_⟩
    simpa only [valueBound, pow_one] using
      pow_le_pow_right₀ hbase (Nat.succ_le_of_lt (pow_pos (by decide : (0 : ℕ) < 2) j))
  | fork l r hl hr =>
    have hj0 : j ≠ 0 := by
      change max l.height r.height + 1 ≤ j at hj
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hm : max l.height r.height ≤ j :=
      Nat.le_of_succ_le_succ hj
    obtain ⟨hl0, hl1⟩ := hl (fun b hb' => hb b (by simp [Tree.leaves, hb'])) ((le_max_left ..).trans hm)
    obtain ⟨hr0, hr1⟩ := hr (fun b hb' => hb b (by simp [Tree.leaves, hb'])) ((le_max_right ..).trans hm)
    have hlsq := pow_le_pow_left₀ hl0 hl1 2
    have hrsq := pow_le_pow_left₀ hr0 hr1 2
    refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      rw [show valueBound T D (j+1) = (valueBound T D j) ^ 2 by
        simp only [valueBound, pow_succ (2 : ℕ) j, pow_mul]]
    · linarith [sq_nonneg (l.value T)]
    · linarith [sq_nonneg (r.value T)]

private theorem divisor_outputs {d e q : ℤ} (hde : d ≤ e) (hd : 1 ≤ d)
    (hp : d % 2 = e % 2) (hq : d * e = q) :
    |((e+d)/2)^2 - ((e-d)/2)^2| = q := by
  have hplus : (e+d)/2 * 2 = e+d := by omega
  have hminus : (e-d)/2 * 2 = e-d := by omega
  have hsum : (e+d)/2 + (e-d)/2 = e := by omega
  have hdiff : (e+d)/2 - (e-d)/2 = d := by omega
  rw [sq_sub_sq, hsum, hdiff, mul_comm, hq, abs_of_nonneg]
  exact hq ▸ mul_nonneg (by omega) (by omega)

/-- The recurrence recognizes precisely the reductions within its height allowance. -/
private theorem table_iff_tree (A : Multiset ℤ) (T D : ℤ) (hT : 1 ≤ T + D)
    (hA : ∀ b ∈ A, 0 ≤ T+b ∧ T+b ≤ T+D) (j : ℕ) (q : ℤ) (m : Multiset ℤ) :
    Table A T D j q m ↔ m ≤ A ∧
      ∃ t : Tree ℤ, t.leaves = m ∧ t.height ≤ j ∧ t.value T = q := by
  induction j generalizing q m with
  | zero =>
    constructor
    · rintro ⟨hm, _, _, b, rfl, rfl⟩
      exact ⟨hm, Tree.leaf b, rfl, le_rfl, rfl⟩
    · rintro ⟨hm, t, htl, hh, hv⟩
      have hnum := numeric_bounds t hT (fun b hb => hA b (Multiset.mem_of_le hm (htl ▸ hb))) hh
      rw [hv] at hnum
      refine ⟨hm, hnum.1, hnum.2, ?_⟩
      cases t with
      | leaf b => exact ⟨b, htl.symm, hv.symm⟩
      | fork l r => simp [Tree.height] at hh
  | succ j ih =>
    constructor
    · rintro ⟨hm, _, _, h | h | h⟩
      · obtain ⟨_, t, ht, hh, hv⟩ := (ih _ _).mp h
        exact ⟨hm, t, ht, hh.trans (Nat.le_succ _), hv⟩
      · obtain ⟨rfl, u, _, _, m₁, m₂, hsum, h₁, h₂⟩ := h
        obtain ⟨_, l, hl, hlh, hlv⟩ := (ih _ _).mp h₁
        obtain ⟨_, r, hr, hrh, hrv⟩ := (ih _ _).mp h₂
        exact ⟨hm, Tree.fork l r, by simpa [Tree.leaves, hl, hr] using hsum,
          Nat.succ_le_succ (max_le hlh hrh), by simp [Tree.value, hlv, hrv]⟩
      · obtain ⟨_, d, e, hd, hde, _, hq, hp, m₁, m₂, hsum, h₁, h₂⟩ := h
        obtain ⟨_, l, hl, hlh, hlv⟩ := (ih _ _).mp h₁
        obtain ⟨_, r, hr, hrh, hrv⟩ := (ih _ _).mp h₂
        exact ⟨hm, Tree.fork l r, by simpa [Tree.leaves, hl, hr] using hsum,
          Nat.succ_le_succ (max_le hlh hrh),
          by simpa [Tree.value, hlv, hrv] using divisor_outputs hde hd hp hq⟩
    · rintro ⟨hm, t, rfl, hh, rfl⟩
      have hleaves b (hb : b ∈ t.leaves) := hA b (Multiset.mem_of_le hm hb)
      obtain ⟨h0, hB⟩ := numeric_bounds t hT hleaves hh
      refine ⟨hm, h0, hB, ?_⟩
      cases t with
      | leaf b => exact Or.inl ((ih _ _).mpr ⟨hm, Tree.leaf b, rfl, Nat.zero_le _, rfl⟩)
      | fork l r =>
        have hmax : max l.height r.height ≤ j := Nat.le_of_succ_le_succ hh
        have hleft := (le_max_left l.height r.height).trans hmax
        have hright := (le_max_right l.height r.height).trans hmax
        have hml : l.leaves ≤ A := (Multiset.le_add_right _ _).trans hm
        have hmr : r.leaves ≤ A := (Multiset.le_add_left _ _).trans hm
        obtain ⟨hl0, hlB⟩ := numeric_bounds l hT (fun b h => hA b (Multiset.mem_of_le hml h)) hleft
        obtain ⟨hr0, hrB⟩ := numeric_bounds r hT (fun b h => hA b (Multiset.mem_of_le hmr h)) hright
        have hl := (ih _ _).mpr ⟨hml, l, rfl, hleft, rfl⟩
        have hr := (ih _ _).mpr ⟨hmr, r, rfl, hright, rfl⟩
        have ordered (m₁ m₂ : Multiset ℤ) (u v : ℤ) (hv : 0 ≤ v) (hu : v < u)
            (ha : Table A T D j u m₁) (hb : Table A T D j v m₂) :
            ∃ d e : ℤ, 1 ≤ d ∧ d ≤ e ∧ e ≤ |u^2-v^2| ∧ d*e = |u^2-v^2| ∧
              d % 2 = e % 2 ∧ ∃ n₁ n₂, n₁+n₂ = m₁+m₂ ∧
                Table A T D j ((e+d)/2) n₁ ∧ Table A T D j ((e-d)/2) n₂ := by
          have hd : 1 ≤ u-v := by omega
          have he : 0 ≤ u+v := by omega
          have hq : (u-v)*(u+v) = |u^2-v^2| := by
            rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv hu.le 2)), sq_sub_sq, mul_comm]
          refine ⟨u-v, u+v, hd, by omega, ?_, hq, by omega, m₁, m₂, rfl, ?_, ?_⟩
          · rw [← hq]
            simpa using mul_le_mul_of_nonneg_right hd he
          · rwa [show (u+v+(u-v))/2 = u by omega]
          · rwa [show (u+v-(u-v))/2 = v by omega]
        right
        rcases lt_trichotomy (l.value T) (r.value T) with hlt | heq | hgt
        · have hp : 0 < |r.value T ^ 2 - l.value T ^ 2| := by
            exact abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt (pow_lt_pow_left₀ hlt hl0 (by decide))))
          right
          simp only [Tree.value, Tree.leaves]
          rw [abs_sub_comm, add_comm l.leaves r.leaves]
          exact ⟨hp, ordered _ _ _ _ hl0 hlt hr hl⟩
        · left
          exact ⟨by simp [Tree.value, heq], l.value T, hl0, hlB, l.leaves, r.leaves, rfl,
            hl, by simpa only [heq] using hr⟩
        · have hp : 0 < |l.value T ^ 2 - r.value T ^ 2| := by
            exact abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt (pow_lt_pow_left₀ hgt hr0 (by decide))))
          exact Or.inr ⟨hp, ordered _ _ _ _ hr0 hgt hl hr⟩

end HickersonKleber

namespace HickersonKleber

def minOffset (A : Multiset ℤ) (hne : A ≠ 0) : ℤ :=
  A.toFinset.min' (by simpa using hne)

def diameter (A : Multiset ℤ) (hne : A ≠ 0) : ℤ :=
  A.toFinset.max' (by simpa using hne) - minOffset A hne

def normalize (A : Multiset ℤ) (hne : A ≠ 0) : Multiset ℤ :=
  A.map (-minOffset A hne + ·)

private theorem offset_bounds (A : Multiset ℤ) (hne : A ≠ 0) :
    ∀ b ∈ normalize A hne, 0 ≤ b ∧ b ≤ diameter A hne := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
  have hm : a ∈ A.toFinset := Multiset.mem_toFinset.mpr ha
  have hmin : minOffset A hne ≤ a := Finset.min'_le _ _ hm
  have hmax := Finset.le_max' _ _ hm
  unfold diameter
  omega

private theorem diameter_nonneg (A : Multiset ℤ) (hne : A ≠ 0) :
    0 ≤ diameter A hne := by
  unfold diameter minOffset
  exact sub_nonneg.mpr (Finset.min'_le_max' _ _)

private theorem universal_map_shift (A : Multiset ℤ) (y : ℤ) :
    Universal (A.map (y + ·)) ↔ Universal A := by
  have hshift (x : ℤ) :
      (A.map (y + ·)).map (x + ·) = A.map ((x + y) + ·) := by
    rw [Multiset.map_map]
    simp [add_assoc]
  unfold Universal
  constructor
  · intro h x
    simpa only [hshift, sub_add_cancel] using h (x-y)
  · intro h x
    simpa only [hshift] using h (x+y)

/-- The set of attainable singleton values has minimum zero for every shift. -/
def AuthorUniversal (A : Multiset ℤ) : Prop :=
  ∀ x : ℤ, IsLeast {q : ℤ | Reduces (A.map (x + ·)) {q}} 0

private theorem author_iff_universal (A : Multiset ℤ) :
    AuthorUniversal A ↔ Universal A := by
  constructor
  · exact fun h x => (h x).1
  · intro h x
    refine ⟨h x, ?_⟩
    intro q hq
    have hred : Reduces (A.map (x + ·)) {q} := hq
    obtain ⟨t, ht, hv⟩ := (reduces_singleton_iff A x q).mp hred
    change 0 ≤ q
    rw [← hv]
    cases t with
    | fork l r => exact abs_nonneg _
    | leaf a =>
      obtain ⟨s, hs, hsv⟩ := (reduces_singleton_iff A x 0).mp (h x)
      cases s with
      | leaf b =>
        have hab : b = a := by
          have hleaf := hs.trans ht.symm
          simpa [Tree.leaves] using hleaf
        simpa [hab] using le_of_eq hsv.symm
      | fork l r =>
        have hc := congrArg Multiset.card (hs.trans ht.symm)
        have hl := Tree.card_pos l
        have hr := Tree.card_pos r
        simp only [Tree.leaves, Multiset.card_add, Multiset.card_singleton] at hc
        omega

/-- Hickerson–Kleber Open Problem 0. Both criteria retain the actual diameter,
the exact tested translate, and the half-cardinality height bound. -/
theorem result (A : Multiset ℤ) (hne : A ≠ 0) :
    let B := normalize A hne
    let D := diameter A hne
    let H := A.card / 2
    let T := Tree.cutoff (D+1) H
    (AuthorUniversal A ↔ Even A.card ∧
      ∃ t : Tree ℤ, t.leaves = B ∧ t.height ≤ H ∧ t.value T = 0) ∧
    (AuthorUniversal A ↔ Even A.card ∧ Table B T D H 0 B) := by
  dsimp only
  let B := normalize A hne
  let D := diameter A hne
  let H := A.card / 2
  let T := Tree.cutoff (D+1) H
  have hcard : B.card = A.card := by simp [B, normalize]
  have hd := diameter_nonneg A hne
  have hR : 1 ≤ D+1 := by change 0 ≤ D at hd; omega
  have hb := offset_bounds A hne
  have hba : ∀ b ∈ B, |b| + 1 ≤ D+1 := by
    intro b h
    obtain ⟨h₀, h₁⟩ := hb b h
    rw [abs_of_nonneg h₀]
    omega
  have hT : 1 ≤ T := by
    change 1 ≤ 1 + (2 * (D+1)) ^ (2 ^ (H-1))
    have : 0 ≤ (2 * (D+1)) ^ (2 ^ (H-1)) := by positivity
    omega
  have hu : AuthorUniversal A ↔ Universal B :=
    (author_iff_universal A).trans (universal_map_shift A (-minOffset A hne)).symm
  have test : AuthorUniversal A ↔ Even A.card ∧
      ∃ t : Tree ℤ, t.leaves = B ∧ t.height ≤ H ∧ t.value T = 0 := by
    rw [hu, universal_iff_identity]
    constructor
    · rintro ⟨t, ht, hz⟩
      obtain ⟨he, hh⟩ := t.identity_height hz
      rw [ht, hcard] at he hh
      exact ⟨he, t, ht, by change t.height ≤ A.card / 2; omega,
        (t.value_eq_zero_iff T).mpr (by simp [hz])⟩
    · rintro ⟨_, t, ht, hh, hz⟩
      exact ⟨t, ht, t.identity_of_value_cutoff hR hh (by rwa [ht]) hz⟩
  have table := table_iff_tree B T D (by change 0 ≤ D at hd; omega)
    (fun b h => by obtain ⟨h₀, h₁⟩ := hb b h; exact ⟨by omega, by omega⟩) H 0 B
  refine ⟨test, test.trans ?_⟩
  exact and_congr_right (fun _ => by simpa only [le_refl, true_and] using table.symm)

end HickersonKleber
