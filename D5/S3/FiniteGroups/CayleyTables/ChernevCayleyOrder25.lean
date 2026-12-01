/- GID: D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.a_order25; instance=D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.checked; result=D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.a_order25
   digest: Check two-cell equality patterns and prove the exact minimum at order 25. -/

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.PGroup
import Mathlib.Logic.Equiv.Fintype

/-!
# The minimum identifying Cayley-table filling at order 25

A filling gives values on specified ordered pairs of shared row, column and
entry labels. A realization is a bijection from the labels to the whole group
that respects the specified products. The label of the identity is unrestricted.

The kernel checks the certificate list against the complete enumeration of
six-position equality patterns. Each certificate either realizes its pattern in
both models or forces two distinct equality classes to coincide. The transfer
lemma works at every prime square with prime at least five. At order 25, a
separate three-cell witness gives the exact minimum.
-/

namespace ChernevCayley

abbrev Label (n : ℕ) := Fin n
abbrev Cell (α : Type) := α × α × α

structure Filling (n : ℕ) where
  cells : Finset (Cell (Label n))
  functional : ∀ {i j k l}, (i, j, k) ∈ cells → (i, j, l) ∈ cells → k = l

/-- A bijection labels the whole group. There is no constraint on the label of the identity. -/
def Realizes {n : ℕ} (P : Filling n) (G : Type) [Group G] : Prop :=
  ∃ e : Label n ≃ G, ∀ c ∈ P.cells, e c.1 * e c.2.1 = e c.2.2

def Identifies {n : ℕ} (P : Filling n) : Prop :=
  (∃ (G : Type) (_ : Group G), Realizes P G) ∧
  ∀ (G H : Type) [Group G] [Group H], Realizes P G → Realizes P H → Nonempty (G ≃* H)

noncomputable def a (n : ℕ) : ℕ :=
  sInf {k | ∃ P : Filling n, Identifies P ∧ P.cells.card = k}

abbrev C25 := Multiplicative (ZMod 25)
abbrev C5Squared := Multiplicative (ZMod 5 × ZMod 5)

/-- The four distinct labels are written as their values in the cyclic realization. -/
def threeCells : Filling 25 where
  cells := {(1, 1, 2), (2, 2, 4), (4, 2, 6)}
  functional := by
    intro i j k l hk hl
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hk hl
    rcases hk with hk | hk | hk <;> rcases hl with hl | hl | hl <;>
      obtain ⟨rfl, rfl, rfl⟩ := hk <;> simp_all

private theorem threeCells_card : threeCells.cells.card = 3 := by decide

private theorem threeCells_realizes : Realizes threeCells C25 := by
  refine ⟨(ZMod.finEquiv 25).toEquiv.trans Multiplicative.ofAdd, ?_⟩
  intro c hc
  change c ∈ ({(1, 1, 2), (2, 2, 4), (4, 2, 6)} : Finset (Cell (Label 25))) at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl <;> decide

private theorem cyclic_of_realizes_threeCells (G : Type) [Group G]
    (h : Realizes threeCells G) : IsCyclic G := by
  obtain ⟨e, he⟩ := h
  have hb : e 1 ^ 2 = e 2 := by
    rw [pow_two]
    exact he (1, 1, 2) (by decide)
  have hc : e 2 ^ 2 = e 4 := by
    rw [pow_two]
    exact he (2, 2, 4) (by decide)
  have hd : e 4 * e 2 = e 6 := he (4, 2, 6) (by decide)
  have hne : e 6 ≠ e 1 := fun h => (by decide : (6 : Label 25) ≠ 1) (e.injective h)
  have hp : e 1 ^ 5 ≠ 1 := by
    intro h
    apply hne
    rw [← hd, ← hc, ← hb, ← pow_mul, ← pow_add]
    change e 1 ^ (5 + 1) = e 1
    rw [pow_succ, h, one_mul]
  have : Finite G := Finite.of_equiv _ e
  have hcard : Nat.card G = 25 := by simpa using (Nat.card_congr e).symm
  have hv : orderOf (e 1) ∣ 25 := by simpa only [hcard] using orderOf_dvd_natCard (e 1)
  have hdvd : ∀ d ∈ Nat.divisors 25, d = 1 ∨ d = 5 ∨ d = 25 := by decide
  have hv' := hdvd _ (Nat.mem_divisors.mpr ⟨hv, by decide⟩)
  rcases hv' with h1 | h5 | h25
  · exact False.elim (hp (orderOf_dvd_iff_pow_eq_one.mp (h1 ▸ one_dvd 5)))
  · exact False.elim (hp (h5 ▸ pow_orderOf_eq_one (e 1)))
  · exact isCyclic_of_orderOf_eq_card (e 1) (h25.trans hcard.symm)

private theorem threeCells_identifies : Identifies threeCells := by
  refine ⟨⟨C25, inferInstance, threeCells_realizes⟩, ?_⟩
  intro G H _ _ hG hH
  let : IsCyclic G := cyclic_of_realizes_threeCells G hG
  let : IsCyclic H := cyclic_of_realizes_threeCells H hH
  obtain ⟨eG, _⟩ := hG
  obtain ⟨eH, _⟩ := hH
  exact ⟨mulEquivOfCyclicCardEq (Nat.card_congr (eG.symm.trans eH))⟩

abbrev Slots (A : Type) := Fin 6 → A
abbrev Pattern := Slots (Fin 6)

def SamePattern {A B : Type} (x : Slots A) (y : Slots B) : Prop :=
  ∀ i j, x i = x j ↔ y i = y j

instance {A B : Type} [DecidableEq A] [DecidableEq B] (x : Slots A) (y : Slots B) :
    Decidable (SamePattern x y) :=
  inferInstanceAs (Decidable (∀ i j, x i = x j ↔ y i = y j))

def Equations {A : Type} [Add A] (x : Slots A) : Prop :=
  x 0 + x 1 = x 2 ∧ x 3 + x 4 = x 5

instance {A : Type} [Add A] [DecidableEq A] (x : Slots A) : Decidable (Equations x) :=
  inferInstanceAs (Decidable (x 0 + x 1 = x 2 ∧ x 3 + x 4 = x 5))

private def earlier (i : Fin 6) : List (Fin 6) :=
  (List.ofFn (id : Fin 6 → Fin 6)).filter (· ≤ i)

/-- Every position points to the first position of its equality class. -/
def patterns : List Pattern :=
  let candidates : List Pattern := do
    let a ← earlier 0
    let b ← earlier 1
    let c ← earlier 2
    let d ← earlier 3
    let e ← earlier 4
    let f ← earlier 5
    pure ![a, b, c, d, e, f]
  candidates.filter (fun q => decide (∀ i, q (q i) = q i))

private theorem mem_patterns (q : Pattern) (hprev : ∀ i, q i ≤ i)
    (hidem : ∀ i, q (q i) = q i) : q ∈ patterns := by
  have hmem (i : Fin 6) : q i ∈ earlier i := by
    refine List.mem_filter.mpr ⟨?_, by simpa using hprev i⟩
    exact List.mem_ofFn.mpr ⟨q i, rfl⟩
  have hvec : ![q 0, q 1, q 2, q 3, q 4, q 5] = q := by
    funext i
    fin_cases i <;> rfl
  refine List.mem_filter.mpr ⟨?_, by simpa using hidem⟩
  refine List.mem_flatMap.mpr ⟨q 0, hmem 0, ?_⟩
  refine List.mem_flatMap.mpr ⟨q 1, hmem 1, ?_⟩
  refine List.mem_flatMap.mpr ⟨q 2, hmem 2, ?_⟩
  refine List.mem_flatMap.mpr ⟨q 3, hmem 3, ?_⟩
  refine List.mem_flatMap.mpr ⟨q 4, hmem 4, ?_⟩
  exact List.mem_flatMap.mpr ⟨q 5, hmem 5, by simp [hvec]⟩

/-- Completeness of the finite enumeration for tuples over any label set. -/
private theorem exists_pattern {A : Type} (x : Slots A) :
    ∃ q ∈ patterns, SamePattern q x := by
  classical
  let p (i : Fin 6) (k : ℕ) := ∃ j : Fin 6, j.val = k ∧ x j = x i
  have hex (i : Fin 6) : ∃ k, p i k := ⟨i.val, i, rfl, rfl⟩
  have hprev (i : Fin 6) : Nat.find (hex i) ≤ i.val :=
    Nat.find_min' (hex i) ⟨i, rfl, rfl⟩
  let q (i : Fin 6) : Fin 6 := ⟨Nat.find (hex i), (hprev i).trans_lt i.isLt⟩
  have hval (i : Fin 6) : x (q i) = x i := by
    obtain ⟨j, hj, hji⟩ := Nat.find_spec (hex i)
    exact (congrArg x (Fin.ext hj)).symm.trans hji
  have heq (i j : Fin 6) : q i = q j ↔ x i = x j := by
    constructor
    · intro h
      exact (hval i).symm.trans ((congrArg x h).trans (hval j))
    · intro h
      apply Fin.ext
      apply Nat.le_antisymm
      · exact Nat.find_min' (hex i) ⟨q j, rfl, (hval j).trans h.symm⟩
      · exact Nat.find_min' (hex j) ⟨q i, rfl, (hval i).trans h⟩
  exact ⟨q, mem_patterns q hprev (fun i => (heq _ _).2 (hval i)), heq⟩

def basis (i j : Fin 6) : ℤ := if i = j then 1 else 0

def row (q : Pattern) (a b c k : Fin 6) : ℤ :=
  basis (q a) k + basis (q b) k - basis (q c) k

/-- A linear combination of the two rows forces the indicated collision
when the positive scale is coprime to the group's exponent. -/
def Collision (q : Pattern) (i j : Fin 6) (u v : ℤ) (scale : ℕ) : Prop :=
  q i ≠ q j ∧ (0 < scale ∧ scale ≤ 4) ∧
  ∀ k, u * row q 0 1 2 k + v * row q 3 4 5 k =
    (scale : ℤ) * (basis (q i) k - basis (q j) k)

instance (q : Pattern) (i j : Fin 6) (u v : ℤ) (scale : ℕ) :
    Decidable (Collision q i j u v scale) := by
  unfold Collision
  infer_instance

open scoped BigOperators

private def evaluate {A : Type} [AddCommGroup A] (w : Slots ℤ) (x : Slots A) : A :=
  ∑ k, w k • x k

private theorem evaluate_basis {A : Type} [AddCommGroup A] (i : Fin 6) (x : Slots A) :
    evaluate (basis i) x = x i := by
  classical
  simp [evaluate, basis, Finset.sum_ite_eq', eq_comm (a := i)]

private theorem evaluate_add {A : Type} [AddCommGroup A] (u v : Slots ℤ) (x : Slots A) :
    evaluate (fun k => u k + v k) x = evaluate u x + evaluate v x := by
  simp only [evaluate, add_zsmul, Finset.sum_add_distrib]

private theorem evaluate_sub {A : Type} [AddCommGroup A] (u v : Slots ℤ) (x : Slots A) :
    evaluate (fun k => u k - v k) x = evaluate u x - evaluate v x := by
  simp only [evaluate, sub_eq_add_neg, add_zsmul, neg_zsmul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]

private theorem evaluate_mul {A : Type} [AddCommGroup A] (s : ℤ) (w : Slots ℤ)
    (x : Slots A) : evaluate (fun k => s * w k) x = s • evaluate w x := by
  simp only [evaluate, mul_zsmul, Finset.smul_sum]

private theorem evaluate_row {A : Type} [AddCommGroup A] (q : Pattern) (x : Slots A)
    (a b c : Fin 6) :
    evaluate (row q a b c) x = x (q a) + x (q b) - x (q c) := by
  change evaluate (fun k => (basis (q a) k + basis (q b) k) - basis (q c) k) x = _
  rw [evaluate_sub, evaluate_add, evaluate_basis, evaluate_basis, evaluate_basis]

private theorem Collision.impossible {A : Type} [AddCommGroup A] {q : Pattern} {x : Slots A}
    {i j : Fin 6} {u v : ℤ} {scale : ℕ} (h : Collision q i j u v scale)
    {n : ℕ} (hcoprime : Nat.Coprime scale n)
    (hkill : ∀ a : A, n • a = 0) (hpattern : SamePattern q x)
    (hfixed : ∀ k, q (q k) = q k) (heq : Equations x) : False := by
  have hx (k : Fin 6) : x (q k) = x k := (hpattern _ _).mp (hfixed k)
  have h₁ : evaluate (row q 0 1 2) x = 0 := by
    rw [evaluate_row, hx, hx, hx, heq.1, sub_self]
  have h₂ : evaluate (row q 3 4 5) x = 0 := by
    rw [evaluate_row, hx, hx, hx, heq.2, sub_self]
  have hzero := congrArg (fun w => evaluate w x) (funext h.2.2)
  simp only [evaluate_add, evaluate_sub, evaluate_mul, evaluate_basis, h₁, h₂,
    zsmul_zero, add_zero, hx, natCast_zsmul] at hzero
  let diff := x i - x j
  have hd₁ : addOrderOf diff ∣ scale := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero.symm
  have hd₂ : addOrderOf diff ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hkill diff)
  have hd : addOrderOf diff = 1 := Nat.dvd_one.mp (hcoprime.gcd_eq_one ▸ Nat.dvd_gcd hd₁ hd₂)
  exact h.1 ((hpattern _ _).mpr (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp hd)))

private theorem pattern_fixed {q : Pattern} (hq : q ∈ patterns) : ∀ i, q (q i) = q i := by
  exact of_decide_eq_true (List.mem_filter.mp hq).2

/-- Each row supplies assignments or a linear combination forcing a collision. -/
inductive Certificate where
  | realizations (q : Pattern) (cyclic : Slots (ZMod 25))
      (elementary : Slots (ZMod 5 × ZMod 5)) (integral : Slots ℤ)
  | collision (q : Pattern) (i j : Fin 6) (u v : ℤ) (scale : ℕ)

def Certificate.pattern : Certificate → Pattern
  | .realizations q .. | .collision q .. => q

def Certificate.Valid : Certificate → Prop
  | .realizations q x y z => (SamePattern q x ∧ Equations x) ∧
      (SamePattern q y ∧ Equations y) ∧
      (SamePattern q z ∧ Equations z ∧ ∀ i j, (z i - z j).natAbs ≤ 6)
  | .collision q i j u v scale => Collision q i j u v scale

instance (c : Certificate) : Decidable c.Valid := by
  cases c <;> unfold Certificate.Valid <;> infer_instance

private def certificatesVerified (cs : List Certificate) : Bool :=
  cs.all (fun c => decide c.Valid)

private theorem certificatesVerified_append {xs ys : List Certificate}
    (hx : certificatesVerified xs = true) (hy : certificatesVerified ys = true) :
    certificatesVerified (xs ++ ys) = true := by
  simp only [certificatesVerified, List.all_append, Bool.and_eq_true] at *
  exact ⟨hx, hy⟩

set_option maxRecDepth 8192

private def chunk0 : List Certificate := [
  .realizations ![0, 0, 0, 0, 0, 0] ![0, 0, 0, 0, 0, 0]
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] ![0, 0, 0, 0, 0, 0],
  .collision ![0, 0, 0, 0, 0, 5] 0 5 (-4) 4 4,
  .collision ![0, 0, 0, 0, 4, 0] 4 0 (-4) 4 4,
  .realizations ![0, 0, 0, 0, 4, 4] ![0, 0, 0, 0, 1, 1]
    ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 1)] ![0, 0, 0, 0, (-1), (-1)],
  .collision ![0, 0, 0, 0, 4, 5] 4 5 (-4) 4 4,
  .collision ![0, 0, 0, 3, 0, 0] 3 0 (-4) 4 4,
  .realizations ![0, 0, 0, 3, 0, 3] ![0, 0, 0, 1, 0, 1]
    ![(0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 1)] ![0, 0, 0, (-1), 0, (-1)],
  .collision ![0, 0, 0, 3, 0, 5] 3 5 (-4) 4 4,
  .collision ![0, 0, 0, 3, 3, 0] 3 0 (-2) 2 4,
  .collision ![0, 0, 0, 3, 3, 3] 3 0 (-4) 4 4,
  .realizations ![0, 0, 0, 3, 3, 5] ![0, 0, 0, 1, 1, 2]
    ![(0, 0), (0, 0), (0, 0), (0, 1), (0, 1), (0, 2)] ![0, 0, 0, (-1), (-1), (-2)],
  .realizations ![0, 0, 0, 3, 4, 0] ![0, 0, 0, 1, 24, 0]
    ![(0, 0), (0, 0), (0, 0), (0, 1), (0, 4), (0, 0)] ![0, 0, 0, (-1), 1, 0]]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk0_valid : certificatesVerified chunk0 = true := by
  decide

private def chunk1 : List Certificate := [
  .collision ![0, 0, 0, 3, 4, 3] 4 0 (-4) 4 4,
  .collision ![0, 0, 0, 3, 4, 4] 3 0 (-4) 4 4,
  .realizations ![0, 0, 0, 3, 4, 5] ![0, 0, 0, 1, 2, 3]
    ![(0, 0), (0, 0), (0, 0), (0, 1), (0, 2), (0, 3)] ![0, 0, 0, (-2), (-1), (-3)],
  .collision ![0, 0, 2, 0, 0, 0] 2 0 (-4) 4 4,
  .realizations ![0, 0, 2, 0, 0, 2] ![1, 1, 2, 1, 1, 2]
    ![(0, 1), (0, 1), (0, 2), (0, 1), (0, 1), (0, 2)] ![(-1), (-1), (-2), (-1), (-1), (-2)],
  .collision ![0, 0, 2, 0, 0, 5] 2 5 (-4) 4 4,
  .collision ![0, 0, 2, 0, 2, 0] 2 0 (-2) 2 4,
  .collision ![0, 0, 2, 0, 2, 2] 2 0 (-4) 4 4,
  .realizations ![0, 0, 2, 0, 2, 5] ![1, 1, 2, 1, 2, 3]
    ![(0, 1), (0, 1), (0, 2), (0, 1), (0, 2), (0, 3)] ![(-1), (-1), (-2), (-1), (-2), (-3)],
  .realizations ![0, 0, 2, 0, 4, 0] ![1, 1, 2, 1, 0, 1]
    ![(0, 1), (0, 1), (0, 2), (0, 1), (0, 0), (0, 1)] ![(-1), (-1), (-2), (-1), 0, (-1)],
  .collision ![0, 0, 2, 0, 4, 2] 4 0 (-4) 4 4,
  .collision ![0, 0, 2, 0, 4, 4] 2 0 (-4) 4 4]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk1_valid : certificatesVerified chunk1 = true := by
  decide

private def chunk2 : List Certificate := [
  .realizations ![0, 0, 2, 0, 4, 5] ![1, 1, 2, 1, 3, 4]
    ![(0, 1), (0, 1), (0, 2), (0, 1), (0, 3), (0, 4)] ![(-1), (-1), (-2), (-1), 1, 0],
  .collision ![0, 0, 2, 2, 0, 0] 2 0 (-2) 2 4,
  .collision ![0, 0, 2, 2, 0, 2] 2 0 (-4) 4 4,
  .realizations ![0, 0, 2, 2, 0, 5] ![1, 1, 2, 2, 1, 3]
    ![(0, 1), (0, 1), (0, 2), (0, 2), (0, 1), (0, 3)] ![(-1), (-1), (-2), (-2), (-1), (-3)],
  .collision ![0, 0, 2, 2, 2, 0] 2 0 (-1) 1 3,
  .collision ![0, 0, 2, 2, 2, 2] 2 0 (-2) 2 4,
  .realizations ![0, 0, 2, 2, 2, 5] ![1, 1, 2, 2, 2, 4]
    ![(0, 1), (0, 1), (0, 2), (0, 2), (0, 2), (0, 4)] ![(-1), (-1), (-2), (-2), (-2), (-4)],
  .realizations ![0, 0, 2, 2, 4, 0] ![1, 1, 2, 2, 24, 1]
    ![(0, 1), (0, 1), (0, 2), (0, 2), (0, 4), (0, 1)] ![(-1), (-1), (-2), (-2), 1, (-1)],
  .realizations ![0, 0, 2, 2, 4, 2] ![1, 1, 2, 2, 0, 2]
    ![(0, 1), (0, 1), (0, 2), (0, 2), (0, 0), (0, 2)] ![(-1), (-1), (-2), (-2), 0, (-2)],
  .collision ![0, 0, 2, 2, 4, 4] 2 0 (-2) 2 4,
  .realizations ![0, 0, 2, 2, 4, 5] ![1, 1, 2, 2, 3, 5]
    ![(0, 1), (0, 1), (0, 2), (0, 2), (0, 3), (0, 0)] ![(-1), (-1), (-2), (-2), 2, 0],
  .realizations ![0, 0, 2, 3, 0, 0] ![1, 1, 2, 0, 1, 1]
    ![(0, 1), (0, 1), (0, 2), (0, 0), (0, 1), (0, 1)] ![(-1), (-1), (-2), 0, (-1), (-1)]]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk2_valid : certificatesVerified chunk2 = true := by
  decide

private def chunk3 : List Certificate := [
  .collision ![0, 0, 2, 3, 0, 2] 3 0 (-4) 4 4,
  .collision ![0, 0, 2, 3, 0, 3] 2 0 (-4) 4 4,
  .realizations ![0, 0, 2, 3, 0, 5] ![1, 1, 2, 3, 1, 4]
    ![(0, 1), (0, 1), (0, 2), (0, 3), (0, 1), (0, 4)] ![(-1), (-1), (-2), 1, (-1), 0],
  .realizations ![0, 0, 2, 3, 2, 0] ![1, 1, 2, 24, 2, 1]
    ![(0, 1), (0, 1), (0, 2), (0, 4), (0, 2), (0, 1)] ![(-1), (-1), (-2), 1, (-2), (-1)],
  .realizations ![0, 0, 2, 3, 2, 2] ![1, 1, 2, 0, 2, 2]
    ![(0, 1), (0, 1), (0, 2), (0, 0), (0, 2), (0, 2)] ![(-1), (-1), (-2), 0, (-2), (-2)],
  .collision ![0, 0, 2, 3, 2, 3] 2 0 (-2) 2 4,
  .realizations ![0, 0, 2, 3, 2, 5] ![1, 1, 2, 3, 2, 5]
    ![(0, 1), (0, 1), (0, 2), (0, 3), (0, 2), (0, 0)] ![(-1), (-1), (-2), 2, (-2), 0],
  .realizations ![0, 0, 2, 3, 3, 0] ![1, 1, 2, 13, 13, 1]
    ![(0, 1), (0, 1), (0, 2), (0, 3), (0, 3), (0, 1)] ![(-2), (-2), (-4), (-1), (-1), (-2)],
  .collision ![0, 0, 2, 3, 3, 2] 3 0 (-2) 2 4,
  .realizations ![0, 0, 2, 3, 3, 3] ![1, 1, 2, 0, 0, 0]
    ![(0, 1), (0, 1), (0, 2), (0, 0), (0, 0), (0, 0)] ![(-1), (-1), (-2), 0, 0, 0],
  .realizations ![0, 0, 2, 3, 3, 5] ![1, 1, 2, 3, 3, 6]
    ![(0, 1), (0, 1), (0, 2), (0, 4), (0, 4), (0, 3)] ![(-1), (-1), (-2), 1, 1, 2],
  .realizations ![0, 0, 2, 3, 4, 0] ![1, 1, 2, 3, 23, 1]
    ![(0, 1), (0, 1), (0, 2), (1, 0), (4, 1), (0, 1)] ![(-2), (-2), (-4), (-3), 1, (-2)]]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk3_valid : certificatesVerified chunk3 = true := by
  decide

private def chunk4 : List Certificate := [
  .realizations ![0, 0, 2, 3, 4, 2] ![1, 1, 2, 3, 24, 2]
    ![(0, 1), (0, 1), (0, 2), (0, 3), (0, 4), (0, 2)] ![(-2), (-2), (-4), (-3), (-1), (-4)],
  .realizations ![0, 0, 2, 3, 4, 3] ![1, 1, 2, 3, 0, 3]
    ![(0, 1), (0, 1), (0, 2), (0, 3), (0, 0), (0, 3)] ![(-1), (-1), (-2), (-3), 0, (-3)],
  .realizations ![0, 0, 2, 3, 4, 4] ![1, 1, 2, 0, 3, 3]
    ![(0, 1), (0, 1), (0, 2), (0, 0), (0, 3), (0, 3)] ![(-1), (-1), (-2), 0, (-3), (-3)],
  .realizations ![0, 0, 2, 3, 4, 5] ![1, 1, 2, 3, 4, 7]
    ![(0, 1), (0, 1), (0, 2), (0, 3), (1, 0), (1, 3)] ![(-2), (-2), (-4), (-1), 1, 0],
  .collision ![0, 1, 0, 0, 0, 0] 0 1 (-4) 4 4,
  .collision ![0, 1, 0, 0, 0, 1] 0 1 (-2) 2 4,
  .realizations ![0, 1, 0, 0, 0, 5] ![1, 0, 1, 1, 1, 2]
    ![(0, 1), (0, 0), (0, 1), (0, 1), (0, 1), (0, 2)] ![(-1), 0, (-1), (-1), (-1), (-2)],
  .realizations ![0, 1, 0, 0, 1, 0] ![1, 0, 1, 1, 0, 1]
    ![(0, 1), (0, 0), (0, 1), (0, 1), (0, 0), (0, 1)] ![(-1), 0, (-1), (-1), 0, (-1)],
  .collision ![0, 1, 0, 0, 1, 1] 0 1 (-4) 4 4,
  .collision ![0, 1, 0, 0, 1, 5] 0 5 (-4) 4 4,
  .collision ![0, 1, 0, 0, 4, 0] 4 1 (-4) 4 4,
  .realizations ![0, 1, 0, 0, 4, 1] ![1, 0, 1, 1, 24, 0]
    ![(0, 1), (0, 0), (0, 1), (0, 1), (0, 4), (0, 0)] ![(-1), 0, (-1), (-1), 1, 0]]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk4_valid : certificatesVerified chunk4 = true := by
  decide

private def chunk5 : List Certificate := [
  .collision ![0, 1, 0, 0, 4, 4] 0 1 (-4) 4 4,
  .realizations ![0, 1, 0, 0, 4, 5] ![1, 0, 1, 1, 2, 3]
    ![(0, 1), (0, 0), (0, 1), (0, 1), (0, 2), (0, 3)] ![(-2), 0, (-2), (-2), (-1), (-3)],
  .realizations ![0, 1, 0, 1, 0, 0] ![1, 0, 1, 0, 1, 1]
    ![(0, 1), (0, 0), (0, 1), (0, 0), (0, 1), (0, 1)] ![(-1), 0, (-1), 0, (-1), (-1)],
  .collision ![0, 1, 0, 1, 0, 1] 0 1 (-4) 4 4,
  .collision ![0, 1, 0, 1, 0, 5] 0 5 (-4) 4 4,
  .collision ![0, 1, 0, 1, 1, 0] 1 0 (-4) 4 4,
  .realizations ![0, 1, 0, 1, 1, 1] ![1, 0, 1, 0, 0, 0]
    ![(0, 1), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0)] ![(-1), 0, (-1), 0, 0, 0],
  .collision ![0, 1, 0, 1, 1, 5] 1 5 (-4) 4 4,
  .collision ![0, 1, 0, 1, 4, 0] 4 0 (-4) 4 4,
  .collision ![0, 1, 0, 1, 4, 1] 4 1 (-4) 4 4,
  .realizations ![0, 1, 0, 1, 4, 4] ![1, 0, 1, 0, 2, 2]
    ![(0, 1), (0, 0), (0, 1), (0, 0), (0, 2), (0, 2)] ![(-2), 0, (-2), 0, (-1), (-1)],
  .collision ![0, 1, 0, 1, 4, 5] 4 5 (-4) 4 4]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk5_valid : certificatesVerified chunk5 = true := by
  decide

private def chunk6 : List Certificate := [
  .collision ![0, 1, 0, 3, 0, 0] 3 1 (-4) 4 4,
  .realizations ![0, 1, 0, 3, 0, 1] ![1, 0, 1, 24, 1, 0]
    ![(0, 1), (0, 0), (0, 1), (0, 4), (0, 1), (0, 0)] ![(-1), 0, (-1), 1, (-1), 0],
  .collision ![0, 1, 0, 3, 0, 3] 0 1 (-4) 4 4,
  .realizations ![0, 1, 0, 3, 0, 5] ![1, 0, 1, 2, 1, 3]
    ![(0, 1), (0, 0), (0, 1), (0, 2), (0, 1), (0, 3)] ![(-2), 0, (-2), (-1), (-2), (-3)],
  .collision ![0, 1, 0, 3, 1, 0] 3 0 (-4) 4 4,
  .collision ![0, 1, 0, 3, 1, 1] 3 1 (-4) 4 4,
  .realizations ![0, 1, 0, 3, 1, 3] ![1, 0, 1, 2, 0, 2]
    ![(0, 1), (0, 0), (0, 1), (0, 2), (0, 0), (0, 2)] ![(-2), 0, (-2), (-1), 0, (-1)],
  .collision ![0, 1, 0, 3, 1, 5] 3 5 (-4) 4 4,
  .realizations ![0, 1, 0, 3, 3, 0] ![1, 0, 1, 13, 13, 1]
    ![(0, 1), (0, 0), (0, 1), (0, 3), (0, 3), (0, 1)] ![(-2), 0, (-2), (-1), (-1), (-2)],
  .collision ![0, 1, 0, 3, 3, 1] 3 1 (-2) 2 4,
  .collision ![0, 1, 0, 3, 3, 3] 3 1 (-4) 4 4,
  .realizations ![0, 1, 0, 3, 3, 5] ![1, 0, 1, 2, 2, 4]
    ![(0, 1), (0, 0), (0, 1), (0, 2), (0, 2), (0, 4)] ![(-3), 0, (-3), (-1), (-1), (-2)]]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk6_valid : certificatesVerified chunk6 = true := by
  decide

private def chunk7 : List Certificate := [
  .realizations ![0, 1, 0, 3, 4, 0] ![1, 0, 1, 2, 24, 1]
    ![(0, 1), (0, 0), (0, 1), (0, 2), (0, 4), (0, 1)] ![(-3), 0, (-3), (-2), (-1), (-3)],
  .realizations ![0, 1, 0, 3, 4, 1] ![1, 0, 1, 2, 23, 0]
    ![(0, 1), (0, 0), (0, 1), (0, 2), (0, 3), (0, 0)] ![(-2), 0, (-2), (-1), 1, 0],
  .collision ![0, 1, 0, 3, 4, 3] 4 1 (-4) 4 4,
  .collision ![0, 1, 0, 3, 4, 4] 3 1 (-4) 4 4,
  .realizations ![0, 1, 0, 3, 4, 5] ![1, 0, 1, 2, 3, 5]
    ![(0, 1), (0, 0), (0, 1), (0, 2), (1, 0), (1, 2)] ![(-4), 0, (-4), (-2), (-1), (-3)],
  .realizations ![0, 1, 1, 0, 0, 0] ![0, 1, 1, 0, 0, 0]
    ![(0, 0), (0, 1), (0, 1), (0, 0), (0, 0), (0, 0)] ![0, (-1), (-1), 0, 0, 0],
  .collision ![0, 1, 1, 0, 0, 1] 0 1 (-4) 4 4,
  .collision ![0, 1, 1, 0, 0, 5] 0 5 (-4) 4 4,
  .collision ![0, 1, 1, 0, 1, 0] 1 0 (-4) 4 4,
  .realizations ![0, 1, 1, 0, 1, 1] ![0, 1, 1, 0, 1, 1]
    ![(0, 0), (0, 1), (0, 1), (0, 0), (0, 1), (0, 1)] ![0, (-1), (-1), 0, (-1), (-1)],
  .collision ![0, 1, 1, 0, 1, 5] 1 5 (-4) 4 4,
  .collision ![0, 1, 1, 0, 4, 0] 4 0 (-4) 4 4]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk7_valid : certificatesVerified chunk7 = true := by
  decide

private def chunk8 : List Certificate := [
  .collision ![0, 1, 1, 0, 4, 1] 4 1 (-4) 4 4,
  .realizations ![0, 1, 1, 0, 4, 4] ![0, 1, 1, 0, 2, 2]
    ![(0, 0), (0, 1), (0, 1), (0, 0), (0, 2), (0, 2)] ![0, (-2), (-2), 0, (-1), (-1)],
  .collision ![0, 1, 1, 0, 4, 5] 4 5 (-4) 4 4,
  .collision ![0, 1, 1, 1, 0, 0] 1 0 (-4) 4 4,
  .realizations ![0, 1, 1, 1, 0, 1] ![0, 1, 1, 1, 0, 1]
    ![(0, 0), (0, 1), (0, 1), (0, 1), (0, 0), (0, 1)] ![0, (-1), (-1), (-1), 0, (-1)],
  .collision ![0, 1, 1, 1, 0, 5] 1 5 (-4) 4 4,
  .collision ![0, 1, 1, 1, 1, 0] 1 0 (-2) 2 4,
  .collision ![0, 1, 1, 1, 1, 1] 1 0 (-4) 4 4,
  .realizations ![0, 1, 1, 1, 1, 5] ![0, 1, 1, 1, 1, 2]
    ![(0, 0), (0, 1), (0, 1), (0, 1), (0, 1), (0, 2)] ![0, (-1), (-1), (-1), (-1), (-2)],
  .realizations ![0, 1, 1, 1, 4, 0] ![0, 1, 1, 1, 24, 0]
    ![(0, 0), (0, 1), (0, 1), (0, 1), (0, 4), (0, 0)] ![0, (-1), (-1), (-1), 1, 0],
  .collision ![0, 1, 1, 1, 4, 1] 4 0 (-4) 4 4,
  .collision ![0, 1, 1, 1, 4, 4] 1 0 (-4) 4 4]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk8_valid : certificatesVerified chunk8 = true := by
  decide

private def chunk9 : List Certificate := [
  .realizations ![0, 1, 1, 1, 4, 5] ![0, 1, 1, 1, 2, 3]
    ![(0, 0), (0, 1), (0, 1), (0, 1), (0, 2), (0, 3)] ![0, (-2), (-2), (-2), (-1), (-3)],
  .collision ![0, 1, 1, 3, 0, 0] 3 0 (-4) 4 4,
  .collision ![0, 1, 1, 3, 0, 1] 3 1 (-4) 4 4,
  .realizations ![0, 1, 1, 3, 0, 3] ![0, 1, 1, 2, 0, 2]
    ![(0, 0), (0, 1), (0, 1), (0, 2), (0, 0), (0, 2)] ![0, (-2), (-2), (-1), 0, (-1)],
  .collision ![0, 1, 1, 3, 0, 5] 3 5 (-4) 4 4,
  .realizations ![0, 1, 1, 3, 1, 0] ![0, 1, 1, 24, 1, 0]
    ![(0, 0), (0, 1), (0, 1), (0, 4), (0, 1), (0, 0)] ![0, (-1), (-1), 1, (-1), 0],
  .collision ![0, 1, 1, 3, 1, 1] 3 0 (-4) 4 4,
  .collision ![0, 1, 1, 3, 1, 3] 1 0 (-4) 4 4,
  .realizations ![0, 1, 1, 3, 1, 5] ![0, 1, 1, 2, 1, 3]
    ![(0, 0), (0, 1), (0, 1), (0, 2), (0, 1), (0, 3)] ![0, (-2), (-2), (-1), (-2), (-3)],
  .collision ![0, 1, 1, 3, 3, 0] 3 0 (-2) 2 4,
  .realizations ![0, 1, 1, 3, 3, 1] ![0, 1, 1, 13, 13, 1]
    ![(0, 0), (0, 1), (0, 1), (0, 3), (0, 3), (0, 1)] ![0, (-2), (-2), (-1), (-1), (-2)],
  .collision ![0, 1, 1, 3, 3, 3] 3 0 (-4) 4 4]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk9_valid : certificatesVerified chunk9 = true := by
  decide

private def chunk10 : List Certificate := [
  .realizations ![0, 1, 1, 3, 3, 5] ![0, 1, 1, 2, 2, 4]
    ![(0, 0), (0, 1), (0, 1), (0, 2), (0, 2), (0, 4)] ![0, (-3), (-3), (-1), (-1), (-2)],
  .realizations ![0, 1, 1, 3, 4, 0] ![0, 1, 1, 2, 23, 0]
    ![(0, 0), (0, 1), (0, 1), (0, 2), (0, 3), (0, 0)] ![0, (-2), (-2), (-1), 1, 0],
  .realizations ![0, 1, 1, 3, 4, 1] ![0, 1, 1, 2, 24, 1]
    ![(0, 0), (0, 1), (0, 1), (0, 2), (0, 4), (0, 1)] ![0, (-3), (-3), (-2), (-1), (-3)],
  .collision ![0, 1, 1, 3, 4, 3] 4 0 (-4) 4 4,
  .collision ![0, 1, 1, 3, 4, 4] 3 0 (-4) 4 4,
  .realizations ![0, 1, 1, 3, 4, 5] ![0, 1, 1, 2, 3, 5]
    ![(0, 0), (0, 1), (0, 1), (0, 2), (1, 0), (1, 2)] ![0, (-4), (-4), (-2), (-1), (-3)],
  .collision ![0, 1, 2, 0, 0, 0] 2 1 (-4) 4 4,
  .realizations ![0, 1, 2, 0, 0, 1] ![1, 2, 3, 1, 1, 2]
    ![(0, 1), (0, 2), (0, 3), (0, 1), (0, 1), (0, 2)] ![(-1), (-2), (-3), (-1), (-1), (-2)],
  .collision ![0, 1, 2, 0, 0, 2] 0 1 (-4) 4 4,
  .realizations ![0, 1, 2, 0, 0, 5] ![1, 3, 4, 1, 1, 2]
    ![(0, 1), (0, 3), (0, 4), (0, 1), (0, 1), (0, 2)] ![(-1), 1, 0, (-1), (-1), (-2)],
  .collision ![0, 1, 2, 0, 1, 0] 2 0 (-4) 4 4,
  .collision ![0, 1, 2, 0, 1, 1] 2 1 (-4) 4 4]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk10_valid : certificatesVerified chunk10 = true := by
  decide

private def chunk11 : List Certificate := [
  .realizations ![0, 1, 2, 0, 1, 2] ![1, 2, 3, 1, 2, 3]
    ![(0, 1), (0, 2), (0, 3), (0, 1), (0, 2), (0, 3)] ![(-1), 1, 0, (-1), 1, 0],
  .collision ![0, 1, 2, 0, 1, 5] 2 5 (-4) 4 4,
  .realizations ![0, 1, 2, 0, 2, 0] ![1, 24, 0, 1, 0, 1]
    ![(0, 1), (0, 4), (0, 0), (0, 1), (0, 0), (0, 1)] ![(-1), 1, 0, (-1), 0, (-1)],
  .collision ![0, 1, 2, 0, 2, 1] 2 1 (-2) 2 4,
  .collision ![0, 1, 2, 0, 2, 2] 2 1 (-4) 4 4,
  .realizations ![0, 1, 2, 0, 2, 5] ![1, 2, 3, 1, 3, 4]
    ![(0, 1), (0, 2), (0, 3), (0, 1), (0, 3), (0, 4)] ![1, (-2), (-1), 1, (-1), 0],
  .realizations ![0, 1, 2, 0, 4, 0] ![1, 2, 3, 1, 0, 1]
    ![(0, 1), (0, 2), (0, 3), (0, 1), (0, 0), (0, 1)] ![(-2), (-1), (-3), (-2), 0, (-2)],
  .realizations ![0, 1, 2, 0, 4, 1] ![1, 3, 4, 1, 2, 3]
    ![(0, 1), (0, 3), (0, 4), (0, 1), (0, 2), (0, 3)] ![1, (-1), 0, 1, (-2), (-1)],
  .collision ![0, 1, 2, 0, 4, 2] 4 1 (-4) 4 4,
  .collision ![0, 1, 2, 0, 4, 4] 2 1 (-4) 4 4,
  .realizations ![0, 1, 2, 0, 4, 5] ![1, 2, 3, 1, 4, 5]
    ![(0, 1), (0, 2), (0, 3), (0, 1), (0, 4), (0, 0)] ![(-1), (-2), (-3), (-1), 1, 0],
  .collision ![0, 1, 2, 1, 0, 0] 2 0 (-4) 4 4]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk11_valid : certificatesVerified chunk11 = true := by
  decide

private def chunk12 : List Certificate := [
  .collision ![0, 1, 2, 1, 0, 1] 2 1 (-4) 4 4,
  .realizations ![0, 1, 2, 1, 0, 2] ![1, 2, 3, 2, 1, 3]
    ![(0, 1), (0, 2), (0, 3), (0, 2), (0, 1), (0, 3)] ![(-1), 1, 0, 1, (-1), 0],
  .collision ![0, 1, 2, 1, 0, 5] 2 5 (-4) 4 4,
  .realizations ![0, 1, 2, 1, 1, 0] ![1, 13, 14, 13, 13, 1]
    ![(0, 1), (0, 3), (0, 4), (0, 3), (0, 3), (0, 1)] ![(-2), (-1), (-3), (-1), (-1), (-2)],
  .collision ![0, 1, 2, 1, 1, 1] 2 0 (-4) 4 4,
  .collision ![0, 1, 2, 1, 1, 2] 1 0 (-4) 4 4,
  .realizations ![0, 1, 2, 1, 1, 5] ![1, 2, 3, 2, 2, 4]
    ![(0, 1), (0, 2), (0, 3), (0, 2), (0, 2), (0, 4)] ![1, (-1), 0, (-1), (-1), (-2)],
  .collision ![0, 1, 2, 1, 2, 0] 2 0 (-2) 2 4,
  .realizations ![0, 1, 2, 1, 2, 1] ![1, 24, 0, 24, 0, 24]
    ![(0, 1), (0, 4), (0, 0), (0, 4), (0, 0), (0, 4)] ![(-1), 1, 0, 1, 0, 1],
  .collision ![0, 1, 2, 1, 2, 2] 2 0 (-4) 4 4,
  .realizations ![0, 1, 2, 1, 2, 5] ![1, 2, 3, 2, 3, 5]
    ![(0, 1), (0, 2), (0, 3), (0, 2), (0, 3), (0, 0)] ![(-2), 1, (-1), 1, (-1), 0],
  .realizations ![0, 1, 2, 1, 4, 0] ![1, 2, 3, 2, 24, 1]
    ![(0, 1), (0, 2), (0, 3), (0, 2), (0, 4), (0, 1)] ![(-1), 1, 0, 1, (-2), (-1)]]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk12_valid : certificatesVerified chunk12 = true := by
  decide

private def chunk13 : List Certificate := [
  .realizations ![0, 1, 2, 1, 4, 1] ![1, 2, 3, 2, 0, 2]
    ![(0, 1), (0, 2), (0, 3), (0, 2), (0, 0), (0, 2)] ![(-2), (-1), (-3), (-1), 0, (-1)],
  .collision ![0, 1, 2, 1, 4, 2] 4 0 (-4) 4 4,
  .collision ![0, 1, 2, 1, 4, 4] 2 0 (-4) 4 4,
  .realizations ![0, 1, 2, 1, 4, 5] ![1, 2, 3, 2, 4, 6]
    ![(0, 1), (0, 2), (0, 3), (0, 2), (1, 0), (1, 2)] ![(-3), 1, (-2), 1, (-1), 0],
  .realizations ![0, 1, 2, 2, 0, 0] ![1, 24, 0, 0, 1, 1]
    ![(0, 1), (0, 4), (0, 0), (0, 0), (0, 1), (0, 1)] ![(-1), 1, 0, 0, (-1), (-1)],
  .collision ![0, 1, 2, 2, 0, 1] 2 1 (-2) 2 4,
  .collision ![0, 1, 2, 2, 0, 2] 2 1 (-4) 4 4,
  .realizations ![0, 1, 2, 2, 0, 5] ![1, 2, 3, 3, 1, 4]
    ![(0, 1), (0, 2), (0, 3), (0, 3), (0, 1), (0, 4)] ![1, (-2), (-1), (-1), 1, 0],
  .collision ![0, 1, 2, 2, 1, 0] 2 0 (-2) 2 4,
  .realizations ![0, 1, 2, 2, 1, 1] ![1, 24, 0, 0, 24, 24]
    ![(0, 1), (0, 4), (0, 0), (0, 0), (0, 4), (0, 4)] ![(-1), 1, 0, 0, 1, 1],
  .collision ![0, 1, 2, 2, 1, 2] 2 0 (-4) 4 4,
  .realizations ![0, 1, 2, 2, 1, 5] ![1, 2, 3, 3, 2, 5]
    ![(0, 1), (0, 2), (0, 3), (0, 3), (0, 2), (0, 0)] ![(-2), 1, (-1), (-1), 1, 0]]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk13_valid : certificatesVerified chunk13 = true := by
  decide

private def chunk14 : List Certificate := [
  .realizations ![0, 1, 2, 2, 2, 0] ![1, 12, 13, 13, 13, 1]
    ![(0, 1), (0, 2), (0, 3), (0, 3), (0, 3), (0, 1)] ![(-2), 1, (-1), (-1), (-1), (-2)],
  .realizations ![0, 1, 2, 2, 2, 1] ![1, 23, 24, 24, 24, 23]
    ![(0, 1), (0, 3), (0, 4), (0, 4), (0, 4), (0, 3)] ![1, (-2), (-1), (-1), (-1), (-2)],
  .realizations ![0, 1, 2, 2, 2, 2] ![1, 24, 0, 0, 0, 0]
    ![(0, 1), (0, 4), (0, 0), (0, 0), (0, 0), (0, 0)] ![(-1), 1, 0, 0, 0, 0],
  .realizations ![0, 1, 2, 2, 2, 5] ![1, 2, 3, 3, 3, 6]
    ![(0, 1), (1, 0), (1, 1), (1, 1), (1, 1), (2, 2)] ![(-3), 1, (-2), (-2), (-2), (-4)],
  .realizations ![0, 1, 2, 2, 4, 0] ![1, 2, 3, 3, 23, 1]
    ![(0, 1), (0, 3), (0, 4), (0, 4), (0, 2), (0, 1)] ![(-3), 1, (-2), (-2), (-1), (-3)],
  .realizations ![0, 1, 2, 2, 4, 1] ![1, 2, 3, 3, 24, 2]
    ![(0, 1), (0, 2), (0, 3), (0, 3), (0, 4), (0, 2)] ![(-1), (-2), (-3), (-3), 1, (-2)],
  .realizations ![0, 1, 2, 2, 4, 2] ![1, 2, 3, 3, 0, 3]
    ![(0, 1), (0, 2), (0, 3), (0, 3), (0, 0), (0, 3)] ![(-2), (-1), (-3), (-3), 0, (-3)],
  .realizations ![0, 1, 2, 2, 4, 4] ![1, 24, 0, 0, 2, 2]
    ![(0, 1), (0, 4), (0, 0), (0, 0), (0, 2), (0, 2)] ![(-1), 1, 0, 0, (-2), (-2)],
  .realizations ![0, 1, 2, 2, 4, 5] ![1, 2, 3, 3, 4, 7]
    ![(0, 1), (0, 2), (0, 3), (0, 3), (1, 0), (1, 3)] ![(-2), 1, (-1), (-1), (-3), (-4)],
  .realizations ![0, 1, 2, 3, 0, 0] ![1, 2, 3, 0, 1, 1]
    ![(0, 1), (0, 2), (0, 3), (0, 0), (0, 1), (0, 1)] ![(-2), (-1), (-3), 0, (-2), (-2)],
  .realizations ![0, 1, 2, 3, 0, 1] ![1, 3, 4, 2, 1, 3]
    ![(0, 1), (0, 3), (0, 4), (0, 2), (0, 1), (0, 3)] ![1, (-1), 0, (-2), 1, (-1)],
  .collision ![0, 1, 2, 3, 0, 2] 3 1 (-4) 4 4]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk14_valid : certificatesVerified chunk14 = true := by
  decide

private def chunk15 : List Certificate := [
  .collision ![0, 1, 2, 3, 0, 3] 2 1 (-4) 4 4,
  .realizations ![0, 1, 2, 3, 0, 5] ![1, 2, 3, 4, 1, 5]
    ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 1), (0, 0)] ![(-1), (-2), (-3), 1, (-1), 0],
  .realizations ![0, 1, 2, 3, 1, 0] ![1, 2, 3, 24, 2, 1]
    ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 2), (0, 1)] ![(-1), 1, 0, (-2), 1, (-1)],
  .realizations ![0, 1, 2, 3, 1, 1] ![1, 2, 3, 0, 2, 2]
    ![(0, 1), (0, 2), (0, 3), (0, 0), (0, 2), (0, 2)] ![(-2), (-1), (-3), 0, (-1), (-1)],
  .collision ![0, 1, 2, 3, 1, 2] 3 0 (-4) 4 4,
  .collision ![0, 1, 2, 3, 1, 3] 2 0 (-4) 4 4,
  .realizations ![0, 1, 2, 3, 1, 5] ![1, 2, 3, 4, 2, 6]
    ![(0, 1), (0, 2), (0, 3), (1, 0), (0, 2), (1, 2)] ![(-3), 1, (-2), (-1), 1, 0],
  .realizations ![0, 1, 2, 3, 2, 0] ![1, 2, 3, 23, 3, 1]
    ![(0, 1), (0, 3), (0, 4), (0, 2), (0, 4), (0, 1)] ![(-3), 1, (-2), (-1), (-2), (-3)],
  .realizations ![0, 1, 2, 3, 2, 1] ![1, 2, 3, 24, 3, 2]
    ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 3), (0, 2)] ![(-1), (-2), (-3), 1, (-3), (-2)],
  .realizations ![0, 1, 2, 3, 2, 2] ![1, 2, 3, 0, 3, 3]
    ![(0, 1), (0, 2), (0, 3), (0, 0), (0, 3), (0, 3)] ![(-2), (-1), (-3), 0, (-3), (-3)],
  .realizations ![0, 1, 2, 3, 2, 3] ![1, 24, 0, 2, 0, 2]
    ![(0, 1), (0, 4), (0, 0), (0, 2), (0, 0), (0, 2)] ![(-1), 1, 0, (-2), 0, (-2)],
  .realizations ![0, 1, 2, 3, 2, 5] ![1, 2, 3, 4, 3, 7]
    ![(0, 1), (0, 2), (0, 3), (1, 0), (0, 3), (1, 3)] ![(-2), 1, (-1), (-3), (-1), (-4)]]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk15_valid : certificatesVerified chunk15 = true := by
  decide

private def chunk16 : List Certificate := [
  .realizations ![0, 1, 2, 3, 3, 0] ![1, 2, 3, 13, 13, 1]
    ![(0, 1), (0, 4), (0, 0), (0, 3), (0, 3), (0, 1)] ![(-2), 2, 0, (-1), (-1), (-2)],
  .realizations ![0, 1, 2, 3, 3, 1] ![1, 3, 4, 14, 14, 3]
    ![(0, 1), (0, 4), (0, 0), (0, 2), (0, 2), (0, 4)] ![(-2), 2, 0, 1, 1, 2],
  .realizations ![0, 1, 2, 3, 3, 2] ![1, 2, 3, 14, 14, 3]
    ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 4), (0, 3)] ![(-3), (-1), (-4), (-2), (-2), (-4)],
  .realizations ![0, 1, 2, 3, 3, 3] ![1, 2, 3, 0, 0, 0]
    ![(0, 1), (0, 2), (0, 3), (0, 0), (0, 0), (0, 0)] ![(-2), (-1), (-3), 0, 0, 0],
  .realizations ![0, 1, 2, 3, 3, 5] ![1, 2, 3, 4, 4, 8]
    ![(0, 1), (0, 2), (0, 3), (1, 0), (1, 0), (2, 0)] ![(-4), 1, (-3), (-1), (-1), (-2)],
  .realizations ![0, 1, 2, 3, 4, 0] ![1, 2, 3, 4, 22, 1]
    ![(0, 1), (0, 2), (0, 3), (1, 0), (4, 1), (0, 1)] ![(-1), (-3), (-4), (-2), 1, (-1)],
  .realizations ![0, 1, 2, 3, 4, 1] ![1, 2, 3, 4, 23, 2]
    ![(0, 1), (0, 2), (0, 3), (1, 0), (4, 2), (0, 2)] ![(-3), (-1), (-4), (-2), 1, (-1)],
  .realizations ![0, 1, 2, 3, 4, 2] ![1, 2, 3, 4, 24, 3]
    ![(0, 1), (0, 2), (0, 3), (1, 0), (4, 3), (0, 3)] ![(-2), 2, 0, (-1), 1, 0],
  .realizations ![0, 1, 2, 3, 4, 3] ![1, 2, 3, 4, 0, 4]
    ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 0), (0, 4)] ![(-3), (-1), (-4), (-2), 0, (-2)],
  .realizations ![0, 1, 2, 3, 4, 4] ![1, 2, 3, 0, 4, 4]
    ![(0, 1), (0, 2), (0, 3), (0, 0), (0, 4), (0, 4)] ![(-3), (-1), (-4), 0, (-2), (-2)],
  .realizations ![0, 1, 2, 3, 4, 5] ![1, 2, 3, 4, 5, 9]
    ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 4)] ![(-5), 1, (-4), (-2), (-1), (-3)]]

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem chunk16_valid : certificatesVerified chunk16 = true := by
  decide

private def certificates : List Certificate :=
  chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++
    chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++
    chunk16

private theorem checked : certificatesVerified certificates = true :=
  certificatesVerified_append chunk0_valid (certificatesVerified_append
    chunk1_valid (certificatesVerified_append
    chunk2_valid (certificatesVerified_append
    chunk3_valid (certificatesVerified_append
    chunk4_valid (certificatesVerified_append
    chunk5_valid (certificatesVerified_append
    chunk6_valid (certificatesVerified_append
    chunk7_valid (certificatesVerified_append
    chunk8_valid (certificatesVerified_append
    chunk9_valid (certificatesVerified_append
    chunk10_valid (certificatesVerified_append
    chunk11_valid (certificatesVerified_append
    chunk12_valid (certificatesVerified_append
    chunk13_valid (certificatesVerified_append
    chunk14_valid (certificatesVerified_append
    chunk15_valid chunk16_valid)))))))))))))))

set_option maxHeartbeats 2500000 in
-- Replay the finite check by kernel reduction.
private theorem certified_patterns : certificates.map Certificate.pattern = patterns := by
  decide

private theorem certificate_for {q : Pattern} (hq : q ∈ patterns) :
    ∃ c : Certificate, c.pattern = q ∧ c.Valid := by
  rw [← certified_patterns] at hq
  obtain ⟨c, hc, hcp⟩ := List.mem_map.mp hq
  have hv := List.all_eq_true.mp checked c hc
  exact ⟨c, hcp, of_decide_eq_true hv⟩

private theorem cast_assignment {m : ℕ} (hm : 7 ≤ m) (z : Slots ℤ)
    (heq : Equations z) (hspan : ∀ i j, (z i - z j).natAbs ≤ 6) :
    SamePattern z (fun i => (z i : ZMod m)) ∧ Equations (fun i => (z i : ZMod m)) := by
  constructor
  · intro i j
    refine ⟨congrArg (fun a : ℤ => (a : ZMod m)), fun h => ?_⟩
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (z i) (z j) m).mp h
    have hlt : (z j - z i).natAbs < (m : ℤ).natAbs := by
      simpa using (show (z j - z i).natAbs < m from (hspan j i).trans_lt hm)
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt)).symm
  · exact ⟨by simpa only [Int.cast_add] using congrArg (fun a : ℤ => (a : ZMod m)) heq.1,
      by simpa only [Int.cast_add] using congrArg (fun a : ℤ => (a : ZMod m)) heq.2⟩

private theorem realizing_certificate_at_prime {p : ℕ} (hp : p.Prime) (hfive : 5 ≤ p)
    {q : Pattern} {y : Slots (ZMod 25)} {z : Slots (ZMod 5 × ZMod 5)} {w : Slots ℤ}
    (hv : (Certificate.realizations q y z w).Valid) :
    (∃ y : Slots (ZMod (p ^ 2)), SamePattern q y ∧ Equations y) ∧
    (∃ y : Slots (ZMod p × ZMod p), SamePattern q y ∧ Equations y) := by
  by_cases h : p = 5
  · subst p
    exact ⟨⟨y, hv.1⟩, ⟨z, hv.2.1⟩⟩
  have hseven : 7 ≤ p := by
    have hn : p ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hp)
    omega
  have hsq : 7 ≤ p ^ 2 := hseven.trans (Nat.le_self_pow (by decide) p)
  obtain ⟨hq, heq, hspan⟩ := hv.2.2
  obtain ⟨hC, hC'⟩ := cast_assignment hsq w heq hspan
  obtain ⟨hE, hE'⟩ := cast_assignment hseven w heq hspan
  refine ⟨⟨fun i => (w i : ZMod (p ^ 2)), fun i j => (hq i j).trans (hC i j), hC'⟩,
    ⟨fun i => ((w i : ZMod p), 0), fun i j => ?_, ?_⟩⟩
  · exact (hq i j).trans ((hE i j).trans ⟨fun h => Prod.ext h rfl, congrArg Prod.fst⟩)
  · exact ⟨Prod.ext hE'.1 (zero_add 0), Prod.ext hE'.2 (zero_add 0)⟩

/-- For primes `p ≥ 5`, every two-equation pattern realized in an abelian group killed by
`p²` is realized in both the cyclic and the elementary abelian models of order `p²`. -/
private theorem two_equations_transfer_prime_sq {p : ℕ} (hp : p.Prime) (hfive : 5 ≤ p)
    {A : Type} [AddCommGroup A] {x : Slots A}
    (hkill : ∀ g : A, p ^ 2 • g = 0) (hx : Equations x) :
    (∃ y : Slots (ZMod (p ^ 2)), SamePattern x y ∧ Equations y) ∧
    (∃ y : Slots (ZMod p × ZMod p), SamePattern x y ∧ Equations y) := by
  obtain ⟨q, hq, hqx⟩ := exists_pattern x
  obtain ⟨c, hc, hv⟩ := certificate_for hq
  cases c with
  | realizations q' y z w =>
    change q' = q at hc
    subst q'
    obtain ⟨⟨xC, hC, hC'⟩, ⟨xE, hE, hE'⟩⟩ := realizing_certificate_at_prime hp hfive hv
    exact ⟨⟨xC, fun i j => (hqx i j).symm.trans (hC i j), hC'⟩,
      ⟨xE, fun i j => (hqx i j).symm.trans (hE i j), hE'⟩⟩
  | collision q' i j u v scale =>
    change q' = q at hc
    subst q'
    have hscale : 0 < scale ∧ scale ≤ 4 := hv.2.1
    have hcoprime : Nat.Coprime scale (p ^ 2) := hp.coprime_pow_of_not_dvd
      (fun h => (by omega : ¬ p ≤ scale) (Nat.le_of_dvd hscale.1 h))
    exact (Collision.impossible hv hcoprime hkill hqx (pattern_fixed hq) hx).elim

private theorem extend_slots {L A : Type} (e : L ≃ A)
    {labels : Slots L} {values : Slots A} (h : SamePattern labels values) :
    ∃ f : L ≃ A, ∀ i, f (labels i) = values i := by
  classical
  let value (l : Set.range labels) := values l.property.choose
  have hval (i : Fin 6) : value ⟨labels i, i, rfl⟩ = values i :=
    (h _ _).mp (Exists.choose_spec (show ∃ j, labels j = labels i from ⟨i, rfl⟩))
  have hinj : Function.Injective value := by
    intro l m hsame
    apply Subtype.ext
    exact l.property.choose_spec.symm.trans
      (((h _ _).mpr hsame).trans m.property.choose_spec)
  have : Finite (Set.range labels) :=
    Finite.of_surjective _ (Set.codRestrict_range_surjective labels)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun l : Set.range labels => e l.val) value
    (e.injective.comp Subtype.val_injective) hinj
  exact ⟨e.trans σ, fun i => (hσ ⟨labels i, i, rfl⟩).trans (hval i)⟩

private def cellSlots {L : Type} (c d : Cell L) : Slots L :=
  ![c.1, c.2.1, c.2.2, d.1, d.2.1, d.2.2]

private theorem realizes_of_assignment {n : ℕ} {A : Type} [AddGroup A]
    (e : Label n ≃ A) (P : Filling n) {c d : Cell (Label n)}
    (hsub : P.cells ⊆ {c, d}) {y : Slots A}
    (hp : SamePattern (cellSlots c d) y) (hy : Equations y) :
    Realizes P (Multiplicative A) := by
  obtain ⟨f, hf⟩ := extend_slots e hp
  refine ⟨f.trans Multiplicative.ofAdd, ?_⟩
  intro a ha
  have hcases : a = c ∨ a = d := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub ha
  rcases hcases with hac | had
  · rw [hac]
    change f (cellSlots c d 0) + f (cellSlots c d 1) = f (cellSlots c d 2)
    simpa only [← hf 0, ← hf 1, ← hf 2] using hy.1
  · rw [had]
    change f (cellSlots c d 3) + f (cellSlots c d 4) = f (cellSlots c d 5)
    simpa only [← hf 3, ← hf 4, ← hf 5] using hy.2

private theorem transfer_pair {p : ℕ} (hp : p.Prime) (hfive : 5 ≤ p)
    (P : Filling (p ^ 2)) {G : Type} [Group G]
    (e : Label (p ^ 2) ≃ G) (he : ∀ c ∈ P.cells, e c.1 * e c.2.1 = e c.2.2)
    {c d : Cell (Label (p ^ 2))} (hc : c ∈ P.cells) (hd : d ∈ P.cells)
    (hsub : P.cells ⊆ {c, d}) (eC : Label (p ^ 2) ≃ ZMod (p ^ 2))
    (eE : Label (p ^ 2) ≃ (ZMod p × ZMod p)) :
    Realizes P (Multiplicative (ZMod (p ^ 2))) ∧
    Realizes P (Multiplicative (ZMod p × ZMod p)) := by
  have hcard : Nat.card G = p ^ 2 := by simpa using (Nat.card_congr e).symm
  have : Fact p.Prime := ⟨hp⟩
  let : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq (p := p) hcard
  let x : Slots (Additive G) := fun i => Additive.ofMul (e (cellSlots c d i))
  have hkill (g : Additive G) : p ^ 2 • g = 0 := by
    change g.toMul ^ (p ^ 2) = 1
    simpa only [hcard] using (pow_card_eq_one' (x := g.toMul))
  have hx : Equations x := ⟨he c hc, he d hd⟩
  have hpattern (i j : Fin 6) : cellSlots c d i = cellSlots c d j ↔ x i = x j :=
    (e.trans Additive.ofMul).injective.eq_iff.symm
  obtain ⟨⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩⟩ := two_equations_transfer_prime_sq hp hfive hkill hx
  exact ⟨realizes_of_assignment eC P hsub (fun i j => (hpattern i j).trans (hy i j)) hy',
    realizes_of_assignment eE P hsub (fun i j => (hpattern i j).trans (hz i j)) hz'⟩

/-- Every realizable filling with at most two specified cells has realizations
in both the cyclic and the elementary abelian groups of order `p²` for prime `p ≥ 5`. -/
private theorem at_most_two_realizes_both_prime_sq {p : ℕ} (hp : p.Prime) (hfive : 5 ≤ p)
    (P : Filling (p ^ 2)) (hsize : P.cells.card ≤ 2)
    {G : Type} [Group G] (h : Realizes P G) :
    Realizes P (Multiplicative (ZMod (p ^ 2))) ∧
    Realizes P (Multiplicative (ZMod p × ZMod p)) := by
  obtain ⟨e, he⟩ := h
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let eC : Label (p ^ 2) ≃ ZMod (p ^ 2) := (ZMod.finEquiv _).toEquiv
  obtain ⟨eE⟩ : Nonempty (Label (p ^ 2) ≃ (ZMod p × ZMod p)) :=
    Fintype.card_eq.mp (by simp [pow_two])
  have hn : P.cells.card = 0 ∨ P.cells.card = 1 ∨ P.cells.card = 2 := by omega
  rcases hn with h0 | h1 | h2
  · have hempty := Finset.card_eq_zero.mp h0
    exact ⟨⟨eC.trans Multiplicative.ofAdd, by simp [hempty]⟩,
      ⟨eE.trans Multiplicative.ofAdd, by simp [hempty]⟩⟩
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
    exact transfer_pair hp hfive P e he (c := c) (d := c)
      (by simp [hc]) (by simp [hc]) (by simp [hc]) eC eE
  · obtain ⟨c, d, _, hcd⟩ := Finset.card_eq_two.mp h2
    exact transfer_pair hp hfive P e he (c := c) (d := d)
      (by simp [hcd]) (by simp [hcd]) (by simp [hcd]) eC eE

private theorem cyclic_not_isomorphic_to_elementary_prime_sq {p : ℕ} (hp : p.Prime) :
    ¬ Nonempty (Multiplicative (ZMod (p ^ 2)) ≃* Multiplicative (ZMod p × ZMod p)) := by
  rintro ⟨e⟩
  have h : AddMonoid.exponent (ZMod (p ^ 2)) = AddMonoid.exponent (ZMod p × ZMod p) :=
    AddMonoid.exponent_eq_of_addEquiv e.toAdditive
  have heq : p ^ 2 = p := by simpa [AddMonoid.exponent_prod] using h
  have hlt : p < p ^ 2 := by
    simpa only [pow_one] using pow_lt_pow_right₀ hp.one_lt (show 1 < 2 by decide)
  exact hlt.ne heq.symm

private theorem at_most_two_does_not_identify_prime_sq {p : ℕ} (hp : p.Prime) (hfive : 5 ≤ p)
    (P : Filling (p ^ 2)) (hsize : P.cells.card ≤ 2) : ¬ Identifies P := by
  rintro ⟨⟨G, _, hG⟩, hIso⟩
  obtain ⟨hC, hE⟩ := at_most_two_realizes_both_prime_sq hp hfive P hsize hG
  exact cyclic_not_isomorphic_to_elementary_prime_sq hp (hIso _ _ hC hE)

private theorem at_most_two_does_not_identify (P : Filling 25) (hsize : P.cells.card ≤ 2) :
    ¬ Identifies P :=
  at_most_two_does_not_identify_prime_sq (p := 5) (by decide) (by decide) P hsize

theorem a_order25 : a 25 = 3 := by
  let sizes : Set ℕ := {k | ∃ P : Filling 25, Identifies P ∧ P.cells.card = k}
  have h3 : 3 ∈ sizes := ⟨threeCells, threeCells_identifies, threeCells_card⟩
  change sInf sizes = 3
  apply le_antisymm (Nat.sInf_le h3)
  obtain ⟨P, hp, hcard⟩ := Nat.sInf_mem (⟨3, h3⟩ : sizes.Nonempty)
  by_contra! h
  exact at_most_two_does_not_identify P (by omega) hp

end ChernevCayley
