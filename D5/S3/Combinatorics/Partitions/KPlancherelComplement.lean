/- GID: D5/S3/Combinatorics/Partitions/KPlancherelComplement
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherelComplement
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Labelled cyclic reversal and the stationary product for harmonic kernels. -/

import OmegaBuild.Commands
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Labelled cyclic moves and stationary weights for the finite k-Plancherel chain. -/

compile_only_with_mathlib

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

/-- Index i represents positive source row length i.val + 1. -/
abbrev Multiplicities (k : ℕ) := Fin k → ℕ

abbrev Reduced (k : ℕ) := (i : Fin k) → Fin (k - i.val)

def degree {k : ℕ} (m : Multiplicities k) : ℕ :=
  ∑ i, (i.val + 1) * m i

def rectangle {k : ℕ} (i : Fin k) : Multiplicities k :=
  fun j => if j = i then k - i.val else 0

def reduce {k : ℕ} (m : Multiplicities k) : Reduced k :=
  fun i => ⟨m i % (k - i.val), Nat.mod_lt _ (Nat.sub_pos_of_lt i.isLt)⟩

def complement {k : ℕ} (m : Reduced k) : Reduced k :=
  fun i => (m i).rev

theorem complement_value {k : ℕ} (m : Reduced k) (i : Fin k) :
    (complement m i).val = k - i.val - 1 - (m i).val := by
  change (m i).rev.val = _
  rw [Fin.val_rev]
  calc
    (k - i.val) - ((m i).val + 1) = (k - i.val) - (1 + (m i).val) := by
      rw [Nat.add_comm (m i).val 1]
    _ = k - i.val - 1 - (m i).val := (Nat.sub_sub _ _ _).symm

theorem complement_involutive {k : ℕ} :
    Function.Involutive (complement (k := k)) := by
  intro m
  funext i
  exact Fin.rev_involutive (m i)

section CyclicMoves

variable {L F : Type*} [LinearOrder L] [AddCommMonoid F]

def exchange (s : Equiv.Perm L) (i j : L) : Equiv.Perm L :=
  (Equiv.swap i j).permCongr s

def LabelledMove (s t : Equiv.Perm L) (i j : L) : Prop :=
  i < j ∧ s j = i ∧ t = exchange s i j

private theorem exchange_exchange (s : Equiv.Perm L) (i j : L) :
    exchange (exchange s i j) i j = s := by
  ext x
  simp [exchange]

private theorem exchange_symm (s : Equiv.Perm L) (i j : L) :
    (exchange s i j).symm = exchange s.symm i j := by
  rfl

private theorem LabelledMove.reverse {s t : Equiv.Perm L} {i j : L}
    (move : LabelledMove s t i j) : LabelledMove t.symm s.symm i j := by
  obtain ⟨hij, hs, ht⟩ := move
  have hit : t i = j := by
    rw [ht]
    simp [exchange, hs]
  refine ⟨hij, ?_, ?_⟩
  · rw [← hit, Equiv.symm_apply_apply]
  · rw [ht, exchange_symm, exchange_exchange]

theorem labelledMove_reverse_iff (s t : Equiv.Perm L) (i j : L) :
    LabelledMove s t i j ↔ LabelledMove t.symm s.symm i j := by
  constructor
  · exact LabelledMove.reverse
  · intro move
    simpa using move.reverse

variable [Fintype L]

noncomputable def labelledKernel (weight : L → L → F) (s t : Equiv.Perm L) : F := by
  classical
  exact ∑ label : L × L,
    if LabelledMove s t label.1 label.2 then weight label.1 label.2 else 0

theorem labelledKernel_reverse (weight : L → L → F) (s t : Equiv.Perm L) :
    labelledKernel weight s t = labelledKernel weight t.symm s.symm := by
  classical
  unfold labelledKernel
  apply Finset.sum_congr rfl
  intro label _
  rw [labelledMove_reverse_iff s t label.1 label.2]

end CyclicMoves

section FiniteKernel

variable {S F : Type*} [Fintype S] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def Stationary (P : S → S → F) (u : S → F) : Prop :=
  ∀ y, (∑ x, u x * P x y) = u y

def StationaryProbability (P : S → S → F) (u : S → F) : Prop :=
  (∀ x, 0 ≤ u x) ∧ (∑ x, u x) = 1 ∧ Stationary P u

def doob (Q : S → S → F) (h : S → F) (x y : S) : F :=
  Q x y * h y / h x

omit [IsStrictOrderedRing F] in
theorem doob_row_sum (Q : S → S → F) (h : S → F)
    (positive : ∀ x, 0 < h x) (harmonic : ∀ x, (∑ y, Q x y * h y) = h x)
    (x : S) : (∑ y, doob Q h x y) = 1 := by
  simp only [doob, ← Finset.sum_div, harmonic, div_self (positive x).ne']

omit [IsStrictOrderedRing F] in
theorem stationary_product (Q : S → S → F) (h : S → F) (c : S ≃ S)
    (positive : ∀ x, 0 < h x) (harmonic : ∀ x, (∑ y, Q x y * h y) = h x)
    (reverse : ∀ x y, Q x y = Q (c y) (c x)) :
    Stationary (doob Q h) (fun x => h x * h (c x)) := by
  classical
  intro y
  calc
    (∑ x, (h x * h (c x)) * doob Q h x y) =
        ∑ x, h y * (Q (c y) (c x) * h (c x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [doob, reverse x y]
      field_simp [(positive x).ne']
    _ = ∑ x, h y * (Q (c y) x * h x) :=
      c.sum_comp (fun x => h y * (Q (c y) x * h x))
    _ = h y * h (c y) := by rw [← Finset.mul_sum, harmonic]

private theorem stationary_proportional [Nonempty S] (P : S → S → F) (w u : S → F)
    (nonnegative : ∀ x y, 0 ≤ P x y) (positive : ∀ x, 0 < w x)
    (connected : ∀ x y, Relation.ReflTransGen (fun a b => 0 < P a b) x y)
    (hw : Stationary P w) (hu : Stationary P u) :
    ∃ m, ∀ x, u x = m * w x := by
  classical
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ
    (fun x => u x / w x) Finset.univ_nonempty
  let m := u t / w t
  have bound (x : S) : u x ≤ m * w x :=
    (div_le_iff₀ (positive x)).mp (ht x (Finset.mem_univ x))
  have equalityAtMax : u t = m * w t := (div_mul_cancel₀ _ (positive t).ne').symm
  have propagate (x y : S) (hxy : 0 < P x y) (hy : u y = m * w y) :
      u x = m * w x := by
    have nonnegTerm (z : S) : 0 ≤ (m * w z - u z) * P z y :=
      mul_nonneg (sub_nonneg.mpr (bound z)) (nonnegative z y)
    have scaled : (∑ z, (m * w z) * P z y) = m * w y := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hw y]
    have zeroSum : (∑ z, (m * w z - u z) * P z y) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, scaled, hu y, hy, sub_self]
    have leSum := Finset.single_le_sum (f := fun z => (m * w z - u z) * P z y)
      (fun z _ => nonnegTerm z) (Finset.mem_univ x)
    have termZero : (m * w x - u x) * P x y = 0 :=
      le_antisymm (by simpa only [zeroSum] using leSum) (nonnegTerm x)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp termZero).resolve_right hxy.ne')).symm
  refine ⟨m, fun x => ?_⟩
  refine Relation.ReflTransGen.head_induction_on
    (motive := fun a _ => u a = m * w a) (connected x t) equalityAtMax ?_
  intro a b hab _ hb
  exact propagate a b hab hb

theorem unique_normalized_product [Nonempty S] (Q : S → S → F) (h : S → F) (c : S ≃ S)
    (involutive : Function.Involutive c)
    (nonnegative : ∀ x y, 0 ≤ Q x y) (positive : ∀ x, 0 < h x)
    (harmonic : ∀ x, (∑ y, Q x y * h y) = h x)
    (reverse : ∀ x y, Q x y = Q (c y) (c x))
    (connected : ∀ x y, Relation.ReflTransGen (fun a b => 0 < doob Q h a b) x y) :
    let w := fun x => h x * h (c x)
    let Z := ∑ x, w x
    let π := fun x => w x / Z
    StationaryProbability (doob Q h) π ∧
      (∀ u, StationaryProbability (doob Q h) u → u = π) ∧
      (∀ x, π (c x) = π x) := by
  classical
  dsimp only
  let w := fun x => h x * h (c x)
  let Z := ∑ x, w x
  change StationaryProbability (doob Q h) (fun x => w x / Z) ∧
    (∀ u, StationaryProbability (doob Q h) u → u = fun x => w x / Z) ∧
    (∀ x, w (c x) / Z = w x / Z)
  have wp (x : S) : 0 < w x := mul_pos (positive x) (positive (c x))
  have Zp : 0 < Z := Finset.sum_pos (fun x _ => wp x) Finset.univ_nonempty
  have Pn (x y : S) : 0 ≤ doob Q h x y :=
    div_nonneg (mul_nonneg (nonnegative x y) (positive y).le) (positive x).le
  have ws : Stationary (doob Q h) w :=
    stationary_product Q h c positive harmonic reverse
  refine ⟨⟨fun x => div_nonneg (wp x).le Zp.le, ?_, ?_⟩, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self Zp.ne'
  · intro y
    calc
      (∑ x, (w x / Z) * doob Q h x y) = ∑ x, (w x * doob Q h x y) / Z := by
        apply Finset.sum_congr rfl
        intro x _
        field_simp [Zp.ne'] <;> ring
      _ = w y / Z := by rw [← Finset.sum_div, ws y]
  · intro u hu
    obtain ⟨m, hm⟩ := stationary_proportional _ _ _ Pn wp connected ws hu.2.2
    have hmass : m * Z = 1 := by
      change m * (∑ x, w x) = 1
      rw [Finset.mul_sum]
      simpa only [← hm] using hu.2.1
    have hm' : m = 1 / Z := (eq_div_iff Zp.ne').mpr hmass
    funext x
    calc
      u x = (1 / Z) * w x := by rw [hm x, hm']
      _ = w x / Z := by simp [div_eq_mul_inv, mul_comm]
  · intro x
    simp only [w, involutive x, mul_comm (h (c x)) (h x)]

end FiniteKernel

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
