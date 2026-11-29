/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/BinaryTowerHeapAgreement
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/BinaryTowerHeapAgreement
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Prove sharp heap agreement bounds for compatible towers of binary relabelings. -/

module

import OmegaBuild.Commands
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.FinEnum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Heap agreement in compatible binary towers

On `BitVec m`, subtraction and addition compute the cyclic heap modulo `2^m`,
while bitwise XOR computes the heap of the elementary abelian group.
-/

compile_only_with_mathlib

public section

namespace D5.S3.FiniteGroups.HeapDiscrepancy.BinaryTowerHeapAgreement

open BitVec Finset

/-- The low bits of an input and its relabeling commute with the adjacent projections. -/
@[expose] def Compatible {m : ℕ} (q : BitVec m → BitVec m)
    (Q : BitVec (m + 1) → BitVec (m + 1)) : Prop :=
  ∀ x, (Q x).setWidth m = q (x.setWidth m)

/-- Each pair of words with the same lower bits has distinct images. -/
@[expose] def SeparatesFibers {m : ℕ} (Q : BitVec (m + 1) → BitVec (m + 1)) : Prop :=
  ∀ x : BitVec m, Q (cons true x) ≠ Q (cons false x)

private theorem separatesFibers_of_injective {m : ℕ} {Q : BitVec (m + 1) → BitVec (m + 1)}
    (hQ : Function.Injective Q) : SeparatesFibers Q := by
  intro x he
  simpa using congrArg BitVec.msb (hQ he)

private abbrev Triples (α : Type) := α × α × α

private noncomputable def satisfying {α : Type} [Fintype α] (P : α → Prop) : Finset α :=
  @Finset.filter α P (fun a => Classical.propDecidable (P a)) univ

private noncomputable def count {α : Type} [Fintype α] (P : α → Prop) : ℕ :=
  (satisfying P).card

private def agrees {m : ℕ} (q : BitVec m → BitVec m) (t : Triples (BitVec m)) : Prop :=
  q (t.1 - t.2.1 + t.2.2) = q t.1 ^^^ q t.2.1 ^^^ q t.2.2

private instance {m : ℕ} (q : BitVec m → BitVec m) (t : Triples (BitVec m)) :
    Decidable (agrees q t) := by
  unfold agrees
  infer_instance

/-- The number of ordered triples preserving the cyclic heap as the XOR heap. -/
@[expose] def agreementCount {m : ℕ} (q : BitVec m → BitVec m) : ℕ :=
  ((univ : Finset (BitVec m × BitVec m × BitVec m)).filter (fun t =>
    q (t.1 - t.2.1 + t.2.2) = q t.1 ^^^ q t.2.1 ^^^ q t.2.2)).card

private theorem count_eq_filter {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    count P = (univ.filter P).card := by
  unfold count
  congr 1
  ext a
  simp [satisfying]

private theorem count_congr {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    {P : α → Prop} {Q : β → Prop} (h : ∀ a, P a ↔ Q (e a)) : count P = count Q := by
  classical
  apply card_equiv e
  simpa only [satisfying, mem_filter, mem_univ, true_and] using h

private theorem count_prod {α β : Type} [Fintype α] [Fintype β] (P : α → β → Prop) :
    count (fun t : α × β => P t.1 t.2) = ∑ a : α, count (P a) := by
  simp only [count, satisfying, Finset.card_filter, Fintype.sum_prod_type]

private theorem count_true {α : Type} [Fintype α] : count (fun _ : α => True) = Fintype.card α := by
  simp [count, satisfying]

private theorem count_false {α : Type} [Fintype α] : count (fun _ : α => False) = 0 := by
  simp [count, satisfying]

private def rawHeap {m : ℕ} (x y z : BitVec m) : ℤ := (x.toNat : ℤ) - y.toNat + z.toNat

/-- The cyclic heap on words is the integer heap reduced modulo the word size. -/
private theorem heap_eq_ofInt {m : ℕ} (x y z : BitVec m) :
    x - y + z = BitVec.ofInt m (rawHeap x y z) := by
  simp [rawHeap, Int.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]

private def signedCarry {m : ℕ} (x y z : BitVec m) : ℤ := rawHeap x y z / (2 : ℤ) ^ m

private theorem heap_decomposition {m : ℕ} (x y z : BitVec m) :
    rawHeap x y z = ((x - y + z).toNat : ℤ) + (2 : ℤ) ^ m * signedCarry x y z := by
  have hp : (0 : ℤ) < 2 ^ m := by positivity
  rw [heap_eq_ofInt, BitVec.toNat_ofInt, Int.natCast_pow, Nat.cast_ofNat,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp))]
  exact (Int.emod_add_mul_ediv ..).symm

private theorem signedCarry_range {m : ℕ} (x y z : BitVec m) :
    -1 ≤ signedCarry x y z ∧ signedCarry x y z ≤ 1 := by
  have hp : (0 : ℤ) < 2 ^ m := by positivity
  have hx : (x.toNat : ℤ) < 2 ^ m := by exact_mod_cast x.isLt
  have hy : (y.toNat : ℤ) < 2 ^ m := by exact_mod_cast y.isLt
  have hz : (z.toNat : ℤ) < 2 ^ m := by exact_mod_cast z.isLt
  unfold signedCarry
  rw [Int.le_ediv_iff_mul_le hp, Int.ediv_le_iff_le_mul hp]
  unfold rawHeap
  omega

private def step (k : ℤ) (a b c : Bool) : ℤ :=
  (a.toNat : ℤ) - b.toNat + c.toNat + k

private theorem rawHeap_cons {m : ℕ} (x y z : BitVec m) (a b c : Bool) :
    rawHeap (cons a x) (cons b y) (cons c z) =
      ((x - y + z).toNat : ℤ) + (2 : ℤ) ^ m *
        (step (signedCarry x y z) a b c) := by
  simp only [rawHeap, BitVec.toNat_cons', Nat.shiftLeft_eq, Int.natCast_add, Int.natCast_mul,
    Int.natCast_pow, Nat.cast_ofNat]
  have h := heap_decomposition x y z
  unfold rawHeap at h
  unfold step
  linear_combination h

private def parity (k : ℤ) : Bool := decide (k % 2 = 1)

private theorem parity_toNat (k : ℤ) : ((parity k).toNat : ℤ) = k % 2 := by
  unfold parity
  by_cases h : k % 2 = 1
  · simp [h]
  · simp [h]
    omega

private theorem heap_cons {m : ℕ} (x y z : BitVec m) (a b c : Bool) :
    cons a x - cons b y + cons c z =
      cons (parity (step (signedCarry x y z) a b c)) (x - y + z) := by
  let k : ℤ := step (signedCarry x y z) a b c
  let h : ℤ := 2 ^ m
  let v : ℤ := (x - y + z).toNat
  have hh : 0 < h := by dsimp [h]; positivity
  have hv₀ : 0 ≤ v := by dsimp [v]; omega
  have hv : v < h := by
    dsimp [v, h]
    exact_mod_cast (x - y + z).isLt
  apply BitVec.eq_of_toNat_eq
  rw [heap_eq_ofInt, rawHeap_cons, BitVec.toNat_ofInt]
  have hr : v + h * k = (v + h * (k % 2)) + (k / 2) * (h * 2) := by
    linear_combination h * (Int.emod_add_mul_ediv k 2).symm
  have hm : 0 ≤ v + h * (k % 2) ∧ v + h * (k % 2) < h * 2 := by
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hk with hk | hk <;> rw [hk] <;> simp <;> omega
  change ((v + h * k) % (2 : ℤ) ^ (m + 1)).toNat = _
  rw [pow_succ, hr, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hm.1 hm.2]
  apply Int.ofNat_inj.mp
  simp only [Int.toNat_of_nonneg hm.1, BitVec.toNat_cons', Nat.shiftLeft_eq, Int.natCast_add,
    Int.natCast_mul, Int.natCast_pow, Nat.cast_ofNat, parity_toNat]
  change v + h * (k % 2) = k % 2 * h + v
  ring

private theorem signedCarry_cons {m : ℕ} (x y z : BitVec m) (a b c : Bool) :
    signedCarry (cons a x) (cons b y) (cons c z) =
      (step (signedCarry x y z) a b c) / 2 := by
  let k : ℤ := step (signedCarry x y z) a b c
  let h : ℤ := 2 ^ m
  let v : ℤ := (x - y + z).toNat
  have hh : 0 < h := by dsimp [h]; positivity
  have hv₀ : 0 ≤ v := by dsimp [v]; omega
  have hv : v < h := by
    dsimp [v, h]
    exact_mod_cast (x - y + z).isLt
  unfold signedCarry at ⊢
  rw [rawHeap_cons, pow_succ]
  change (v + h * k) / (h * 2) = k / 2
  rw [Int.ediv_mul_of_nonneg (by omega)]
  congr 1
  rw [Int.mul_comm h k, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hv₀ hv,
    zero_add]

private theorem parity_step (k : ℤ) (a b c : Bool) :
    parity (step k a b c) = (a ^^ b ^^ c ^^ parity k) := by
  by_cases hk : k % 2 = 1
  all_goals
    cases a <;> cases b <;> cases c <;>
      simp [step, parity, hk, show (k + 1) % 2 = 1 ↔ ¬ k % 2 = 1 by omega,
        add_comm]
  all_goals omega

private theorem cons_eq_iff {m : ℕ} {a b : Bool} {x y : BitVec m} :
    cons a x = cons b y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg BitVec.msb h, by simpa using congrArg (setWidth m) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private def fiberSwitch {m : ℕ} (Q : BitVec (m + 1) → BitVec (m + 1)) (x : BitVec m) :
    Bool := (Q (cons false x)).msb

private theorem map_cons {m : ℕ} {q : BitVec m → BitVec m}
    {Q : BitVec (m + 1) → BitVec (m + 1)}
    (h : Compatible q Q) (hQ : SeparatesFibers Q) (x : BitVec m) (a : Bool) :
    Q (cons a x) = cons (a ^^ fiberSwitch Q x) (q x) := by
  have hl (b : Bool) : (Q (cons b x)).setWidth m = q x := by
    simpa only [BitVec.setWidth_cons] using h (cons b x)
  have hm : (Q (cons true x)).msb ≠ (Q (cons false x)).msb := by
    intro he
    have he' : Q (cons true x) = Q (cons false x) := by
      rw [← BitVec.cons_msb_setWidth (Q (cons true x)),
        ← BitVec.cons_msb_setWidth (Q (cons false x)), hl true, hl false, he]
    exact hQ x he'
  rw [← BitVec.cons_msb_setWidth (Q (cons a x)), hl a, cons_eq_iff]
  refine ⟨?_, rfl⟩
  cases a
  · simp [fiberSwitch]
  · simp only [fiberSwitch]
    revert hm
    cases (Q (cons true x)).msb <;> cases (Q (cons false x)).msb <;> decide

private def extendTriple {m : ℕ} (t : Triples (BitVec m)) (w : Triples Bool) :
    Triples (BitVec (m + 1)) :=
  (cons w.1 t.1, cons w.2.1 t.2.1, cons w.2.2 t.2.2)

private def tripleSplit (m : ℕ) :
    Triples (BitVec (m + 1)) ≃ Triples (BitVec m) × Triples Bool where
  toFun t := ((t.1.setWidth m, t.2.1.setWidth m, t.2.2.setWidth m), (t.1.msb, t.2.1.msb, t.2.2.msb))
  invFun p := extendTriple p.1 p.2
  left_inv t := by simp [extendTriple]
  right_inv p := by simp [extendTriple]

private theorem agreementCount_sum {m : ℕ} (Q : BitVec (m + 1) → BitVec (m + 1)) :
    agreementCount Q =
      ∑ t : Triples (BitVec m), count (fun w => agrees Q (extendTriple t w)) := by
  rw [show agreementCount Q = count (agrees Q) from (count_eq_filter (agrees Q)).symm]
  rw [count_congr (tripleSplit m) (Q := fun p => agrees Q
    (extendTriple p.1 p.2)), count_prod (fun t w => agrees Q (extendTriple t w))]
  intro t
  change agrees Q t ↔ agrees Q ((tripleSplit m).symm ((tripleSplit m) t))
  rw [Equiv.symm_apply_apply]

private def switchXor {m : ℕ} (f : BitVec m → Bool) (t : Triples (BitVec m)) : Bool :=
  f t.1 ^^ f t.2.1 ^^ f t.2.2 ^^ f (t.1 - t.2.1 + t.2.2)

-- Each of the three highest input bits occurs on both sides of the XOR comparison.
private theorem agree_cons {m : ℕ} {q : BitVec m → BitVec m}
    {Q : BitVec (m + 1) → BitVec (m + 1)}
    (h : Compatible q Q) (hQ : SeparatesFibers Q) (t : Triples (BitVec m)) (w : Triples Bool) :
    agrees Q (extendTriple t w) ↔ agrees q t ∧
      parity (signedCarry t.1 t.2.1 t.2.2) = switchXor (fiberSwitch Q) t := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨a, b, c⟩ := w
  simp only [agrees, extendTriple, heap_cons, map_cons h hQ, BitVec.cons_xor_cons,
    cons_eq_iff, parity_step, switchXor]
  rw [_root_.and_comm]
  refine and_congr_right fun _ => ?_
  let s := a ^^ b ^^ c
  let v := (x - y + z)
  change (((s ^^ parity (signedCarry x y z)) ^^ fiberSwitch Q v) =
    ((a ^^ fiberSwitch Q x) ^^ (b ^^ fiberSwitch Q y) ^^ (c ^^ fiberSwitch Q z))) ↔
    parity (signedCarry x y z) =
      (fiberSwitch Q x ^^ fiberSwitch Q y ^^ fiberSwitch Q z ^^ fiberSwitch Q v)
  rw [Bool.xor_assoc]
  have he : ((a ^^ fiberSwitch Q x) ^^ (b ^^ fiberSwitch Q y) ^^ (c ^^ fiberSwitch Q z)) =
      (s ^^ (fiberSwitch Q x ^^ fiberSwitch Q y ^^ fiberSwitch Q z)) := by
    unfold s
    simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
  rw [he, Bool.xor_right_inj]
  generalize parity (signedCarry x y z) = p, fiberSwitch Q v = r
  generalize (fiberSwitch Q x ^^ fiberSwitch Q y ^^ fiberSwitch Q z) = u
  cases p <;> cases r <;> cases u <;> decide

private def highAgrees {m : ℕ} (Q : BitVec (m + 1) → BitVec (m + 1))
    (t : Triples (BitVec m)) : Prop :=
  parity (signedCarry t.1 t.2.1 t.2.2) = switchXor (fiberSwitch Q) t

private instance {m : ℕ} (Q : BitVec (m + 1) → BitVec (m + 1)) (t : Triples (BitVec m)) :
    Decidable (highAgrees Q t) := by
  unfold highAgrees
  infer_instance

private theorem card_triples_bool : Fintype.card (Triples Bool) = 8 := by decide

private theorem count_constant_bool (P : Prop) [Decidable P] :
    count (fun _ : Triples Bool => P) = if P then 8 else 0 := by
  by_cases h : P
  · simpa only [h, ite_true, count_true] using card_triples_bool
  · simp only [h, ite_false, count_false]

private noncomputable def fiberCount {m : ℕ} (Q : BitVec (m + 1) → BitVec (m + 1))
    (t : Triples (BitVec m)) : ℕ :=
  count (fun w => agrees Q (extendTriple t w))

private theorem fiberCount_eq {m : ℕ} {q : BitVec m → BitVec m}
    {Q : BitVec (m + 1) → BitVec (m + 1)}
    (h : Compatible q Q) (hQ : SeparatesFibers Q) (t : Triples (BitVec m)) :
    fiberCount Q t = if agrees q t ∧ highAgrees Q t then 8 else 0 := by
  exact (count_congr (Equiv.refl _) (fun w => agree_cons h hQ t w)).trans
    (count_constant_bool _)

private theorem sum_extend {m : ℕ} (F : Triples (BitVec (m + 1)) → ℕ) :
    (∑ t, F t) = ∑ t : Triples (BitVec m), ∑ w : Triples Bool, F (extendTriple t w) := by
  rw [← (tripleSplit m).symm.sum_comp F]
  exact Fintype.sum_prod_type (fun p => F ((tripleSplit m).symm p))

private def affine (i j l n : Bool) (w : Triples Bool) : Bool :=
  i ^^ (j && w.1) ^^ (l && w.2.1) ^^ (n && w.2.2)

private def carryBit (k : ℤ) (w : Triples Bool) : Bool :=
  parity (step k w.1 w.2.1 w.2.2 / 2)

-- Check the sixteen affine functions on three bits for each of the three incoming carries.
private theorem carry_affine_counts (k : ℤ) (hk : -1 ≤ k ∧ k ≤ 1) (i j l n : Bool) :
    count (fun w => carryBit k w = affine i j l n w) ∈ ({2, 4, 6} : Finset ℕ) := by
  rw [count_eq_filter]
  have hk' : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl | rfl <;> cases i <;> cases j <;> cases l <;> cases n <;> decide

private theorem carry_zero_count :
    count (fun w => carryBit 0 w = false) = 6 := by
  rw [count_eq_filter]
  decide

private theorem xor_four_switches_affine (f g h j : Bool → Bool) (p : Bool) :
    ∃ i₀ i₁ i₂ i₃, ∀ w : Triples Bool,
      (f w.1 ^^ g w.2.1 ^^ h w.2.2 ^^ j (w.1 ^^ w.2.1 ^^ w.2.2 ^^ p)) =
        affine i₀ i₁ i₂ i₃ w := by
  let delta (s : Bool → Bool) := s false ^^ s true
  have unary (s : Bool → Bool) (a : Bool) : s a = (s false ^^ (delta s && a)) := by
    cases a
    · simp
    · simp only [Bool.and_true, delta, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  refine ⟨f false ^^ g false ^^ h false ^^ j false ^^ (delta j && p),
    delta f ^^ delta j, delta g ^^ delta j, delta h ^^ delta j, ?_⟩
  rintro ⟨a, b, c⟩
  simp only [affine, Bool.and_xor_distrib_right]
  rw [unary f a, unary g b, unary h c, unary j (a ^^ b ^^ c ^^ p)]
  rw [Bool.and_xor_distrib_left (delta j) (a ^^ b ^^ c) p,
    Bool.and_xor_distrib_left (delta j) (a ^^ b) c, Bool.and_xor_distrib_left (delta j) a b]
  let : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
  let : Std.Associative Bool.xor := ⟨Bool.xor_assoc⟩
  ac_rfl

private theorem highAgreement_block_counts {m : ℕ}
    (Q : BitVec (m + 2) → BitVec (m + 2)) (t : Triples (BitVec m)) :
    count (fun w => highAgrees Q (extendTriple t w)) ∈ ({2, 4, 6} : Finset ℕ) := by
  obtain ⟨x, y, z⟩ := t
  let v := x - y + z
  let k := signedCarry x y z
  let f (r : BitVec m) (a : Bool) := fiberSwitch Q (cons a r)
  obtain ⟨i₀, i₁, i₂, i₃, h⟩ := xor_four_switches_affine (f x) (f y) (f z) (f v) (parity k)
  have hc := count_congr (Equiv.refl (Triples Bool))
    (P := fun w => highAgrees Q (extendTriple (x, y, z) w))
    (Q := fun w => carryBit k w = affine i₀ i₁ i₂ i₃ w) (by
      rintro ⟨a, b, c⟩
      simp only [Equiv.refl_apply, highAgrees, extendTriple, signedCarry_cons, switchXor, heap_cons,
        parity_step, carryBit]
      exact iff_of_eq (congrArg (fun w => (parity (step k a b c / 2) = w)) (h (a, b, c))))
  rw [hc]
  exact carry_affine_counts k (signedCarry_range x y z) i₀ i₁ i₂ i₃

private theorem sum_eight_ite (P : Triples Bool → Prop) [DecidablePred P] :
    (∑ w : Triples Bool, if P w then 8 else 0) = 8 * count P := by
  rw [count_eq_filter, Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : P w <;> simp [hw]

-- An agreeing middle triple contributes all eight choices of the newest bits, or zero.
private theorem sum_fiberCount_block {m : ℕ} {q : BitVec m → BitVec m}
    {Q : BitVec (m + 1) → BitVec (m + 1)} {R : BitVec (m + 2) → BitVec (m + 2)}
    (h : Compatible q Q) (hQ : SeparatesFibers Q)
    (h' : Compatible Q R) (hR : SeparatesFibers R) (t : Triples (BitVec m)) :
    (∑ w : Triples Bool, fiberCount R (extendTriple t w)) =
      if agrees q t ∧ highAgrees Q t
        then 8 * count (fun w => highAgrees R (extendTriple t w))
        else 0 := by
  simp only [fiberCount_eq h' hR]
  by_cases ht : agrees q t ∧ highAgrees Q t
  · rw [ite_eq_left ht, ← sum_eight_ite]
    apply Finset.sum_congr rfl
    intro w _
    simp [(agree_cons h hQ t w).2 ht]
  · rw [ite_eq_right ht]
    apply Finset.sum_eq_zero
    intro w _
    have hn : ¬ agrees Q (extendTriple t w) := fun hw => ht ((agree_cons h hQ t w).1 hw)
    simp [hn]

private theorem unary_table (f : Bool → Bool) :
    f = fun a => if a then f true else f false := by funext a; cases a <;> rfl

private theorem left_pair_count (f g : Bool → Bool) :
    count (fun w : Triples Bool => carryBit 0 w =
      (f w.1 ^^ f w.2.1 ^^ g w.2.2 ^^ g (w.1 ^^ w.2.1 ^^ w.2.2))) = 6 := by
  rw [count_eq_filter]
  conv_lhs => rw [unary_table f, unary_table g]
  generalize f true = a
  generalize f false = b
  generalize g true = c
  generalize g false = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem right_pair_count (f g : Bool → Bool) :
    count (fun w : Triples Bool => carryBit 0 w =
      (f w.1 ^^ g w.2.1 ^^ g w.2.2 ^^ f (w.1 ^^ w.2.1 ^^ w.2.2))) = 6 := by
  rw [count_eq_filter]
  conv_lhs => rw [unary_table f, unary_table g]
  generalize f true = a
  generalize f false = b
  generalize g true = c
  generalize g false = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem forced_heads {m : ℕ} (R : BitVec (m+2) → BitVec (m+2))
    (x y z : BitVec m) (forced : x = y ∨ y = z) :
    count (fun w => highAgrees R (extendTriple (x,y,z) w)) = 6 := by
  let f (r : BitVec m) (a : Bool) := fiberSwitch R (cons a r)
  have hk : signedCarry x y z = 0 := by
    have hx : (x.toNat : ℤ) < 2 ^ m := by exact_mod_cast x.isLt
    have hz : (z.toNat : ℤ) < 2 ^ m := by exact_mod_cast z.isLt
    rcases forced with rfl | rfl <;> simp [signedCarry, rawHeap, Int.ediv_eq_zero_of_lt, *]
  have congruence := count_congr (Equiv.refl (Triples Bool))
    (P := fun w => highAgrees R (extendTriple (x,y,z) w))
    (Q := fun w => carryBit 0 w = (f x w.1 ^^ f y w.2.1 ^^ f z w.2.2 ^^
      f (x-y+z) (w.1 ^^ w.2.1 ^^ w.2.2))) (by
      rintro ⟨a,b,c⟩
      simp only [Equiv.refl_apply, highAgrees, extendTriple, signedCarry_cons, switchXor,
        heap_cons, hk, parity_step, carryBit, f, show parity 0 = false by decide, Bool.xor_false])
  rw [congruence]
  rcases forced with rfl | rfl
  · simpa using left_pair_count (f x) (f z)
  · simpa [BitVec.sub_add_cancel] using right_pair_count (f x) (f y)

private theorem forced_low {m : ℕ} (q : BitVec m → BitVec m)
    (Q : BitVec (m+1) → BitVec (m+1)) (x y z : BitVec m) (forced : x = y ∨ y = z) :
    agrees q (x,y,z) ∧ highAgrees Q (x,y,z) := by
  have hx : (x.toNat : ℤ) < 2 ^ m := by exact_mod_cast x.isLt
  have hz : (z.toNat : ℤ) < 2 ^ m := by exact_mod_cast z.isLt
  rcases forced with rfl | rfl <;>
    simp [agrees, highAgrees, signedCarry, rawHeap, switchXor, BitVec.sub_add_cancel,
      Int.ediv_eq_zero_of_lt, *, parity, BitVec.xor_assoc]

private theorem forced_total (m : ℕ) :
    (∑ t : Triples (BitVec m), if t.1=t.2.1 ∨ t.2.1=t.2.2 then 32 else 0) =
      32 * (2 * (2 ^ m) ^ 2 - 2 ^ m) := by
  let N := 2 ^ m
  have hcard : Fintype.card (BitVec m) = N := (FinEnum.card_eq_fintypeCard).symm
  have hN : 0 < N := Nat.pow_pos (by decide)
  have hz (x y : BitVec m) :
      (∑ z : BitVec m, if x=y ∨ y=z then 32 else 0) = if x=y then 32*N else 32 := by
    by_cases h : x=y
    · simp [h, hcard, mul_comm]
    · simp [h]
  have hy (x : BitVec m) :
      (∑ y : BitVec m, if x=y then 32*N else 32) = (N-1)*32 + 32*N := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    simp only [ite_true]
    have he : (∑ y ∈ (Finset.univ.erase x), if x=y then 32*N else 32) =
        ∑ _y ∈ (Finset.univ.erase x), 32 := by
      apply Finset.sum_congr rfl
      intro y h
      exact ite_eq_right (Ne.symm (Finset.ne_of_mem_erase h))
    simp [he,hcard]
  simp only [Fintype.sum_prod_type, hz, hy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hcard]
  change N*((N-1)*32+32*N) = 32*(2*N^2-N)
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  rw [ha]
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  rw [Nat.mul_sub]
  apply Nat.eq_sub_of_add_eq
  ring


/-- Two compatible fiber-separating lifts gain at least two agreements per middle
    agreement and another 32 for every low triple with a repeated adjacent pair. -/
theorem agreementCount_succ_bounds {m : ℕ} {q : BitVec m → BitVec m}
    {Q : BitVec (m + 1) → BitVec (m + 1)} {R : BitVec (m + 2) → BitVec (m + 2)}
    (h : Compatible q Q) (h' : Compatible Q R) (hQ : SeparatesFibers Q)
    (hR : SeparatesFibers R) :
    agreementCount R ∈ Set.Icc
      (2 * agreementCount Q + 32 * (2 * (2 ^ m) ^ 2 - 2 ^ m)) (6 * agreementCount Q) := by
  have block (t : Triples (BitVec m)) :
      (∑ w : Triples Bool, fiberCount R (extendTriple t w)) ∈
        Set.Icc (2 * fiberCount Q t + if t.1=t.2.1 ∨ t.2.1=t.2.2 then 32 else 0)
          (6 * fiberCount Q t) := by
    rcases t with ⟨x,y,z⟩
    rw [sum_fiberCount_block h hQ h' hR, fiberCount_eq h hQ]
    change _ ∈ Set.Icc (_ + if x=y ∨ y=z then 32 else 0) _
    by_cases forced : x=y ∨ y=z
    · rw [ite_eq_left forced, ite_eq_left (forced_low q Q x y z forced), forced_heads R x y z forced]
      rw [ite_eq_left (forced_low q Q x y z forced)]
      decide
    · rw [ite_eq_right forced, Nat.add_zero]
      by_cases ht : agrees q (x,y,z) ∧ highAgrees Q (x,y,z)
      · simp only [ite_eq_left ht, Set.mem_Icc]
        have hb := highAgreement_block_counts R (x,y,z)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        omega
      · simp [ht]
  rw [agreementCount_sum R, agreementCount_sum Q]
  change (∑ t, fiberCount R t) ∈ Set.Icc
    (2 * ∑ t, fiberCount Q t + 32 * (2 * (2 ^ m) ^ 2 - 2 ^ m)) (6 * ∑ t, fiberCount Q t)
  rw [sum_extend (fiberCount R), Finset.mul_sum, Finset.mul_sum, ← forced_total m,
    ← Finset.sum_add_distrib]
  exact ⟨Finset.sum_le_sum fun t _ => (block t).1, Finset.sum_le_sum fun t _ => (block t).2⟩

private theorem signedCarry_zero_width (t : Triples (BitVec 0)) :
    signedCarry t.1 t.2.1 t.2.2 = 0 := by
  rw [BitVec.eq_nil t.1, BitVec.eq_nil t.2.1, BitVec.eq_nil t.2.2]
  decide

private theorem agrees_zero_width (q : BitVec 0 → BitVec 0) (t : Triples (BitVec 0)) :
    agrees q t := by
  unfold agrees
  exact Subsingleton.elim _ _

/-- Every injective relabeling of the two-element cyclic group preserves all eight triples. -/
private theorem agreementCount_one (Q : BitVec 1 → BitVec 1) (hQ : Function.Injective Q) :
    agreementCount Q = 8 := by
  have h : Compatible (id : BitVec 0 → BitVec 0) Q :=
    fun _ => Subsingleton.elim _ _
  rw [agreementCount_sum Q]
  change (∑ t : Triples (BitVec 0), fiberCount Q t) = 8
  have hf (t : Triples (BitVec 0)) : fiberCount Q t = 8 := by
    rw [fiberCount_eq h (separatesFibers_of_injective hQ), ite_eq_left]
    refine ⟨agrees_zero_width _ _, ?_⟩
    unfold highAgrees switchXor
    rw [signedCarry_zero_width]
    rw [BitVec.eq_nil t.1, BitVec.eq_nil t.2.1, BitVec.eq_nil t.2.2,
      BitVec.eq_nil (BitVec.nil - BitVec.nil + BitVec.nil)]
    generalize fiberSwitch Q BitVec.nil = b
    cases b <;> decide
  have hcard : Fintype.card (Triples (BitVec 0)) = 1 := by decide
  simp [hf, hcard]

-- Mark each of the four labels appearing an odd number of times in the comparison.
private def lowClass (x y z : BitVec 2) : BitVec 4 :=
  let bit (a : BitVec 2) : BitVec 4 := 1 <<< a.toNat
  bit x ^^^ bit y ^^^ bit z ^^^ bit (x - y + z)

private def hitsLow (e₀ e₁ s : Bool) (k : BitVec 4) : Bool :=
  if k = 5 then e₀ else if k = 10 then e₁ else if k = 15 then s else true

private def hitsHigh (c₀ c₁ c : Bool) (k : BitVec 4) : Bool :=
  if k = 5 then c₀ else if k = 10 then c₁ else if k = 15 then c else false

private def fourTable {α : Type} (a b c d : α) (x : BitVec 2) : α :=
  if x = 0 then a else if x = 1 then b else if x = 2 then c else d

private theorem fourTable_eta {α : Type} (f : BitVec 2 → α) :
    f = fourTable (f 0) (f 1) (f 2) (f 3) := by
  funext x
  fin_cases x <;> rfl

private theorem low_code (q : BitVec 2 → BitVec 2) (t : Triples (BitVec 2)) :
    agrees q t ↔ hitsLow (q 0 == q 2) (q 1 == q 3)
      (q 3 == (q 0 ^^^ q 1 ^^^ q 2)) (lowClass t.1 t.2.1 t.2.2) := by
  conv_lhs => rw [fourTable_eta q]
  generalize q 0 = a
  generalize q 1 = b
  generalize q 2 = c
  generalize q 3 = d
  revert t a b c d
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 1000000 in
  decide

private theorem high_code (f : BitVec 2 → Bool) (t : Triples (BitVec 2)) :
    switchXor f t = hitsHigh (f 0 ^^ f 2) (f 1 ^^ f 3)
      (f 0 ^^ f 1 ^^ f 2 ^^ f 3) (lowClass t.1 t.2.1 t.2.2) := by
  conv_lhs => rw [fourTable_eta f]
  generalize f 0 = a
  generalize f 1 = b
  generalize f 2 = c
  generalize f 3 = d
  revert t a b c d
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 1000000 in
  decide

private def fourScore (e₀ e₁ s : Bool) : ℕ :=
  32 + 8 * e₀.toNat + 8 * e₁.toNat + 16 * s.toNat

private theorem four_count_table (e₀ e₁ s : Bool) :
    (univ.filter fun t : Triples (BitVec 2) =>
      hitsLow e₀ e₁ s (lowClass t.1 t.2.1 t.2.2)).card = fourScore e₀ e₁ s := by
  cases e₀ <;> cases e₁ <;> cases s <;> decide

private theorem eight_count_table (e₀ e₁ s c₀ c₁ c : Bool) :
    (∑ t : Triples (BitVec 2), if hitsLow e₀ e₁ s (lowClass t.1 t.2.1 t.2.2) ∧
      parity (signedCarry t.1 t.2.1 t.2.2) = hitsHigh c₀ c₁ c (lowClass t.1 t.2.1 t.2.2)
      then 8 else 0) = 4 * fourScore e₀ e₁ s + 96 := by
  revert e₀ e₁ s c₀ c₁ c
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 1000000 in
  decide

private theorem agreementCount_four (q : BitVec 2 → BitVec 2) :
    agreementCount q = fourScore (q 0 == q 2) (q 1 == q 3) (q 3 == (q 0 ^^^ q 1 ^^^ q 2)) := by
  change (univ.filter (agrees q)).card = _
  rw [← four_count_table]
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and]
  exact low_code q t

private theorem agreementCount_eight {Q : BitVec 2 → BitVec 2} {R : BitVec 3 → BitVec 3}
    (h : Compatible Q R) (hR : SeparatesFibers R) :
    agreementCount R = 4 * agreementCount Q + 96 := by
  rw [agreementCount_sum R, agreementCount_four]
  change (∑ t : Triples (BitVec 2), fiberCount R t) = _
  rw [← eight_count_table (Q 0 == Q 2) (Q 1 == Q 3) (Q 3 == (Q 0 ^^^ Q 1 ^^^ Q 2))
    (fiberSwitch R 0 ^^ fiberSwitch R 2) (fiberSwitch R 1 ^^ fiberSwitch R 3)
    (fiberSwitch R 0 ^^ fiberSwitch R 1 ^^ fiberSwitch R 2 ^^ fiberSwitch R 3)]
  apply Finset.sum_congr rfl
  intro t _
  simp only [fiberCount_eq h hR, low_code, highAgrees, high_code]

private theorem agreementCount_four_le (q : BitVec 2 → BitVec 2)
    (h : q 0 ≠ q 2 ∨ q 1 ≠ q 3) : agreementCount q ≤ 48 := by
  rw [agreementCount_four]
  let a := q 0
  let b := q 1
  let c := q 2
  let d := q 3
  change fourScore (a == c) (b == d) (d == (a ^^^ b ^^^ c)) ≤ 48
  change a ≠ c ∨ b ≠ d at h
  revert h
  generalize a = a'
  generalize b = b'
  generalize c = c'
  generalize d = d'
  revert a' b' c' d'
  decide

/-- A compatible higher tower needs just one separated antipodal pair on four words. -/
theorem agreementCount_prefix_le (m : ℕ) (q : (j : ℕ) → j ≤ m + 1 → BitVec j → BitVec j)
    (hbase : ∀ h : 2 ≤ m + 1, q 2 h 0 ≠ q 2 h 2 ∨ q 2 h 1 ≠ q 2 h 3)
    (hlifts : ∀ j (hj : j + 1 ≤ m + 1), 2 ≤ j →
      Compatible (q j (by omega)) (q (j + 1) hj) ∧ SeparatesFibers (q (j + 1) hj)) :
    agreementCount (q (m + 1) le_rfl) ≤ 8 * 6 ^ m := by
  induction m with
  | zero =>
    trans (univ : Finset (Triples (BitVec 1))).card
    · exact Finset.card_filter_le _ _
    · decide
  | succ m ih =>
    cases m with
    | zero => exact agreementCount_four_le _ (hbase le_rfl)
    | succ n =>
      cases n with
      | zero =>
        have h := hlifts 2 le_rfl le_rfl
        rw [agreementCount_eight h.1 h.2]
        have := agreementCount_four_le _ (hbase (by decide))
        omega
      | succ k =>
        let p (j : ℕ) (hj : j ≤ k + 3) := q j (by omega)
        have H := ih p (fun _ => hbase (by omega)) (fun j hj => hlifts j (by omega))
        have u := hlifts (k + 2) (by omega) (by omega)
        have v := hlifts (k + 3) le_rfl (by omega)
        calc
          _ ≤ 6 * agreementCount (q (k + 3) (by omega)) :=
            (agreementCount_succ_bounds u.1 v.1 u.2 v.2).2
          _ ≤ 6 * (8 * 6 ^ (k + 2)) := Nat.mul_le_mul_left _ H
          _ = _ := by rw [pow_succ 6 (k + 2)]; ac_rfl

private theorem id_compatible (m : ℕ) : Compatible (id : BitVec m → BitVec m)
    (id : BitVec (m + 1) → BitVec (m + 1)) := fun _ => rfl

-- For ordinary digits, parity zero forces the signed carry to be zero.
private theorem highAgrees_id_iff {m : ℕ} (t : Triples (BitVec m)) :
    highAgrees (id : BitVec (m + 1) → BitVec (m + 1)) t ↔
      signedCarry t.1 t.2.1 t.2.2 = 0 := by
  have h := signedCarry_range t.1 t.2.1 t.2.2
  have hs : signedCarry t.1 t.2.1 t.2.2 = -1 ∨ signedCarry t.1 t.2.1 t.2.2 = 0 ∨
      signedCarry t.1 t.2.1 t.2.2 = 1 := by omega
  simp only [highAgrees, switchXor, fiberSwitch, id_eq, BitVec.msb_cons]
  rcases hs with hs | hs | hs <;> rw [hs] <;> decide

private theorem highAgreement_block_id {m : ℕ} (t : Triples (BitVec m))
    (hk : signedCarry t.1 t.2.1 t.2.2 = 0) :
    count (fun w => highAgrees (id : BitVec (m + 2) → BitVec (m + 2)) (extendTriple t w)) =
      6 := by
  have hc := count_congr (Equiv.refl (Triples Bool))
    (P := fun w => highAgrees (id : BitVec (m + 2) → BitVec (m + 2)) (extendTriple t w))
    (Q := fun w => carryBit 0 w = false) (by
      rintro ⟨a, b, c⟩
      simp only [Equiv.refl_apply, highAgrees, switchXor, fiberSwitch, id_eq, BitVec.msb_cons,
        Bool.xor_false, extendTriple, signedCarry_cons, carryBit, hk])
  exact hc.trans carry_zero_count

private theorem agreementCount_id_succ (m : ℕ) :
    agreementCount (id : BitVec (m + 2) → BitVec (m + 2)) =
      6 * agreementCount (id : BitVec (m + 1) → BitVec (m + 1)) := by
  rw [agreementCount_sum (id : BitVec (m + 2) → BitVec (m + 2)),
    agreementCount_sum (id : BitVec (m + 1) → BitVec (m + 1))]
  change (∑ t, fiberCount id t) = 6 * ∑ t : Triples (BitVec m), fiberCount id t
  rw [sum_extend (fiberCount (id : BitVec (m + 2) → BitVec (m + 2))), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_fiberCount_block (id_compatible m) (separatesFibers_of_injective Function.injective_id)
    (id_compatible (m + 1)) (separatesFibers_of_injective Function.injective_id),
    fiberCount_eq (id_compatible m) (separatesFibers_of_injective Function.injective_id)]
  by_cases ht : agrees id t ∧ highAgrees (id : BitVec (m + 1) → BitVec (m + 1)) t
  · rw [ite_eq_left ht, ite_eq_left ht, highAgreement_block_id t ((highAgrees_id_iff t).1 ht.2)]
    decide
  · simp [ht]

/-- The ordinary binary digit labeling is the identity on words and attains the bound. -/
theorem agreementCount_digits (m : ℕ) :
    agreementCount (id : BitVec (m + 1) → BitVec (m + 1)) = 8 * 6 ^ m := by
  induction m with
  | zero => simpa using agreementCount_one id Function.injective_id
  | succ m ih => rw [agreementCount_id_succ m, ih, pow_succ]; ac_rfl

end D5.S3.FiniteGroups.HeapDiscrepancy.BinaryTowerHeapAgreement
