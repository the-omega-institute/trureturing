/- GID: D5/S3/Arith/Coding/LiYuanConjecture42Refutation
   generality: I
   mirror-B: D5/B/S3/Arith/Coding/LiYuanConjecture42Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/Coding/LiYuanConjecture42Refutation.claim; result=D5/S3/Arith/Coding/LiYuanConjecture42Refutation.result; claim=D5/S3/Arith/Coding/LiYuanConjecture42Refutation.claim
   digest: A full-weight ternary word refutes Conjecture 4.2 at prime length 431. -/

import Mathlib

/-!
The length-431 witness for Li and Yuan's Conjecture 4.2
(arXiv:2607.02239v1, printed p. 20, repository issue #37590) uses a
degree-215 annihilator of a full-weight word. Cyclic convolution gives
polynomial divisibility, and the annihilator bounds the Fourier support
of the entire cyclic span.

The proof uses the computed convolution on its live derivation path.
Its admission basis is resolution of the source conjecture.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Coding.LiYuanConjecture42Refutation

open scoped BigOperators
open Polynomial
namespace LiYuan431

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem prime431 : Nat.Prime 431 := by norm_num

private theorem order3 : orderOf (3 : ZMod 431) = 43 := by
  let : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  apply orderOf_eq_prime
  · decide
  · decide

private def coset (a : ZMod 431) : Finset (ZMod 431) :=
  Finset.univ.image (fun i : Fin 43 => a * 3 ^ i.val)

private theorem cosets_disjoint :
    Disjoint (coset 13) (coset 31) ∧
    Disjoint (coset 13) (coset 35) ∧
    Disjoint (coset 13) (coset 47) ∧
    Disjoint (coset 31) (coset 35) ∧
    Disjoint (coset 31) (coset 47) ∧
    Disjoint (coset 35) (coset 47) := by
  decide

private def A := coset 13 ∪ coset 31 ∪ coset 35 ∪ coset 47

private def F (j : ZMod 431) : ZMod 3 := if j ∈ A then -1 else 1

private theorem full_weight (j : ZMod 431) : F j ≠ 0 := by
  unfold F
  split <;> decide

private def digits : Array Nat := #[
  2, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 2, 2, 1, 2, 2, 0, 0, 0, 2, 0, 0,
  2, 1, 0, 1, 0, 1, 2, 2, 2, 1, 1, 0, 1, 2, 0, 2, 2, 1, 1, 0, 2, 1, 1, 0,
  0, 1, 2, 0, 1, 0, 0, 2, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 2, 2, 2, 0, 0, 1,
  0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 2, 1,
  0, 1, 0, 0, 2, 0, 0, 1, 2, 0, 0, 2, 2, 2, 1, 0, 0, 2, 1, 2, 2, 2, 1, 1,
  1, 1, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 0, 2, 2, 0, 0, 1, 2, 2, 2, 0,
  1, 1, 2, 0, 0, 2, 1, 2, 0, 2, 2, 1, 0, 2, 1, 0, 2, 1, 2, 0, 2, 2, 1, 1,
  2, 0, 2, 1, 1, 0, 0, 2, 1, 1, 0, 0, 1, 0, 2, 2, 1, 0, 2, 2, 2, 0, 1, 2,
  1, 0, 2, 2, 0, 0, 1, 0, 0, 1, 0, 2, 2, 0, 1, 1, 2, 0, 0, 1, 2, 0, 2, 1
]
private def hc (j : Fin 216) : ZMod 3 := (digits[j.val]! : ZMod 3)
private noncomputable def h : (ZMod 3)[X] := ∑ j : Fin 216, monomial j.val (hc j)

private theorem h_degree : h.natDegree = 215 := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp only [h, finsetSum_coeff, coeff_monomial]
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val ≠ n := by omega
    simp [hj]
  · apply le_natDegree_of_ne_zero
    simp only [h, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single (215 : Fin 216)]
    · decide
    · intro j _ hj
      have hj' : j.val ≠ 215 := fun e => hj (Fin.ext e)
      simp [hj']
    · simp

private theorem h_eval : h.eval 1 = 2 := by
  simp only [h, eval_finsetSum, eval_monomial, one_pow, mul_one]
  decide

private def wordDigits : Array Nat := #[
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2,
  1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 1, 1, 2, 2,
  1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 1, 2, 2, 1, 1, 2, 1, 1, 1, 2, 2, 1,
  1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1,
  1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1, 2, 2, 2, 2,
  1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 2, 1, 1, 1, 1, 2, 2,
  1, 1, 2, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 2,
  1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 2, 2, 1, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 2,
  1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 1, 2,
  1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1,
  1, 1, 2, 2, 2, 2, 1, 2, 1, 1, 2, 1, 1, 1, 1, 2, 2, 2, 2, 1, 2, 1, 2, 2,
  1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 2, 1, 2,
  2, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2,
  1, 1, 1, 1, 2, 2, 1, 2, 2, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 2,
  1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 1, 2, 2, 2,
  1, 1, 2, 2, 1, 1, 2, 2, 1, 2, 1, 2, 1, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2,
  1, 2, 1, 2, 2, 2, 1, 2, 2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2
]

private def tableF (j : ZMod 431) : ZMod 3 :=
  ((20498648500073387545350977616839157761586941088157244873020071915262042035861497264164694458954029211296062308712329528939122832256295949953188948730092612105254040010919741306581733388353026992720199464733004391888723659282618481491111742410296573298457531733 / 4 ^ j.val % 4 : Nat) : ZMod 3)

private def tableH (j : Fin 216) : ZMod 3 :=
  ((4256874218385359410924793305389401823708164634935601840372494269268691617456696567449553418170712180450570977117730187299748315178 / 4 ^ j.val % 4 : Nat) : ZMod 3)

private theorem hc_table : ∀ j : Fin 216, hc j = tableH j := by decide

private theorem F_table : ∀ j : ZMod 431, F j = tableF j := by decide

private theorem convolution_table :
    ∀ k : ZMod 431, (∑ j : Fin 216, tableF (k - (j.val : ZMod 431)) * tableH j) = 0 := by
  decide

private theorem convolution (k : ZMod 431) :
    (∑ j : Fin 216, F (k - (j.val : ZMod 431)) * hc j) = 0 := by
  simp only [F_table, hc_table]
  exact convolution_table k

private theorem h_degree_exact : h.degree = 215 := by
  have hn : h ≠ 0 := by
    intro hz
    have hd := h_degree
    simp [hz] at hd
  rw [degree_eq_natDegree hn, h_degree]
  rfl

end LiYuan431

open scoped BigOperators Polynomial
open Polynomial

namespace LiYuan

private abbrev Word (n : ℕ) := ZMod n → ZMod 3

private def FullWeight {n : ℕ} (w : Word n) : Prop := ∀ j, w j ≠ 0

private def shift {n : ℕ} (a : ZMod n) (w : Word n) : Word n := fun j => w (j - a)

private def IsCyclicCode {n : ℕ} (C : Submodule (ZMod 3) (Word n)) : Prop :=
  ∀ w ∈ C, shift 1 w ∈ C

private def cyclicSpan {n : ℕ} (w : Word n) : Submodule (ZMod 3) (Word n) :=
  Submodule.span _ (Set.range fun a : ZMod n => shift a w)

private theorem mem_cyclicSpan {n : ℕ} (w : Word n) : w ∈ cyclicSpan w := by
  apply Submodule.subset_span
  exact ⟨0, by ext; simp [shift]⟩

private theorem cyclicSpan_isCyclic {n : ℕ} (w : Word n) : IsCyclicCode (cyclicSpan w) := by
  intro v hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨a, rfl⟩
    apply Submodule.subset_span
    exact ⟨1 + a, by ext j; simp [shift, sub_sub]⟩
  · exact (cyclicSpan w).zero_mem
  · intro x y _ _ hx hy
    exact (cyclicSpan w).add_mem hx hy
  · intro r x _ hx
    exact (cyclicSpan w).smul_mem r hx

section Fourier

variable {n : ℕ} [NeZero n] {K : Type*} [Field K]

private def rootPower (ζ : K) (s : ZMod n) : K := ζ ^ s.val

private theorem rootPower_add {ζ : K} (hζ : IsPrimitiveRoot ζ n) (s t : ZMod n) :
    rootPower ζ (s + t) = rootPower ζ s * rootPower ζ t := by
  simp only [rootPower, ZMod.val_add, hζ.eq_orderOf, pow_mod_orderOf, pow_add]

private theorem rootPower_injective {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    Function.Injective (rootPower ζ : ZMod n → K) := by
  intro s t h
  exact ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt s) (ZMod.val_lt t) h)

variable [Algebra (ZMod 3) K]

private def dft (ζ : K) (s : ZMod n) (w : Word n) : K :=
  ∑ j : ZMod n, algebraMap (ZMod 3) K (w j) * rootPower ζ (j * s)

private theorem dft_shift {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (s a : ZMod n) (w : Word n) :
    dft ζ s (shift a w) = rootPower ζ (a * s) * dft ζ s w := by
  unfold dft
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight (-a))
  intro j
  simp only [shift, Equiv.coe_addRight, ← sub_eq_add_neg]
  change algebraMap (ZMod 3) K (w (j - a)) * rootPower ζ (j * s) =
    rootPower ζ (a * s) *
      (algebraMap (ZMod 3) K (w (j - a)) * rootPower ζ ((j - a) * s))
  conv_lhs => rw [show j * s = (j - a) * s + a * s by ring, rootPower_add hζ]
  ring

private noncomputable def codeSupport (ζ : K) (C : Submodule (ZMod 3) (Word n)) :
    Finset (ZMod n) := by
  classical
  exact Finset.univ.filter fun s => ∃ w ∈ C, dft ζ s w ≠ 0

@[simp] private theorem mem_codeSupport {ζ : K} {C : Submodule (ZMod 3) (Word n)} {s : ZMod n} :
    s ∈ codeSupport ζ C ↔ ∃ w ∈ C, dft ζ s w ≠ 0 := by
  classical
  simp [codeSupport]

private theorem mem_support_cyclicSpan_iff {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (w : Word n) (s : ZMod n) :
    s ∈ codeSupport ζ (cyclicSpan w) ↔ dft ζ s w ≠ 0 := by
  rw [mem_codeSupport]
  refine ⟨?_, fun h => ⟨w, mem_cyclicSpan w, h⟩⟩
  rintro ⟨v, hv, hn⟩ hw
  apply hn
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨a, rfl⟩
    rw [dft_shift hζ, hw, mul_zero]
  · simp [dft]
  · intro x y _ _ hx hy
    simpa [dft, add_mul, Finset.sum_add_distrib] using congrArg₂ (· + ·) hx hy
  · intro a x _ hx
    simpa [dft, mul_assoc, Finset.mul_sum] using congrArg (algebraMap (ZMod 3) K a * ·) hx

private def polynomialWord (p : (ZMod 3)[X]) : Word n := fun j => p.coeff j.val

private theorem dft_polynomialWord {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {p : (ZMod 3)[X]} (hp : p.natDegree < n) (s : ZMod n) :
    dft ζ s (polynomialWord p) = p.eval₂ (algebraMap (ZMod 3) K) (rootPower ζ s) := by
  rw [eval₂_eq_sum_range' _ hp, ← Fin.sum_univ_eq_sum_range]
  unfold dft
  apply Fintype.sum_equiv (ZMod.finEquiv n).symm
  intro j
  change algebraMap (ZMod 3) K (p.coeff j.val) * rootPower ζ (j * s) =
    algebraMap (ZMod 3) K (p.coeff ((ZMod.finEquiv n).symm j).val) *
      rootPower ζ s ^ ((ZMod.finEquiv n).symm j).val
  have hj : ((ZMod.finEquiv n).symm j).val = j.val := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  rw [hj]
  simp [ZMod.val_mul, rootPower, hζ.eq_orderOf, pow_mod_orderOf, ← pow_mul,
    mul_comm j.val s.val]

open Classical in
private theorem support_cyclicSpan_polynomial {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {p : (ZMod 3)[X]} (hp : p.natDegree < n) :
    codeSupport ζ (cyclicSpan (polynomialWord p)) =
      Finset.univ.filter (fun s : ZMod n =>
        p.eval₂ (algebraMap (ZMod 3) K) (rootPower ζ s) ≠ 0) := by
  ext s
  rw [mem_support_cyclicSpan_iff hζ, dft_polynomialWord hζ hp]
  simp

private theorem dft_frobenius {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (w : Word n) (s : ZMod n) :
    dft ζ (s * 3) w = dft ζ s w ^ 3 := by
  have : CharP K 3 := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 3) K) 3 (by decide)
  change dft ζ (s * 3) w = frobenius K 3 (dft ζ s w)
  unfold dft
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, show frobenius K 3 (algebraMap (ZMod 3) K (w j)) =
    algebraMap (ZMod 3) K (w j) by
      change algebraMap (ZMod 3) K (w j) ^ 3 = _
      rw [← map_pow, ZMod.pow_card]]
  congr 1
  change rootPower ζ (j * (s * 3)) = rootPower ζ (j * s) ^ 3
  rw [← mul_assoc, show (3 : ZMod n) = 1 + 1 + 1 by norm_num]
  simp [mul_add, rootPower_add hζ, pow_succ]

private theorem mem_support_mul_three_iff {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (C : Submodule (ZMod 3) (Word n)) (s : ZMod n) :
    s * 3 ∈ codeSupport ζ C ↔ s ∈ codeSupport ζ C := by
  simp [dft_frobenius hζ]

private theorem annihilator_vanishes_on_support {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {p a : (ZMod 3)[X]} (hp : p.natDegree < n)
    (ha : X ^ n - 1 ∣ p * a) {s : ZMod n}
    (hs : s ∈ codeSupport ζ (cyclicSpan (polynomialWord p))) :
    a.eval₂ (algebraMap (ZMod 3) K) (rootPower ζ s) = 0 := by
  have hs' : p.eval₂ (algebraMap (ZMod 3) K) (rootPower ζ s) ≠ 0 := by
    simpa [mem_support_cyclicSpan_iff hζ, dft_polynomialWord hζ hp] using hs
  have hz : rootPower ζ s ^ n = 1 := by
    rw [rootPower, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  let ev := eval₂RingHom (algebraMap (ZMod 3) K) (rootPower ζ s)
  have h0 : ev (X ^ n - 1) = 0 := by
    simp [ev, hz]
  obtain ⟨b, hb⟩ := ha
  have hprod : ev p * ev a = 0 := by rw [← map_mul, hb, map_mul, h0, zero_mul]
  exact (mul_eq_zero.mp hprod).resolve_left hs'

private theorem zero_not_mem_and_card_support_le {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {p a : (ZMod 3)[X]} (hp : p.natDegree < n) (ha : X ^ n - 1 ∣ p * a)
    (ha₁ : a.eval 1 ≠ 0) :
    (0 : ZMod n) ∉ codeSupport ζ (cyclicSpan (polynomialWord p)) ∧
      (codeSupport ζ (cyclicSpan (polynomialWord (n := n) p))).card ≤ a.natDegree := by
  classical
  have hmap : (a.map (algebraMap (ZMod 3) K)).eval 1 ≠ 0 := by
    rw [← eval₂_eq_eval_map, eval₂_at_one]
    simpa using (algebraMap (ZMod 3) K).injective.ne ha₁
  constructor
  · intro hs
    apply hmap
    simpa [rootPower, eval₂_eq_eval_map] using annihilator_vanishes_on_support hζ hp ha hs
  · let S := codeSupport ζ (cyclicSpan (polynomialWord (n := n) p))
    have hroots : (S.image (rootPower ζ)).val ⊆ (a.map (algebraMap (ZMod 3) K)).roots := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
      rw [mem_roots]
      · simpa only [IsRoot, ← eval₂_eq_eval_map] using
          annihilator_vanishes_on_support hζ hp ha hs
      · intro he
        simp [he] at hmap
    calc
      S.card = (S.image (rootPower ζ)).card :=
        (Finset.card_image_of_injective _ (rootPower_injective hζ)).symm
      _ ≤ (a.map (algebraMap (ZMod 3) K)).natDegree := card_le_degree_of_subset_roots hroots
      _ ≤ a.natDegree := natDegree_map_le

end Fourier

section Cosets

variable {n : ℕ}

private noncomputable def cyclotomicCoset (s : ZMod n) : Finset (ZMod n) :=
  (Finset.range (orderOf (3 : ZMod n))).image fun k => s * 3 ^ k

variable [Fact n.Prime]

private theorem three_ne_zero (hn : 3 < n) : (3 : ZMod n) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  change ((3 : ℕ) : ZMod n).val = (0 : ZMod n).val at hval
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn, ZMod.val_zero] at hval
  exact (by decide : 3 ≠ 0) hval

private theorem three_order_pos (hn : 3 < n) : 0 < orderOf (3 : ZMod n) :=
  orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n - 1, Nat.sub_pos_of_lt (by omega), ZMod.pow_card_sub_one_eq_one (three_ne_zero hn)⟩)

private theorem mem_cyclotomicCoset_iff (hn : 3 < n) (s t : ZMod n) :
    t ∈ cyclotomicCoset s ↔ ∃ k : ℕ, t = s * 3 ^ k := by
  simp only [cyclotomicCoset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k % orderOf (3 : ZMod n), Nat.mod_lt _ (three_order_pos hn),
      by rw [pow_mod_orderOf]⟩

private theorem self_mem_cyclotomicCoset (hn : 3 < n) (s : ZMod n) :
    s ∈ cyclotomicCoset s :=
  (mem_cyclotomicCoset_iff hn s s).mpr ⟨0, by simp⟩

private theorem cyclotomicCoset_eq_of_mem (hn : 3 < n) {s t : ZMod n}
    (ht : t ∈ cyclotomicCoset s) : cyclotomicCoset t = cyclotomicCoset s := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
  have hk' := Finset.mem_range.mp hk
  ext u
  simp only [mem_cyclotomicCoset_iff hn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨k + i, by rw [pow_add, mul_assoc]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨(orderOf (3 : ZMod n) - k) + i, ?_⟩
    rw [mul_assoc, ← pow_add, ← Nat.add_assoc, Nat.add_sub_of_le hk'.le,
      pow_add, pow_orderOf_eq_one, one_mul]

private theorem card_cyclotomicCoset (hn : 3 < n) (s : ZMod n) (hs : s ≠ 0) :
    (cyclotomicCoset s).card = orderOf (3 : ZMod n) := by
  unfold cyclotomicCoset
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have he : (3 : ZMod n) ^ i = 3 ^ j := mul_left_cancel₀ hs hij
  have hfin := orderOf_pos_iff.mp (three_order_pos hn)
  have hm : i % orderOf (3 : ZMod n) = j % orderOf (3 : ZMod n) :=
    hfin.pow_eq_pow_iff_modEq.mp he
  exact (Nat.mod_eq_of_lt (Finset.mem_range.mp hi)).symm.trans
    (hm.trans (Nat.mod_eq_of_lt (Finset.mem_range.mp hj)))

private theorem mem_support_cyclotomicCoset {K : Type*} [Field K] [Algebra (ZMod 3) K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : 3 < n)
    (C : Submodule (ZMod 3) (Word n)) {s t : ZMod n} (ht : t ∈ cyclotomicCoset s) :
    t ∈ codeSupport ζ C ↔ s ∈ codeSupport ζ C := by
  obtain ⟨k, rfl⟩ := (mem_cyclotomicCoset_iff hn s t).mp ht
  clear ht
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, mem_support_mul_three_iff hζ, ih]

/-- The family consists of distinct nonzero cyclotomic cosets and has union S. -/
private def CosetFamily (S : Finset (ZMod n)) (B : Finset (Finset (ZMod n))) : Prop :=
  (∀ b ∈ B, ∃ s : ZMod n, s ≠ 0 ∧ b = cyclotomicCoset s) ∧ B.biUnion id = S

private theorem cosetFamily_card (hn : 3 < n) {S : Finset (ZMod n)}
    {B : Finset (Finset (ZMod n))} (hB : CosetFamily S B) :
    S.card = B.card * orderOf (3 : ZMod n) := by
  have hdis : (B : Set (Finset (ZMod n))).PairwiseDisjoint id := by
    intro b hb d hd hne
    apply Finset.disjoint_left.mpr
    intro x hxb hxd
    obtain ⟨s, _, rfl⟩ := hB.1 b hb
    obtain ⟨t, _, rfl⟩ := hB.1 d hd
    exact hne ((cyclotomicCoset_eq_of_mem hn hxb).symm.trans
      (cyclotomicCoset_eq_of_mem hn hxd))
  rw [← hB.2, Finset.card_biUnion hdis]
  calc
    _ = ∑ _ ∈ B, orderOf (3 : ZMod n) := by
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨s, hs, rfl⟩ := hB.1 b hb
      exact card_cyclotomicCoset hn s hs
    _ = _ := by simp

private theorem cosetFamily_image (hn : 3 < n) {S : Finset (ZMod n)}
    (hzero : 0 ∉ S)
    (hclosed : ∀ s ∈ S, ∀ t ∈ cyclotomicCoset s, t ∈ S) :
    CosetFamily S (S.image cyclotomicCoset) := by
  constructor
  · intro b hb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨s, fun h => hzero (h ▸ hs), rfl⟩
  · ext t
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨b, ⟨s, hs, rfl⟩, ht⟩
      exact hclosed s hs t ht
    · intro ht
      exact ⟨cyclotomicCoset t, ⟨t, ht, rfl⟩, self_mem_cyclotomicCoset hn t⟩

private theorem total_nonzero_cosets (hn : 3 < n) :
    ((Finset.univ.erase (0 : ZMod n)).image cyclotomicCoset).card =
      (n - 1) / orderOf (3 : ZMod n) := by
  have hB := cosetFamily_image hn (S := Finset.univ.erase (0 : ZMod n)) (by simp) (by
    intro s hs t ht
    obtain ⟨k, rfl⟩ := (mem_cyclotomicCoset_iff hn s t).mp ht
    simpa using mul_ne_zero (Finset.ne_of_mem_erase hs) (pow_ne_zero k (three_ne_zero hn)))
  have hc := cosetFamily_card hn hB
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hc
  rw [hc, Nat.mul_div_cancel _ (three_order_pos hn)]

end Cosets

section Counterexample

variable {n : ℕ} [Fact n.Prime]

/-- The number of nonzero ternary cyclotomic cosets at a prime length greater than three. -/
private noncomputable def cosetCount (n : ℕ) : ℕ := (n - 1) / orderOf (3 : ZMod n)

/-- The DFT field of the paper, of size three to the order of three modulo n. -/
private abbrev FourierField (n : ℕ) := GaloisField 3 (orderOf (3 : ZMod n))

private theorem exists_fourierPrimitiveRoot (hn : 3 < n) :
    ∃ ζ : FourierField n, IsPrimitiveRoot ζ n := by
  have hp := three_order_pos hn
  have hmod : 3 ^ orderOf (3 : ZMod n) ≡ 1 [MOD n] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      pow_orderOf_eq_one (3 : ZMod n)
  have hq : 2 ≤ 3 ^ orderOf (3 : ZMod n) :=
    (by decide : 2 ≤ 3 ^ 1).trans (Nat.pow_le_pow_right (by decide) hp)
  have hdvd : n ∣ 3 ^ orderOf (3 : ZMod n) - 1 :=
    (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (FourierField n)ˣ)
  have hcard : orderOf g = 3 ^ orderOf (3 : ZMod n) - 1 := by
    rw [hg, Nat.card_units, GaloisField.card 3 _ hp.ne']
  obtain ⟨e, he⟩ := hdvd
  refine ⟨(g : FourierField n) ^ e, (IsPrimitiveRoot.orderOf _).pow ?_ ?_⟩
  · rw [orderOf_units, hcard]
    omega
  · rw [orderOf_units, hcard, he, Nat.mul_comm]

/-- The source's Conjecture 4.2, with the support written as a union of
distinct nonzero ternary cyclotomic cosets. -/
private def Conjecture42 : Prop :=
  ∀ (n : ℕ) [Fact n.Prime], 3 < n → Odd (orderOf (3 : ZMod n)) →
    ∀ ζ : FourierField n, IsPrimitiveRoot ζ n →
      ∀ C : Submodule (ZMod 3) (Word n), IsCyclicCode C →
        ∀ B : Finset (Finset (ZMod n)), CosetFamily (codeSupport ζ C) B →
          ((¬ ∃ w ∈ C, FullWeight w) ↔
            (0 ∉ codeSupport ζ C ∧ B.card ≤ cosetCount n / 2))

private theorem counterexample_of_annihilator (hn : 3 < n) {ζ : FourierField n}
    (hζ : IsPrimitiveRoot ζ n) {p a : (ZMod 3)[X]}
    (hp : p.natDegree < n) (hfull : FullWeight (polynomialWord (n := n) p))
    (hann : X ^ n - 1 ∣ p * a) (ha₁ : a.eval 1 ≠ 0)
    (hdeg : a.natDegree ≤ (cosetCount n / 2) * orderOf (3 : ZMod n)) :
    ∃ B : Finset (Finset (ZMod n)),
      CosetFamily (codeSupport ζ (cyclicSpan (polynomialWord p))) B ∧
      0 ∉ codeSupport ζ (cyclicSpan (polynomialWord (n := n) p)) ∧
      B.card ≤ cosetCount n / 2 ∧
      ∃ w ∈ cyclicSpan (polynomialWord (n := n) p), FullWeight w := by
  let S := codeSupport ζ (cyclicSpan (polynomialWord (n := n) p))
  obtain ⟨hz, hc⟩ := zero_not_mem_and_card_support_le hζ hp hann ha₁
  have hB := cosetFamily_image hn (S := S) hz (by
    intro s hs t ht
    exact (mem_support_cyclotomicCoset hζ hn _ ht).mpr hs)
  refine ⟨S.image cyclotomicCoset, hB, hz, ?_, polynomialWord p, mem_cyclicSpan _, hfull⟩
  have hcard := (cosetFamily_card hn hB).symm.trans_le (hc.trans hdeg)
  exact (Nat.le_of_mul_le_mul_right hcard (three_order_pos hn))

private theorem not_conjecture42_of_annihilator (hn : 3 < n) (hodd : Odd (orderOf (3 : ZMod n)))
    {p a : (ZMod 3)[X]} (hp : p.natDegree < n)
    (hfull : FullWeight (polynomialWord (n := n) p))
    (hann : X ^ n - 1 ∣ p * a) (ha₁ : a.eval 1 ≠ 0)
    (hdeg : a.natDegree ≤ (cosetCount n / 2) * orderOf (3 : ZMod n)) :
    ¬ Conjecture42 := by
  obtain ⟨ζ, hζ⟩ := exists_fourierPrimitiveRoot hn
  obtain ⟨B, hB, hz, hcard, hw⟩ := counterexample_of_annihilator hn hζ hp hfull hann ha₁ hdeg
  intro conjecture
  exact (conjecture n hn hodd ζ hζ _ (cyclicSpan_isCyclic _) B hB).mpr ⟨hz, hcard⟩ hw

end Counterexample

private theorem prime431 : Nat.Prime 431 := by norm_num

private theorem prime43 : Nat.Prime 43 := by norm_num

private theorem three_pow_43_mod_431 : (3 : ZMod 431) ^ 43 = 1 := by decide

private theorem three_ne_one_mod_431 : (3 : ZMod 431) ≠ 1 := by decide

private theorem order431 : orderOf (3 : ZMod 431) = 43 := by
  have : Fact (Nat.Prime 43) := ⟨prime43⟩
  exact orderOf_eq_prime three_pow_43_mod_431 three_ne_one_mod_431

private theorem order431_odd : Odd (orderOf (3 : ZMod 431)) := by
  rw [order431]
  exact ⟨21, rfl⟩

private theorem cosetCount431 : cosetCount 431 = 10 := by
  rw [cosetCount, order431]

/-- Polynomial certificate interface for issue 37590. -/
private theorem not_conjecture42_of_certificate431 {p a : (ZMod 3)[X]}
    (hp : p.natDegree < 431)
    (hfull : ∀ j < 431, p.coeff j ≠ 0)
    (hann : X ^ 431 - 1 ∣ p * a)
    (ha₁ : a.eval 1 ≠ 0)
    (hdeg : a.natDegree ≤ 215) :
    ¬ Conjecture42 := by
  have : Fact (Nat.Prime 431) := ⟨prime431⟩
  apply not_conjecture42_of_annihilator (by decide : 3 < 431) order431_odd hp
    (fun j => hfull j.val (ZMod.val_lt j)) hann ha₁
  simpa only [cosetCount431, order431] using hdeg

end LiYuan

open scoped BigOperators Polynomial
open Polynomial

set_option maxHeartbeats 0

private noncomputable def generator : (ZMod 3)[X] :=
  ∑ i : ZMod 431, monomial i.val (LiYuan431.F i)

private theorem generator_degree : generator.natDegree < 431 := by
  have h : generator.natDegree ≤ 430 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    simp only [generator, finsetSum_coeff, coeff_monomial]
    apply Finset.sum_eq_zero
    intro i _
    have hi := ZMod.val_lt i
    simp [show i.val ≠ k by omega]
  omega

private theorem generator_coeff (k : ZMod 431) : generator.coeff k.val = LiYuan431.F k := by
  classical
  simp only [generator, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [show i.val ≠ k.val from fun e => hi (ZMod.val_injective 431 e)]
  · simp

private theorem generator_full : ∀ j < 431, generator.coeff j ≠ 0 := by
  intro j hj
  have he := generator_coeff (j : ZMod 431)
  rw [ZMod.val_natCast_of_lt hj] at he
  rw [he]
  exact LiYuan431.full_weight _

/-- In the quotient by X^431 - 1, powers depend only on their residue. -/
private theorem residue_power_add {R : Type*} [Monoid R] (x : R)
    (hx : x ^ 431 = 1) (i j : ZMod 431) :
    x ^ i.val * x ^ j.val = x ^ (i + j).val := by
  have hd : orderOf x ∣ 431 := orderOf_dvd_iff_pow_eq_one.mpr hx
  rw [← pow_add, ZMod.val_add]
  rw [← pow_mod_orderOf x (i.val + j.val),
    ← pow_mod_orderOf x ((i.val + j.val) % 431), Nat.mod_mod_of_dvd _ hd]

/-- The checked 431 cyclic convolution coefficients give polynomial divisibility. -/
private theorem generator_annihilator : X ^ 431 - 1 ∣ generator * LiYuan431.h := by
  classical
  let q : (ZMod 3)[X] := X ^ 431 - 1
  let m := AdjoinRoot.mk q
  let x := m X
  have hx : x ^ 431 = 1 := by
    have hz := AdjoinRoot.mk_self (f := q)
    change m (X ^ 431 - 1) = 0 at hz
    rw [map_sub, map_pow, map_one, sub_eq_zero] at hz
    exact hz
  apply (AdjoinRoot.mk_eq_zero (f := q)).mp
  change m (generator * LiYuan431.h) = 0
  simp only [generator, LiYuan431.h, map_mul, map_sum, ← C_mul_X_pow_eq_monomial, map_pow]
  change
    (∑ i : ZMod 431, m (C (LiYuan431.F i)) * x ^ i.val) *
      (∑ j : Fin 216, m (C (LiYuan431.hc j)) * x ^ j.val) = 0
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : Fin 216, ∑ k : ZMod 431,
        m (C (LiYuan431.F (k - (j.val : ZMod 431)) * LiYuan431.hc j)) * x ^ k.val := by
      apply Finset.sum_congr rfl
      intro j _
      apply Fintype.sum_equiv (Equiv.addRight (j.val : ZMod 431))
      intro i
      change m (C (LiYuan431.F i)) * x ^ i.val *
          (m (C (LiYuan431.hc j)) * x ^ j.val) =
        m (C (LiYuan431.F (i + (j.val : ZMod 431) - (j.val : ZMod 431)) *
          LiYuan431.hc j)) * x ^ (i + (j.val : ZMod 431)).val
      rw [add_sub_cancel_right, map_mul, map_mul]
      have hpower := residue_power_add x hx i (j.val : ZMod 431)
      rw [ZMod.val_natCast_of_lt (by omega : j.val < 431)] at hpower
      rw [← hpower]
      ring
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      rw [← Finset.sum_mul, ← map_sum, ← map_sum, LiYuan431.convolution, map_zero, map_zero, zero_mul]

/-- Source Conjecture 4.2 (arXiv:2607.02239v1, p. 20).
The distinct nonzero cosets are represented by the finite family B,
so t = B.card and r = (n - 1) / ord_n(3). -/
def claim : Prop :=
  ∀ (n : ℕ) [Fact n.Prime], 3 < n → Odd (orderOf (3 : ZMod n)) →
    ∀ ζ : LiYuan.FourierField n, IsPrimitiveRoot ζ n →
      ∀ C : Submodule (ZMod 3) (LiYuan.Word n), LiYuan.IsCyclicCode C →
        ∀ B : Finset (Finset (ZMod n)), LiYuan.CosetFamily (LiYuan.codeSupport ζ C) B →
          ((¬ ∃ w ∈ C, LiYuan.FullWeight w) ↔
            (0 ∉ LiYuan.codeSupport ζ C ∧ B.card ≤ ((n - 1) / orderOf (3 : ZMod n)) / 2))

private theorem claim_iff_bridge : claim ↔ LiYuan.Conjecture42 := Iff.rfl

private theorem primitive_root431 :
    ∃ ζ : LiYuan.FourierField 431, IsPrimitiveRoot ζ 431 := by
  let : Fact (Nat.Prime 431) := ⟨LiYuan431.prime431⟩
  exact LiYuan.exists_fourierPrimitiveRoot (by decide)

private theorem witness_nonzero_eval : LiYuan431.h.eval 1 ≠ 0 := by
  rw [LiYuan431.h_eval]
  decide

private theorem witness_degree_bound : LiYuan431.h.natDegree ≤ 215 := by
  rw [LiYuan431.h_degree]

theorem result : Not claim := by
  apply fun h => LiYuan.not_conjecture42_of_certificate431
    generator_degree generator_full generator_annihilator
    witness_nonzero_eval witness_degree_bound (claim_iff_bridge.mp h)

end D5.S3.Arith.Coding.LiYuanConjecture42Refutation
