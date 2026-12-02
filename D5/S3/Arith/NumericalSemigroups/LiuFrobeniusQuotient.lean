/- GID: D5/S3/Arith/NumericalSemigroups/LiuFrobeniusQuotient
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/LiuFrobeniusQuotient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [liu2026frobeniusquotients, cabanillas2019twoquotients]
   utility: none
   digest: A fixed-length Frobenius formula for quotients of two-generator numerical semigroups. -/
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Indexes
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The Frobenius number of a two-generator numerical semigroup quotient

Liu's Open Problem 1.1 (arXiv:2607.23076v1) asks for a closed form for the
greatest gap of the quotient, including consecutive generators.
The proof selects the gaps divisible by the quotient parameter from the
coefficients of a finite generating polynomial.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Arith.NumericalSemigroups.LiuFrobeniusQuotient

/-! ## The source quotient and its finite gap set -/

/-- The source quotient, pulled back along multiplication by `p`. -/
def quotient (a b p : ℕ) : AddSubmonoid ℕ :=
  (AddSubmonoid.closure ({a, b} : Set ℕ)).comap
    ({ toFun := (p * ·), map_zero' := mul_zero p, map_add' := mul_add p } : ℕ →+ ℕ)

private theorem mem_pair {a b n : ℕ} :
    n ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔ ∃ u v : ℕ, n = a * u + b * v := by
  simpa only [smul_eq_mul, mul_comm a, mul_comm b, eq_comm] using
    (AddSubmonoid.mem_closure_pair a b n)

private theorem mem_pair_of_mul_le {a b n : ℕ} (hc : a.Coprime b) (hn : a * b ≤ n) :
    n ∈ AddSubmonoid.closure ({a, b} : Set ℕ) := by
  obtain ⟨u, v, h⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le a b n
    (by simp [hc.gcd_eq_one])
    (le_trans (Nat.mul_le_mul (Nat.pred_le a) (Nat.pred_le b)) hn)
  exact mem_pair.mpr ⟨u, v, by simpa [mul_comm, add_comm] using h.symm⟩

private theorem mem_quotient_of_mul_le {a b p n : ℕ} (hc : a.Coprime b) (hp : 0 < p)
    (hn : a * b ≤ n) : n ∈ quotient a b p :=
  mem_pair_of_mul_le hc (hn.trans (by simpa using Nat.mul_le_mul_right n hp))

/-- Finite presentation of the source quotient's gap set. -/
private noncomputable def quotientGaps (a b p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (a * b)).filter (· ∉ quotient a b p)

private theorem mem_quotientGaps {a b p n : ℕ} (hc : a.Coprime b) (hp : 0 < p) :
    n ∈ quotientGaps a b p ↔ n ∉ quotient a b p := by
  simp only [quotientGaps, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun hn => ⟨lt_of_not_ge (hn ∘ mem_quotient_of_mul_le hc hp), hn⟩⟩

/-- Largest gap of the source quotient, with value `-1` when there are no gaps. -/
private noncomputable def frobenius (a b p : ℕ) : ℤ :=
  if h : (quotientGaps a b p).Nonempty then ((quotientGaps a b p).max' h : ℤ) else -1

private theorem isGreatest_quotientGap {a b p : ℕ} (hc : a.Coprime b) (hp : 0 < p)
    (h : (quotientGaps a b p).Nonempty) :
    IsGreatest {n : ℕ | n ∉ quotient a b p} ((quotientGaps a b p).max' h) := by
  simpa only [IsGreatest, upperBounds, Set.mem_ofPred_eq, Finset.mem_coe, ← mem_quotientGaps hc hp] using
    (Finset.isGreatest_max' (quotientGaps a b p) h)

/-! ## The finite gap polynomial -/

private theorem mem_pair_reduced {a b n : ℕ} (ha : 0 < a) :
    n ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔
      ∃ u v : ℕ, v < a ∧ n = a * u + b * v := by
  rw [mem_pair]
  constructor
  · rintro ⟨u, v, rfl⟩
    refine ⟨u + b * (v / a), v % a, Nat.mod_lt _ ha, ?_⟩
    calc
      a * u + b * v = a * u + b * (v % a + a * (v / a)) := by
        rw [Nat.mod_add_div]
      _ = _ := by ring
  · rintro ⟨u, v, _, rfl⟩
    exact ⟨u, v, rfl⟩

private theorem reduced_unique {a b u u' v v' : ℕ} (ha : 0 < a) (hc : a.Coprime b)
    (hv : v < a) (hv' : v' < a) (h : a * u + b * v = a * u' + b * v') :
    u = u' ∧ v = v' := by
  have hm : b * v ≡ b * v' [MOD a] := by
    simpa [Nat.ModEq, Nat.add_mod] using congrArg (· % a) h
  have hm' := hm.cancel_left_of_coprime hc.gcd_eq_one
  have hvv : v = v' := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv'] using hm'
  subst v'
  exact ⟨Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel h), rfl⟩

/-- Gaps of the generated submonoid lie below `a * b`. -/
private noncomputable def sourceGaps (a b : ℕ) : Finset ℕ := by
  classical
  exact (range (a * b)).filter (· ∉ AddSubmonoid.closure ({a, b} : Set ℕ))

private noncomputable def reprBelow (a b bound : ℕ) : Finset ℕ := by
  classical
  exact (range bound).filter (· ∈ AddSubmonoid.closure ({a, b} : Set ℕ))

private theorem mem_reprBelow {a b bound n : ℕ} :
    n ∈ reprBelow a b bound ↔ n < bound ∧ n ∈ AddSubmonoid.closure ({a, b} : Set ℕ) := by
  simp [reprBelow]

private theorem mem_sourceGaps {a b n : ℕ} (hc : a.Coprime b) :
    n ∈ sourceGaps a b ↔ n ∉ AddSubmonoid.closure ({a, b} : Set ℕ) := by
  simp only [sourceGaps, mem_filter, mem_range]
  exact ⟨And.right, fun hn => ⟨lt_of_not_ge (hn ∘ mem_pair_of_mul_le hc), hn⟩⟩

private theorem reprBelow_shift {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    reprBelow a b (a * b + a) =
      ((reprBelow a b (a * b)).image (fun n => a + n)) ∪ ((range a).image (b * ·)) := by
  ext n
  rw [mem_reprBelow, mem_union]
  simp only [mem_image, mem_reprBelow, mem_range]
  constructor
  · rintro ⟨hn, hs⟩
    obtain ⟨u, v, hv, rfl⟩ := (mem_pair_reduced ha).mp hs
    cases u with
    | zero => exact Or.inr ⟨v, hv, by simp⟩
    | succ u =>
      have hshift : a * (u + 1) + b * v = a + (a * u + b * v) := by ring
      rw [hshift] at hn ⊢
      exact Or.inl ⟨a * u + b * v, ⟨by omega, mem_pair.mpr ⟨u, v, rfl⟩⟩, rfl⟩
  · rintro (⟨n, ⟨hn, hs⟩, rfl⟩ | ⟨v, hv, rfl⟩)
    · obtain ⟨u, v, rfl⟩ := mem_pair.mp hs
      exact ⟨by omega, mem_pair.mpr ⟨u + 1, v, by ring⟩⟩
    · have hlt := Nat.mul_lt_mul_of_pos_left hv hb
      exact ⟨by rw [mul_comm a b]; omega, mem_pair.mpr ⟨0, v, by simp⟩⟩

private theorem disjoint_shift_reprBelow {a b : ℕ} (ha : 0 < a) (hc : a.Coprime b) :
    Disjoint ((reprBelow a b (a * b)).image (fun n => a + n)) ((range a).image (b * ·)) := by
  refine disjoint_left.mpr ?_
  intro n hn hn'
  obtain ⟨i, hi, hni⟩ := mem_image.mp hn
  subst n
  obtain ⟨v', hv', he⟩ := mem_image.mp hn'
  obtain ⟨u, v, hv, rfl⟩ := (mem_pair_reduced ha).mp (mem_reprBelow.mp hi).2
  have hh : a * (u + 1) + b * v = a * 0 + b * v' := by
    rw [mul_zero, zero_add, he]
    ring
  have hu := (reduced_unique ha hc hv (mem_range.mp hv') hh).1
  omega

/-- The finite gap generating polynomial, evaluated at `x`. -/
private noncomputable def gapWeight {R : Type*} [Semiring R] (a b : ℕ) (x : R) : R :=
  ∑ i ∈ sourceGaps a b, x ^ i

private theorem sum_range_partition {R : Type*} [Semiring R] {a b bound : ℕ}
    (hc : a.Coprime b) (hbound : a * b ≤ bound) (x : R) :
    (∑ i ∈ range bound, x ^ i) = (∑ i ∈ reprBelow a b bound, x ^ i) + gapWeight a b x := by
  classical
  have hfilter : (range bound).filter (· ∉ AddSubmonoid.closure ({a, b} : Set ℕ)) =
      sourceGaps a b := by
    ext n
    simp only [mem_filter, mem_range, mem_sourceGaps hc]
    exact ⟨And.right, fun hn => ⟨(lt_of_not_ge (hn ∘ mem_pair_of_mul_le hc)).trans_le hbound, hn⟩⟩
  rw [gapWeight, reprBelow, ← hfilter, sum_filter_add_sum_filter_not]

private theorem gapWeight_mul {R : Type*} [CommRing R] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (x : R) :
    gapWeight a b x * (x ^ a - 1) =
      (∑ v ∈ range a, (x ^ b) ^ v) - ∑ i ∈ range a, x ^ i := by
  classical
  have hrepr : (∑ i ∈ reprBelow a b (a * b + a), x ^ i) =
      x ^ a * (∑ i ∈ reprBelow a b (a * b), x ^ i) + ∑ v ∈ range a, (x ^ b) ^ v := by
    rw [reprBelow_shift ha hb, sum_union (disjoint_shift_reprBelow ha hc),
      sum_image (fun i _ j _ h => Nat.add_left_cancel h),
      sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hb h), mul_sum]
    simp only [pow_add, pow_mul]
  have hall : (∑ i ∈ range (a * b + a), x ^ i) =
      (∑ i ∈ range a, x ^ i) + x ^ a * (∑ i ∈ range (a * b), x ^ i) := by
    rw [add_comm (a * b) a, sum_range_add, mul_sum]
    simp only [pow_add]
  have h₁ := sum_range_partition hc (le_refl (a * b)) x
  have h₂ := sum_range_partition hc (Nat.le_add_right (a * b) a) x
  rw [hall, hrepr, h₁] at h₂
  linear_combination h₂

/-- Clearing the generating function's denominators gives a finite polynomial identity. -/
private theorem gapWeight_clear_denominators {R : Type*} [CommRing R] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (x : R) :
    gapWeight a b x * ((x ^ a - 1) * (x ^ b - 1) * (x - 1)) =
      (x ^ (a * b) - 1) * (x - 1) - (x ^ a - 1) * (x ^ b - 1) := by
  have hgeom₁ := geom_sum_mul (x ^ b) a
  rw [← pow_mul, mul_comm b a] at hgeom₁
  linear_combination
    (x ^ b - 1) * (x - 1) * gapWeight_mul ha hb hc x +
    (x - 1) * hgeom₁ - (x ^ b - 1) * geom_sum_mul x a

/-! ## Natural arithmetic for the packed integer -/

/-- Integer form of the rational function, with a common denominator. -/
private def gapValue (a b x : ℕ) : ℕ :=
  ((x ^ (a * b) - 1) * (x - 1) - (x ^ a - 1) * (x ^ b - 1)) /
    ((x ^ a - 1) * (x ^ b - 1) * (x - 1))

private def base (a b : ℕ) : ℕ := 2 ^ (a * b)

private def lastIndex (a b p : ℕ) : ℕ := (a * b - 1) / p

private def packed (a b p : ℕ) : ℕ :=
  let B := base a b
  let m := lastIndex a b p
  gapValue a b (2 * B) * ((B ^ (p * (m + 1)) - 1) / (B ^ p - 1))

private def digit (a b p : ℕ) : ℕ :=
  (packed a b p / base a b ^ (p * lastIndex a b p)) % base a b

/-- The fixed-length formula using natural division and a natural logarithm. -/
def formula (a b p : ℕ) : ℤ :=
  let D := digit a b p
  if D = 0 then -1 else (Nat.log 2 D / p : ℕ)

private theorem base_gt_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 1 < base a b := by
  exact one_lt_pow₀ (by decide) (Nat.mul_pos ha hb).ne'

private theorem gapValue_eq_gapWeight {a b x : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hx : 1 < x) : gapValue a b x = gapWeight a b x := by
  have hxa : 1 < x ^ a := one_lt_pow₀ hx ha.ne'
  have hxb : 1 < x ^ b := one_lt_pow₀ hx hb.ne'
  have hxk : 1 < x ^ (a * b) := one_lt_pow₀ hx (Nat.mul_pos ha hb).ne'
  have hpos : 0 < (x ^ a - 1) * (x ^ b - 1) * (x - 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hxa) (Nat.sub_pos_of_lt hxb))
      (Nat.sub_pos_of_lt hx)
  have heq :
      gapWeight a b x * ((x ^ a - 1) * (x ^ b - 1) * (x - 1)) +
        (x ^ a - 1) * (x ^ b - 1) = (x ^ (a * b) - 1) * (x - 1) := by
    have h := gapWeight_clear_denominators ha hb hc (x : ℤ)
    have hcast : (↑(gapWeight a b x : ℕ) : ℤ) = gapWeight a b (x : ℤ) := by
      simp [gapWeight]
    have h' := (eq_sub_iff_add_eq).mp h
    apply Int.ofNat.inj
    simp only [Int.ofNat_eq_natCast]
    push_cast [Nat.cast_sub hx.le, Nat.cast_sub hxa.le, Nat.cast_sub hxb.le, Nat.cast_sub hxk.le]
    rw [hcast]
    exact h'
  unfold gapValue
  refine Nat.div_eq_of_eq_mul_left hpos ?_
  rw [← heq, Nat.add_sub_cancel]

private theorem packed_eq_sum {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : 0 < p) :
    packed a b p =
      ∑ i ∈ sourceGaps a b, ∑ j ∈ range (lastIndex a b p + 1),
        2 ^ i * base a b ^ (i + p * j) := by
  have hB := base_gt_one ha hb
  have hX : 1 < 2 * base a b := by omega
  have hBp : 1 < base a b ^ p := one_lt_pow₀ hB hp.ne'
  simp only [packed]
  rw [gapValue_eq_gapWeight ha hb hc hX, pow_mul,
    ← Nat.geomSum_eq hBp, gapWeight, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow, pow_add, pow_mul, mul_assoc]

/-! ## The digit selecting the quotient gaps -/

private noncomputable def pairs (a b p : ℕ) : Finset (ℕ × ℕ) :=
  sourceGaps a b ×ˢ range (lastIndex a b p + 1)

private def position (p : ℕ) (ij : ℕ × ℕ) : ℕ := ij.1 + p * ij.2

private noncomputable def bucket (a b p t : ℕ) : Finset (ℕ × ℕ) :=
  (pairs a b p).filter (fun ij => position p ij = t)

private noncomputable def coefficient (a b p t : ℕ) : ℕ :=
  ∑ i ∈ (bucket a b p t).image Prod.fst, 2 ^ i

private theorem sourceGap_lt {a b i : ℕ} (hi : i ∈ sourceGaps a b) : i < a * b := by
  simp only [sourceGaps, mem_filter, mem_range] at hi
  exact hi.1

private theorem coefficient_lt (a b p t : ℕ) : coefficient a b p t < base a b := by
  have hsubset : (bucket a b p t).image Prod.fst ⊆ range (a * b) := by
    intro i hi
    obtain ⟨ij, hij, rfl⟩ := mem_image.mp hi
    have hgap := (mem_product.mp (mem_filter.mp hij).1).1
    exact mem_range.mpr (sourceGap_lt hgap)
  have hsum : (∑ i ∈ range (a * b), (2 : ℕ) ^ i) = base a b - 1 := by
    rw [Nat.geomSum_eq (by decide : 2 ≤ (2 : ℕ)), base]
    norm_num
  calc
    coefficient a b p t ≤ ∑ i ∈ range (a * b), (2 : ℕ) ^ i := sum_le_sum_of_subset hsubset
    _ = base a b - 1 := hsum
    _ < base a b := Nat.sub_lt (pow_pos (by decide) _) (by decide)

private theorem fst_injOn_bucket {a b p t : ℕ} (hp : 0 < p) :
    Set.InjOn Prod.fst (↑(bucket a b p t) : Set (ℕ × ℕ)) := by
  intro ij hij uv huv he
  have hi := (mem_filter.mp (mem_coe.mp hij)).2
  have hu := (mem_filter.mp (mem_coe.mp huv)).2
  simp only [position] at hi hu
  refine Prod.ext he (Nat.eq_of_mul_eq_mul_left hp ?_)
  omega

private theorem packed_eq_coefficients {a b p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hp : 0 < p) :
    packed a b p = ∑ t ∈ range (a * b + p * lastIndex a b p),
      coefficient a b p t * base a b ^ t := by
  have hpos : ∀ ij ∈ pairs a b p, position p ij ∈ range (a * b + p * lastIndex a b p) := by
    intro ij hij
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    have hl := sourceGap_lt hi
    have hr := Nat.mul_le_mul_left p (Nat.lt_succ_iff.mp (mem_range.mp hj))
    exact mem_range.mpr (Nat.add_lt_add_of_lt_of_le hl hr)
  have hproduct : (∑ ij ∈ pairs a b p, 2 ^ ij.1 * base a b ^ position p ij) =
      ∑ i ∈ sourceGaps a b, ∑ j ∈ range (lastIndex a b p + 1),
        2 ^ i * base a b ^ (i + p * j) :=
    sum_product _ _ (fun ij : ℕ × ℕ => 2 ^ ij.1 * base a b ^ position p ij)
  rw [packed_eq_sum ha hb hc hp, ← hproduct]
  rw [← sum_fiberwise_of_maps_to hpos]
  refine sum_congr rfl fun t _ => ?_
  rw [coefficient, sum_image (fst_injOn_bucket hp), sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  rw [(mem_filter.mp hij).2]

private theorem digit_of_sum {B L t : ℕ} {c : ℕ → ℕ} (hB : 0 < B) (ht : t < L)
    (hc : ∀ i, c i < B) : (∑ i ∈ range L, c i * B ^ i) / B ^ t % B = c t := by
  let digits := List.ofFn (fun i : Fin L => c i)
  have hnum : Nat.ofDigits B digits = ∑ i ∈ range L, c i * B ^ i := by
    simp only [digits, Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.get_ofFn,
      List.length_ofFn, Fin.val_cast, List.sum_ofFn]
    exact Fin.sum_univ_eq_sum_range (fun i => c i * B ^ i) L
  have hlt : ∀ d ∈ digits, d < B := by
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact hc i
  have hhead : (digits.drop t).head! = c t := by
    have hlen : 0 < (digits.drop t).length := by
      simpa [digits, List.length_drop, Nat.sub_pos_iff_lt] using ht
    rw [List.head!_eq_getElem!, getElem!_pos (digits.drop t) 0 hlen, List.getElem_drop]
    simp [digits]
  rw [← hnum, Nat.ofDigits_div_pow_eq_ofDigits_drop t hB digits hlt,
    Nat.ofDigits_mod_eq_head!, hhead, Nat.mod_eq_of_lt (hc t)]

private theorem digit_eq_coefficient {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : 0 < p) : digit a b p = coefficient a b p (p * lastIndex a b p) := by
  rw [digit, packed_eq_coefficients ha hb hc hp]
  exact digit_of_sum (base_gt_one ha hb).pos (by have := Nat.mul_pos ha hb; omega)
    (coefficient_lt a b p)

private theorem bucket_indices_quotient {a b p : ℕ} (hc : a.Coprime b) (hp : 0 < p) :
    (bucket a b p (p * lastIndex a b p)).image Prod.fst =
      (quotientGaps a b p).image (p * ·) := by
  ext i
  rw [mem_image, mem_image]
  constructor
  · rintro ⟨⟨i', j⟩, hij, rfl⟩
    obtain ⟨hpair, he⟩ := mem_filter.mp hij
    obtain ⟨hi, _⟩ := mem_product.mp hpair
    change i' + p * j = p * lastIndex a b p at he
    let n := lastIndex a b p - j
    have hpn : p * n = i' := by
      dsimp [n]
      rw [Nat.mul_sub_left_distrib]
      omega
    refine ⟨n, (mem_quotientGaps hc hp).mpr ?_, hpn⟩
    change p * n ∉ AddSubmonoid.closure ({a, b} : Set ℕ)
    rw [hpn]
    exact (mem_sourceGaps hc).mp hi
  · rintro ⟨n, hn, rfl⟩
    have hi : p * n ∈ sourceGaps a b :=
      (mem_sourceGaps hc).mpr ((mem_quotientGaps hc hp).mp hn)
    have hlt := sourceGap_lt hi
    have hnle : n ≤ lastIndex a b p := by
      apply (Nat.le_div_iff_mul_le hp).mpr
      rw [mul_comm n p]
      omega
    refine ⟨⟨p * n, lastIndex a b p - n⟩, mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact mem_product.mpr ⟨hi, mem_range.mpr (by omega)⟩
    · change p * n + p * (lastIndex a b p - n) = p * lastIndex a b p
      rw [← Nat.mul_add, Nat.add_sub_of_le hnle]

/-- The extracted digit is exactly the binary encoding of the quotient gap set. -/
private theorem digit_eq_gap_sum {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : 0 < p) :
    digit a b p = ∑ n ∈ quotientGaps a b p, 2 ^ (p * n) := by
  rw [digit_eq_coefficient ha hb hc hp, coefficient, bucket_indices_quotient hc hp,
    sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h)]

/-! ## The largest gap from the highest binary digit -/

private theorem digit_bounds {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : 0 < p) (h : (quotientGaps a b p).Nonempty) :
    let n := (quotientGaps a b p).max' h
    2 ^ (p * n) ≤ digit a b p ∧ digit a b p < 2 ^ (p * n + 1) := by
  dsimp only
  let n := (quotientGaps a b p).max' h
  rw [digit_eq_gap_sum ha hb hc hp]
  constructor
  · exact single_le_sum (f := fun k => 2 ^ (p * k)) (fun _ _ => Nat.zero_le _)
      (max'_mem _ h)
  · have hsubset : (quotientGaps a b p).image (p * ·) ⊆ range (p * n + 1) := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left p (le_max' _ _ hk)))
    rw [← sum_image (f := fun k : ℕ => (2 : ℕ) ^ k)
      (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he)]
    calc
      _ ≤ ∑ i ∈ range (p * n + 1), (2 : ℕ) ^ i := sum_le_sum_of_subset hsubset
      _ = 2 ^ (p * n + 1) - 1 := by
        rw [Nat.geomSum_eq (by decide : 2 ≤ (2 : ℕ))]
        norm_num
      _ < _ := Nat.sub_lt (pow_pos (by decide) _) (by decide)

private theorem digit_eq_zero_iff {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : 0 < p) : digit a b p = 0 ↔ ¬ (quotientGaps a b p).Nonempty := by
  constructor
  · intro hzero h
    have hbnd := (digit_bounds ha hb hc hp h).1
    have hpow : 0 < (2 : ℕ) ^ (p * (quotientGaps a b p).max' h) := pow_pos (by decide) _
    omega
  · intro h
    rw [digit_eq_gap_sum ha hb hc hp, not_nonempty_iff_eq_empty.mp h, sum_empty]

/-- The natural-arithmetic expression gives the source Frobenius number for every positive
coprime pair and every positive divisor. -/
private theorem formula_eq_frobenius {a b p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hp : 0 < p) : formula a b p = frobenius a b p := by
  by_cases h : (quotientGaps a b p).Nonempty
  · have hbnd := digit_bounds ha hb hc hp h
    have hlog := Nat.log_eq_of_pow_le_of_lt_pow hbnd.1 hbnd.2
    have hnez : digit a b p ≠ 0 := fun hz => (digit_eq_zero_iff ha hb hc hp).mp hz h
    simp only [formula, frobenius, ite_eq_right hnez, dite_eq_left h, hlog]
    rw [mul_comm p, Nat.mul_div_cancel _ hp]
  · have hz := (digit_eq_zero_iff ha hb hc hp).mpr h
    simp only [formula, frobenius, ite_eq_left hz, dite_eq_right h]

/-! ## The real floor and logarithm -/

/-- The two fractions defining `H` in the formula. -/
private noncomputable def realGapValue (a b : ℕ) (x : ℝ) : ℝ :=
  (x ^ (a * b) - 1) / ((x ^ a - 1) * (x ^ b - 1)) - 1 / (x - 1)

private theorem realGapValue_eq_nat {a b x : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hx : 1 < x) : realGapValue a b x = (gapValue a b x : ℝ) := by
  have hxR : (1 : ℝ) < x := by exact_mod_cast hx
  have hxa : (x : ℝ) ^ a - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hxR ha.ne')).ne'
  have hxb : (x : ℝ) ^ b - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hxR hb.ne')).ne'
  have hx₁ : (x : ℝ) - 1 ≠ 0 := (sub_pos.mpr hxR).ne'
  have hcast : (↑(gapWeight a b x : ℕ) : ℝ) = gapWeight a b (x : ℝ) := by
    simp [gapWeight]
  rw [gapValue_eq_gapWeight ha hb hc hx, hcast, realGapValue]
  field_simp [hxa, hxb, hx₁]
  linear_combination -(gapWeight_clear_denominators ha hb hc (x : ℝ))

/-- The natural truncation used for the exponent agrees with the real floor. -/
private theorem lastIndex_eq_floor {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (lastIndex a b p : ℤ) = ⌊(((a * b : ℕ) : ℝ) - 1) / (p : ℝ)⌋ := by
  have hK : 1 ≤ a * b := Nat.mul_pos ha hb
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hK, Int.floor_div_natCast,
    Int.floor_natCast, ← Int.natCast_ediv]
  rfl

private noncomputable def realLastIndex (a b p : ℕ) : ℕ :=
  (⌊(((a * b : ℕ) : ℝ) - 1) / (p : ℝ)⌋ : ℤ).toNat

private theorem realLastIndex_eq {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) :
    realLastIndex a b p = lastIndex a b p := by
  rw [realLastIndex, ← lastIndex_eq_floor ha hb]
  exact Int.toNat_natCast _

private noncomputable def realPacked (a b p : ℕ) : ℝ :=
  let B : ℝ := base a b
  let m := realLastIndex a b p
  realGapValue a b (2 * B) * ((B ^ (p * (m + 1)) - 1) / (B ^ p - 1))

private theorem realPacked_eq_nat {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : 0 < p) : realPacked a b p = (packed a b p : ℝ) := by
  have hB := base_gt_one ha hb
  have hX : 1 < 2 * base a b := by omega
  have hBp : 1 < base a b ^ p := one_lt_pow₀ hB hp.ne'
  have hBpR : 1 < (base a b : ℝ) ^ p := by exact_mod_cast hBp
  have hgeom :
      (((base a b : ℝ) ^ p) ^ (lastIndex a b p + 1) - 1) / ((base a b : ℝ) ^ p - 1) =
      (↑(((base a b ^ p) ^ (lastIndex a b p + 1) - 1) / (base a b ^ p - 1) : ℕ) : ℝ) := by
    rw [← geom_sum_eq hBpR.ne', ← Nat.geomSum_eq hBp]
    push_cast
    rfl
  simp only [realPacked, realLastIndex_eq ha hb, packed, Nat.cast_mul, pow_mul _ p (lastIndex a b p + 1)]
  have hgap := realGapValue_eq_nat ha hb hc hX
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hgap
  rw [hgap, hgeom]

/-- The remainder in the digit extraction, written using real floors. -/
private noncomputable def realDigit (a b p : ℕ) : ℤ :=
  let B := base a b
  let u := ⌊realPacked a b p / (B : ℝ) ^ (p * realLastIndex a b p)⌋
  u - (B : ℤ) * ⌊(u : ℝ) / (B : ℝ)⌋

private theorem realDigit_eq_nat {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : 0 < p) : realDigit a b p = (digit a b p : ℤ) := by
  simp only [realDigit, realLastIndex_eq ha hb, realPacked_eq_nat ha hb hc hp]
  rw [Int.floor_div_natCast, Int.floor_intCast, ← Int.emod_def,
    ← Nat.cast_pow, Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv, ← Int.natCast_emod]
  rfl

/-- The real floor-log expression on the triple `(a, b, p)`. -/
noncomputable def realFormula (input : ℕ × ℕ × ℕ) : ℤ :=
  let (a, b, p) := input
  ⌊Real.logb 2 ((realDigit a b p : ℝ) + 1 / 2) / (p : ℝ)⌋

private theorem floor_logb_half (D : ℕ) (hD : D ≠ 0) :
    ⌊Real.logb 2 ((D : ℝ) + 1 / 2)⌋ = (Nat.log 2 D : ℤ) := by
  have hlo : (2 : ℝ) ^ Nat.log 2 D ≤ (D : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hD
  have hhi : (D : ℝ) + 1 / 2 < (2 : ℝ) ^ (Nat.log 2 D + 1) := by
    have hnat := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) D
    have hr : (D : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 D + 1) := by
      exact_mod_cast Nat.succ_le_of_lt hnat
    linarith
  have htwo : 1 < (2 : ℝ) := by norm_num
  have hloglo := Real.logb_le_logb_of_le htwo (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 D)
    (hlo.trans (by linarith : (D : ℝ) ≤ (D : ℝ) + 1 / 2))
  have hloghi := Real.logb_lt_logb htwo (by positivity : 0 < (D : ℝ) + 1 / 2) hhi
  simp only [Real.logb_pow, Real.logb_self_eq_one htwo, mul_one, Nat.cast_add, Nat.cast_one]
    at hloglo hloghi
  exact Int.floor_eq_iff.mpr ⟨by simpa only [Int.cast_natCast] using hloglo,
    by simpa only [Int.cast_natCast] using hloghi⟩

private theorem floor_neg_inv {p : ℕ} (hp : 0 < p) : ⌊(-1 : ℝ) / (p : ℝ)⌋ = -1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp
  apply Int.floor_eq_iff.mpr
  constructor
  · rw [le_div_iff₀ hpR]
    push_cast
    linarith
  · norm_num
    exact div_neg_of_neg_of_pos (by norm_num) hpR

private theorem realFormula_eq_formula {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : 0 < p) : realFormula (a, b, p) = formula a b p := by
  simp only [realFormula, realDigit_eq_nat ha hb hc hp, Int.cast_natCast, formula]
  by_cases h : digit a b p = 0
  · have he : Real.logb 2 (1 / 2) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    simp only [h, Nat.cast_zero, zero_add, he]
    exact floor_neg_inv hp
  · rw [ite_eq_right h, Int.floor_div_natCast, floor_logb_half _ h, ← Int.natCast_ediv]

/-- Liu's quotient has the same value under the real and executable formulas.
When the quotient has a gap, the value is its greatest gap. For the full
monoid of natural numbers the value is `-1`. -/
theorem openProblem11 (input : ℕ × ℕ × ℕ) (ha : 0 < input.1) (hb : 0 < input.2.1)
    (hc : input.1.Coprime input.2.1) (hp : 0 < input.2.2) :
    let g := realFormula input
    g = formula input.1 input.2.1 input.2.2 ∧
      ((g = -1 ∧ ∀ n, n ∈ quotient input.1 input.2.1 input.2.2) ∨
        ∃ n : ℕ, g = (n : ℤ) ∧ IsGreatest {k | k ∉ quotient input.1 input.2.1 input.2.2} n) := by
  obtain ⟨a, b, p⟩ := input
  dsimp only at ha hb hc hp ⊢
  refine ⟨realFormula_eq_formula ha hb hc hp, ?_⟩
  rw [realFormula_eq_formula ha hb hc hp, formula_eq_frobenius ha hb hc hp]
  by_cases h : (quotientGaps a b p).Nonempty
  · exact Or.inr ⟨_, dite_eq_left h, isGreatest_quotientGap hc hp h⟩
  · refine Or.inl ⟨dite_eq_right h, fun n => ?_⟩
    by_contra hn
    exact h ⟨n, (mem_quotientGaps hc hp).mpr hn⟩

end D5.S3.Arith.NumericalSemigroups.LiuFrobeniusQuotient
