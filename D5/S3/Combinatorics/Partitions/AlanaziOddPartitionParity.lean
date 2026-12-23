/- GID: D5/S3/Combinatorics/Partitions/AlanaziOddPartitionParity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Partitions/AlanaziOddPartitionParity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Strict odd-weight comparison of the two Convention A partition families. -/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import all D5.S3.Combinatorics.Partitions.AlanaziOddPartitionGaps
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Ring.GeomSum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! # Parity bias at odd weight in Convention (A)

The two families of non-unitary partitions are counted by fixed-block gap
series. Pairing consecutive lengths gives a strict coefficient surplus. -/

namespace AlanaziParity

noncomputable section

open PowerSeries

local notation "x" => (X : PowerSeries ℤ)

def geometric (i : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if i ∣ n then 1 else 0

theorem coeff_geometric (i n : ℕ) :
    coeff n (geometric i) = if i ∣ n then 1 else 0 :=
  coeff_mk _ _

theorem geometric_inverse (i : ℕ) (hi : 0 < i) :
    (1 - x ^ i) * geometric i = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one, coeff_geometric]
  by_cases hn : i ≤ n
  · have hd : i ∣ n - i ↔ i ∣ n := Nat.dvd_sub_iff_left hn (dvd_refl i)
    have hz : n ≠ 0 := by omega
    simp only [ite_eq_left hn, coeff_geometric, hd, ite_eq_right hz, sub_self]
  · rw [ite_eq_right hn, sub_zero]
    by_cases hz : n = 0
    · simp [hz]
    · have hd : ¬ i ∣ n := fun h => hn (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h)
      rw [ite_eq_right hd, ite_eq_right hz]

/-- The factors at indices a+1 through a+s, inclusive. -/
def geometricProduct (a : ℕ) : ℕ → PowerSeries ℤ
  | 0 => 1
  | s + 1 => geometricProduct a s * geometric (a + s + 1)

/-- A fixed-length family with minimum half-weight e. -/
def shiftedGaps (s e : ℕ) : PowerSeries ℤ :=
  x ^ e * geometricProduct 0 s

def CoeffNonneg (f : PowerSeries ℤ) : Prop := ∀ n, 0 ≤ coeff n f

private theorem nn_mul {f g : PowerSeries ℤ} (hf : CoeffNonneg f) (hg : CoeffNonneg g) :
    CoeffNonneg (f * g) := fun n => by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

private theorem nn_pow (a : ℕ) : CoeffNonneg (x ^ a) := fun n => by
  rw [coeff_X_pow]
  split <;> decide

theorem geometric_nonneg (i : ℕ) : CoeffNonneg (geometric i) := fun n => by
  rw [coeff_geometric]
  split <;> decide

theorem geometricProduct_nonneg (a s : ℕ) : CoeffNonneg (geometricProduct a s) := by
  induction s with
  | zero => simpa [geometricProduct] using nn_pow 0
  | succ s ih => exact nn_mul ih (geometric_nonneg _)


end

noncomputable section

open Finset PowerSeries

private theorem gapWeight_cons {s : ℕ} (a : ℕ) (g : Fin s → ℕ) :
    gapWeight (Fin.cons a g) = (s + 1) * a + gapWeight g := by
  simp [gapWeight, Fin.sum_univ_succ, Nat.add_sub_add_right]

private instance finiteWeightedGapsAt (s e m : ℕ) : Finite (WeightedGapsAt s e m) := by
  let f (g : WeightedGapsAt s e m) (i : Fin s) : Fin (m + 1) :=
    ⟨g.val i, by
      have hw : 1 ≤ s - i.val := by have := i.isLt; omega
      have hterm : (s - i.val) * g.val i ≤ gapWeight g.val :=
        Finset.single_le_sum (f := fun i : Fin s => (s - i.val) * g.val i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hg := g.property
      have hcoord := Nat.mul_le_mul_right (g.val i) hw
      rw [one_mul] at hcoord
      omega⟩
  exact Finite.of_injective f fun g h hEq =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun hEq i))

private abbrev HeadAt (w d : ℕ) := {a : ℕ // w * a = d}

private theorem headAt_subsingleton (w d : ℕ) (hw : 0 < w) :
    Subsingleton (HeadAt w d) :=
  ⟨fun a b => Subtype.ext (Nat.eq_of_mul_eq_mul_left hw (a.property.trans b.property.symm))⟩

private instance finiteHeadAt (s d : ℕ) : Finite (HeadAt (s + 1) d) := by
  let := headAt_subsingleton (s + 1) d (Nat.succ_pos _)
  infer_instance

private theorem card_headAt (w d : ℕ) (hw : 0 < w) :
    (Nat.card (HeadAt w d) : ℤ) = coeff d (geometric w) := by
  rw [coeff_geometric]
  by_cases h : w ∣ d
  · obtain ⟨a, ha⟩ := h
    let := headAt_subsingleton w d hw
    rw [ite_eq_left (show w ∣ d from ⟨a, ha⟩),
      Nat.card_of_subsingleton (⟨a, ha.symm⟩ : HeadAt w d)]
    rfl
  · let : IsEmpty (HeadAt w d) := ⟨fun a => h ⟨a.val, a.property.symm⟩⟩
    rw [ite_eq_right h, Nat.card_of_isEmpty]
    rfl

/-- Split off the first gap of weight `s + 1`, recording the two degrees in the
same order as the factors in `geometricProduct`. -/
private def gapConvolutionEquiv (s m : ℕ) :
    WeightedGapsAt (s + 1) 0 m ≃
      Σ p : ↥(antidiagonal m), WeightedGapsAt s 0 p.val.1 × HeadAt (s + 1) p.val.2 where
  toFun g := by
    let tail := Fin.tail g.val
    let head := g.val 0
    have hsplit : g.val = Fin.cons head tail := (Fin.cons_self_tail g.val).symm
    have hweight := g.property
    rw [hsplit, gapWeight_cons, add_zero] at hweight
    exact ⟨⟨(gapWeight tail, (s + 1) * head), Finset.mem_antidiagonal.mpr (by omega)⟩,
      ⟨tail, add_zero _⟩, ⟨head, rfl⟩⟩
  invFun z := by
    refine ⟨Fin.cons z.2.2.val z.2.1.val, ?_⟩
    rw [gapWeight_cons, add_zero, z.2.2.property, add_comm]
    have htail := z.2.1.property
    rw [add_zero] at htail
    rw [htail]
    exact Finset.mem_antidiagonal.mp z.1.property
  left_inv g := Subtype.ext (Fin.cons_self_tail g.val)
  right_inv := by
    rintro ⟨⟨⟨d, b⟩, hdb⟩, ⟨⟨g, hg⟩, ⟨a, ha⟩⟩⟩
    change gapWeight g + 0 = d at hg
    change (s + 1) * a = b at ha
    simp only [add_zero] at hg
    subst d
    subst b
    rfl

private theorem card_gaps_zero_shift (s m : ℕ) :
    (Nat.card (WeightedGapsAt s 0 m) : ℤ) = coeff m (geometricProduct 0 s) := by
  induction s generalizing m with
  | zero =>
    rw [geometricProduct, coeff_one]
    by_cases hm : m = 0
    · subst m
      let : Subsingleton (WeightedGapsAt 0 0 0) :=
        ⟨fun g h => Subtype.ext (funext fun i => Fin.elim0 i)⟩
      let empty : WeightedGapsAt 0 0 0 := ⟨fun i => Fin.elim0 i, by simp [gapWeight]⟩
      rw [Nat.card_of_subsingleton empty]
      rfl
    · let : IsEmpty (WeightedGapsAt 0 0 m) := ⟨fun g => hm (by
        simpa [gapWeight] using g.property.symm)⟩
      rw [Nat.card_of_isEmpty, ite_eq_right hm]
      rfl
  | succ s ih =>
    rw [Nat.card_congr (gapConvolutionEquiv s m), Nat.card_sigma, Nat.cast_sum,
      geometricProduct, zero_add, coeff_mul]
    rw [← Finset.sum_attach (antidiagonal m)]
    change (∑ p : ↥(antidiagonal m),
      (Nat.card (WeightedGapsAt s 0 p.val.1 × HeadAt (s + 1) p.val.2) : ℤ)) = _
    exact Finset.sum_congr rfl fun p _ => by
      rw [Nat.card_prod, Nat.cast_mul, ih, card_headAt _ _ (Nat.succ_pos _)]

/-- The exact integer coefficient of the series for nonnegative weighted gaps.
This includes zero length and weights below the shift. -/
theorem card_weightedGapsAt_eq_coeff (s e m : ℕ) :
    (Nat.card (WeightedGapsAt s e m) : ℤ) =
      coeff m ((X : PowerSeries ℤ) ^ e * geometricProduct 0 s) := by
  rw [coeff_X_pow_mul']
  by_cases hem : e ≤ m
  · rw [ite_eq_left hem, ← card_gaps_zero_shift]
    exact congrArg (fun n : ℕ => (n : ℤ)) (Nat.card_congr
      (Equiv.subtypeEquivRight (fun g => by simp only [add_zero]; omega) :
        WeightedGapsAt s e m ≃ WeightedGapsAt s 0 (m - e)))
  · let : IsEmpty (WeightedGapsAt s e m) := ⟨fun g => hem (by have := g.property; omega)⟩
    rw [ite_eq_right hem, Nat.card_of_isEmpty]
    rfl

end

end AlanaziParity

namespace AlanaziOdd

noncomputable section

open AlanaziParity Finset PowerSeries

local notation "x" => (X : PowerSeries ℤ)

def oddLength (h : ℕ) : ℕ := 2 * h - 1
def evenLength (h : ℕ) : ℕ := 2 * h

def aLower (h i : ℕ) : ℕ := 2 * (h - i) - 1
def bOddLower (h i : ℕ) : ℕ := 2 * (h - i)

def ao (h i : ℕ) := aExponent (aLower h i) (2 * i)
def ae (h i : ℕ) := aExponent (aLower h i) (2 * i + 1)
def bo (h i : ℕ) := bExponent (bOddLower h i) (2 * i - 1)
def be (h i : ℕ) := bExponent (aLower h i) (2 * i + 1)

def pure (h : ℕ) : ℕ := 2 * h ^ 2 - 1

theorem aLower_odd {h i : ℕ} (hi : i < h) : Odd (aLower h i) := by
  apply Nat.odd_iff.mpr
  unfold aLower
  omega

theorem pair_exponents {h i : ℕ} (hi : 0 < i) (hh : i < h) :
    ao h i + 2 * i = bo h i + h ∧
    be h i + 4 * i = bo h i + 2 * h ∧
    ae h i = be h i + h := by
  have hao := aExponent_twice (u := 2 * i) (aLower_odd hh)
  have hae := aExponent_twice (u := 2 * i + 1) (aLower_odd hh)
  have hbo := bExponent_twice (l := bOddLower h i) (k := 2 * i - 1)
    (Nat.odd_iff.mpr (by omega))
  have hbe := bExponent_twice (l := aLower h i) (k := 2 * i + 1)
    (Nat.odd_iff.mpr (by omega))
  change 2 * ao h i + 1 = _ at hao
  change 2 * ae h i + 1 = _ at hae
  change 2 * bo h i + 1 = _ at hbo
  change 2 * be h i + 1 = _ at hbe
  obtain ⟨v, rfl⟩ : ∃ v, h = i + (v + 1) := ⟨h - i - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
  have hl : aLower (r + 1 + (v + 1)) (r + 1) = 2 * v + 1 := by
    unfold aLower
    omega
  have hb : bOddLower (r + 1 + (v + 1)) (r + 1) = 2 * v + 2 := by
    unfold bOddLower
    omega
  have hk : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
  rw [hl] at hao hae hbe
  rw [hb, hk] at hbo
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [hao, hae, hbo, hbe]

theorem boundary_exponents {h : ℕ} (hh : 0 < h) :
    ao h 0 = pure h ∧ be h 0 = pure h + h ∧ ae h 0 = pure h + 2 * h := by
  have hao := aExponent_twice (u := 2 * 0) (aLower_odd hh)
  have hae := aExponent_twice (u := 2 * 0 + 1) (aLower_odd hh)
  have hbe := bExponent_twice (l := aLower h 0) (k := 2 * 0 + 1) (by decide)
  change 2 * ao h 0 + 1 = _ at hao
  change 2 * ae h 0 + 1 = _ at hae
  change 2 * be h 0 + 1 = _ at hbe
  obtain ⟨r, rfl⟩ : ∃ r, h = r + 1 := ⟨h - 1, by omega⟩
  have hl : aLower (r + 1) 0 = 2 * r + 1 := by unfold aLower; omega
  rw [hl] at hao hae hbe
  have hp : 0 < 2 * (r + 1) ^ 2 := by positivity
  have hpr := Nat.sub_add_cancel (show 1 ≤ 2 * (r + 1) ^ 2 by omega)
  change pure (r + 1) + 1 = _ at hpr
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [hao, hae, hbe, hpr]

theorem absorbing_index {h : ℕ} (hh : 2 ≤ h) :
    0 < h / 2 ∧ h / 2 < h ∧ 2 * (h / 2) ≤ h ∧ be h (h / 2) ≤ pure h := by
  let i := h / 2
  have hi : 0 < i := by dsimp [i]; omega
  have hih : i < h := by dsimp [i]; omega
  have hb : h = 2 * i ∨ h = 2 * i + 1 := by dsimp [i]; omega
  refine ⟨hi, hih, by omega, ?_⟩
  have hbe := bExponent_twice (l := aLower h i) (k := 2 * i + 1)
    (Nat.odd_iff.mpr (by omega))
  change 2 * be h i + 1 = _ at hbe
  have hp : 0 < 2 * h ^ 2 := by positivity
  have hpr := Nat.sub_add_cancel (show 1 ≤ 2 * h ^ 2 by omega)
  change pure h + 1 = _ at hpr
  obtain ⟨r, hr⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
  change be h i ≤ pure h
  have hnn : 0 ≤ r * r := Nat.zero_le _
  rcases hb with hh' | hh'
  · have hl : aLower h i = 2 * r + 1 := by unfold aLower; omega
    rw [hl] at hbe
    simp only [hh', hr] at hbe hpr ⊢
    nlinarith only [hbe, hpr, hnn]
  · have hl : aLower h i = 2 * r + 3 := by unfold aLower; omega
    rw [hl] at hbe
    simp only [hh', hr] at hbe hpr ⊢
    nlinarith only [hbe, hpr, hnn]

local notation "G" => geometricProduct 0

theorem nn_add {f g : PowerSeries ℤ} (hf : CoeffNonneg f) (hg : CoeffNonneg g) :
    CoeffNonneg (f + g) := fun m => by
  rw [map_add]
  exact add_nonneg (hf m) (hg m)

theorem nn_mul {f g : PowerSeries ℤ} (hf : CoeffNonneg f) (hg : CoeffNonneg g) :
    CoeffNonneg (f * g) := fun m => by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

theorem nn_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ)
    (hf : ∀ i ∈ s, CoeffNonneg (f i)) : CoeffNonneg (∑ i ∈ s, f i) := fun m => by
  rw [map_sum]
  exact Finset.sum_nonneg fun i hi => hf i hi m

theorem nn_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ)
    (hf : ∀ i ∈ s, CoeffNonneg (f i)) : CoeffNonneg (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    intro m
    rw [coeff_one]
    split <;> decide
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact nn_mul (hf i (mem_insert_self ..)) (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem nn_pow (r : ℕ) : CoeffNonneg (x ^ r) := fun m => by
  rw [coeff_X_pow]
  split <;> decide

private def geomSum (r : ℕ) : PowerSeries ℤ := ∑ j ∈ range r, x ^ j

private theorem geomSum_nonneg (r : ℕ) : CoeffNonneg (geomSum r) :=
  nn_sum _ _ fun i _ => nn_pow i

private theorem geomSum_cancel (r : ℕ) : (1 - x) * geomSum r = 1 - x ^ r := by
  rw [mul_comm]
  exact geom_sum_mul_neg x r

/-- The remaining geometric factors after omitting weight one, and possibly another weight. -/
private def factors (s : ℕ) : Finset ℕ := (range s).erase 0
private def product (s : Finset ℕ) : PowerSeries ℤ := ∏ r ∈ s, geometric (r + 1)

private theorem product_nonneg (s : Finset ℕ) : CoeffNonneg (product s) :=
  nn_prod _ _ fun r _ => geometric_nonneg (r + 1)

private theorem geomProduct_eq (s : ℕ) : G s = product (range s) := by
  induction s with
  | zero => simp [geometricProduct, product]
  | succ s ih =>
    rw [geometricProduct, zero_add, ih]
    simp only [product, prod_range_succ]

private theorem remove_one {s : ℕ} (hs : 0 < s) :
    (1 - x) * G s = product (factors s) := by
  rw [geomProduct_eq, product, ← prod_erase_mul (range s) (fun r => geometric (r + 1))
    (mem_range.mpr hs), mul_left_comm]
  rw [show (1 - x) * geometric (0 + 1) = 1 by simpa using geometric_inverse 1 (by decide)]
  simp [product, factors]

private theorem remove_extra {s t : ℕ} (ht : 2 ≤ t) (hs : t ≤ s) :
    (1 - x ^ t) * product (factors s) = product ((factors s).erase (t - 1)) := by
  have hm : t - 1 ∈ factors s := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  unfold product
  rw [← prod_erase_mul (factors s) (fun r => geometric (r + 1)) hm, mul_left_comm,
    Nat.sub_add_cancel (by omega : 1 ≤ t), geometric_inverse t (by omega), mul_one]

private theorem difference_nonneg {a b s : ℕ} (hab : a ≤ b) (hs : 0 < s) :
    CoeffNonneg ((x ^ a - x ^ b) * G s) := by
  have he : x ^ b = x ^ a * x ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
  rw [he]
  convert nn_mul (nn_mul (nn_pow a) (geomSum_nonneg (b - a)))
    (product_nonneg (factors s)) using 1
  rw [← remove_one hs]
  calc
    _ = x ^ a * (1 - x ^ (b - a)) * G s := by ring
    _ = _ := by rw [← geomSum_cancel]; ring

private theorem absorbed_nonneg {a b h : ℕ} (hh : 2 ≤ h) (hab : a ≤ b) :
    CoeffNonneg ((x ^ a - x ^ b) * (1 - x ^ h) * G (evenLength h)) := by
  have he : x ^ b = x ^ a * x ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
  have hs : 0 < evenLength h := by unfold evenLength; omega
  have hle : h ≤ evenLength h := by unfold evenLength; omega
  rw [he]
  convert nn_mul (nn_mul (nn_pow a) (geomSum_nonneg (b - a)))
    (product_nonneg ((factors (evenLength h)).erase (h - 1))) using 1
  rw [← remove_extra hh hle, ← remove_one hs]
  calc
    _ = x ^ a * (1 - x ^ (b - a)) * ((1 - x ^ h) * G (evenLength h)) := by ring
    _ = _ := by rw [← geomSum_cancel (b - a)]; ring

def oddSurplus (h i : ℕ) : PowerSeries ℤ :=
  (x ^ bo h i - x ^ ao h i) * G (oddLength h)

def evenSurplus (h i : ℕ) : PowerSeries ℤ :=
  (x ^ be h i - x ^ ae h i) * G (evenLength h)

def pair (h i : ℕ) : PowerSeries ℤ := oddSurplus h i + evenSurplus h i

def boundary (h : ℕ) : PowerSeries ℤ :=
  -(x ^ ao h 0 * G (oddLength h)) + evenSurplus h 0

def group (h : ℕ) : PowerSeries ℤ := boundary h + ∑ i ∈ Ico 1 h, pair h i

private theorem join_lengths {h : ℕ} (hh : 0 < h) :
    G (oddLength h) = (1 - x ^ evenLength h) * G (evenLength h) := by
  have he : evenLength h = oddLength h + 1 := by unfold evenLength oddLength; omega
  conv_rhs => rw [he, geometricProduct, zero_add, mul_left_comm,
    geometric_inverse _ (by omega), mul_one]

private theorem boundary_formula {h : ℕ} (hh : 0 < h) :
    boundary h = -(x ^ pure h * (1 - x ^ h) * G (evenLength h)) := by
  obtain ⟨hao, hbe, hae⟩ := boundary_exponents hh
  rw [boundary, evenSurplus, hao, hbe, hae, join_lengths hh]
  simp only [pow_add, evenLength, pow_mul]
  ring

private theorem even_formula {h i : ℕ} (he : ae h i = be h i + h) :
    evenSurplus h i = x ^ be h i * (1 - x ^ h) * G (evenLength h) := by
  rw [evenSurplus, he, pow_add]
  ring

private theorem negative_formula {h i : ℕ} (hi : 0 < i) (hih : i < h) (hd : h < 2 * i) :
    pair h i = x ^ be h i *
      ((1 - x ^ h) - x ^ (2 * i - h) * (1 - x ^ (2 * i - h)) * (1 - x ^ evenLength h)) *
      G (evenLength h) := by
  obtain ⟨ha, hb, he⟩ := pair_exponents hi hih
  have hbo : bo h i = be h i + (2 * i - h) + (2 * i - h) := by omega
  have hao : ao h i = be h i + (2 * i - h) := by omega
  rw [pair, oddSurplus, even_formula he, hbo, hao, join_lengths (by omega)]
  simp only [pow_add]
  ring

private theorem negative_numerator_ge_two {h t : ℕ} (ht : 2 ≤ t) (hth : t ≤ h) :
    CoeffNonneg (((1 - x ^ h) - x ^ t * (1 - x ^ t) * (1 - x ^ evenLength h)) *
      G (evenLength h)) := by
  have hs : 0 < evenLength h := by unfold evenLength; omega
  have hle : t ≤ evenLength h := by unfold evenLength; omega
  have hh : x ^ h = x ^ t * x ^ (h - t) := by rw [← pow_add, Nat.add_sub_of_le hth]
  convert nn_add
    (nn_add (nn_mul (geomSum_nonneg t) (product_nonneg ((factors (evenLength h)).erase (t - 1))))
      (nn_mul (nn_mul (nn_pow t) (geomSum_nonneg (h - t))) (product_nonneg (factors (evenLength h)))))
    (nn_mul (nn_mul (nn_pow (t + evenLength h)) (geomSum_nonneg t))
      (product_nonneg (factors (evenLength h)))) using 1
  rw [← remove_extra ht hle, ← remove_one hs]
  calc
    _ = ((1 - x ^ t) ^ 2 + x ^ t * (1 - x ^ (h - t)) +
        x ^ (t + evenLength h) * (1 - x ^ t)) * G (evenLength h) := by
      rw [hh, pow_add]
      ring
    _ = _ := by rw [← geomSum_cancel t, ← geomSum_cancel (h - t)]; ring

private theorem negative_numerator_one_eq {h : ℕ} (hh : 2 ≤ h) :
    ((1 - x ^ h) - x ^ 1 * (1 - x ^ 1) * (1 - x ^ evenLength h)) * G (evenLength h) =
      (1 + x ^ 2 * geomSum (h - 2) + x ^ (evenLength h + 1)) *
        product (factors (evenLength h)) := by
  have hs : 0 < evenLength h := by unfold evenLength; omega
  have he : x ^ h = x ^ 2 * x ^ (h - 2) := by rw [← pow_add, Nat.add_sub_of_le hh]
  rw [← remove_one hs, he, pow_add]
  have hc := geomSum_cancel (h - 2)
  rw [show (1 + x ^ 2 * geomSum (h - 2) + x ^ evenLength h * x ^ 1) * ((1 - x) *
      G (evenLength h)) = ((1 - x) + x ^ 2 * ((1 - x) * geomSum (h - 2)) +
        (x ^ evenLength h * x ^ 1) * (1 - x)) * G (evenLength h) by ring, hc]
  ring

private theorem negative_numerator_one {h : ℕ} (hh : 2 ≤ h) :
    CoeffNonneg (((1 - x ^ h) - x ^ 1 * (1 - x ^ 1) * (1 - x ^ evenLength h)) *
      G (evenLength h)) := by
  rw [negative_numerator_one_eq hh]
  have hone : CoeffNonneg 1 := by simpa using nn_pow 0
  exact nn_mul (nn_add (nn_add hone
      (nn_mul (nn_pow 2) (geomSum_nonneg (h - 2)))) (nn_pow (evenLength h + 1)))
    (product_nonneg (factors (evenLength h)))

theorem pair_nonneg {h i : ℕ} (hi : 0 < i) (hih : i < h) :
    CoeffNonneg (pair h i) := by
  obtain ⟨ha, _, he⟩ := pair_exponents hi hih
  by_cases hd : 2 * i ≤ h
  · exact nn_add (difference_nonneg (by omega) (by unfold oddLength; omega))
      (difference_nonneg (by omega) (by unfold evenLength; omega))
  · rw [negative_formula hi hih (by omega)]
    have ht : 1 ≤ 2 * i - h := by omega
    have hle : 2 * i - h ≤ h := by omega
    have hcoeff : CoeffNonneg (((1 - x ^ h) - x ^ (2 * i - h) *
        (1 - x ^ (2 * i - h)) * (1 - x ^ evenLength h)) * G (evenLength h)) := by
      by_cases h1 : 2 * i - h = 1
      · rw [h1]
        exact negative_numerator_one (by omega)
      · exact negative_numerator_ge_two (by omega) hle
    rw [mul_assoc]
    exact nn_mul (nn_pow _) hcoeff

private theorem absorbed_decomposition {h : ℕ} (hh : 2 ≤ h) :
    group h = (oddSurplus h (h / 2) +
       ((x ^ be h (h / 2) - x ^ pure h) * (1 - x ^ h) * G (evenLength h))) +
       ∑ i ∈ (Ico 1 h).erase (h / 2), pair h i := by
  obtain ⟨hi, hih, _, _⟩ := absorbing_index hh
  obtain ⟨_, _, he⟩ := pair_exponents hi hih
  have hm : h / 2 ∈ Ico 1 h := mem_Ico.mpr ⟨by omega, hih⟩
  rw [group, ← sum_erase_add _ _ hm, boundary_formula (by omega), pair, even_formula he]
  ring

theorem group_reserve {h : ℕ} (hh : 2 ≤ h) :
    ∀ m, coeff m (∑ i ∈ (Ico 1 h).erase (h / 2), pair h i) ≤ coeff m (group h) := by
  obtain ⟨hi, hih, hd, hbp⟩ := absorbing_index hh
  obtain ⟨ha, _, _⟩ := pair_exponents hi hih
  intro m
  rw [absorbed_decomposition hh, map_add]
  have ho : CoeffNonneg (oddSurplus h (h / 2)) :=
    difference_nonneg (by omega) (by unfold oddLength; omega)
  have hn := nn_add ho (absorbed_nonneg hh hbp) m
  omega

theorem group_nonneg {h : ℕ} (hh : 2 ≤ h) : CoeffNonneg (group h) := fun m => by
  have hn := nn_sum ((Ico 1 h).erase (h / 2)) (pair h) (fun i hi =>
    have hm := mem_Ico.mp (mem_of_mem_erase hi)
    pair_nonneg (by omega) hm.2) m
  exact le_trans hn (group_reserve hh m)

private theorem remove_one_eq_tail (s : ℕ) : product (factors (s + 1)) = geometricProduct 1 s := by
  rw [← remove_one (Nat.succ_pos s)]
  have split : G (s + 1) = geometric 1 * geometricProduct 1 s := by
    induction s with
    | zero => simp [geometricProduct]
    | succ s ih =>
      change G (s + 1) * geometric (0 + (s + 1) + 1) =
        geometric 1 * (geometricProduct 1 s * geometric (1 + s + 1))
      rw [ih, mul_assoc, show 0 + (s + 1) + 1 = 1 + s + 1 by omega]
  rw [split, ← mul_assoc]
  rw [show (1 - x) * geometric 1 = 1 by simpa using geometric_inverse 1 (by decide), one_mul]

theorem group_one : group 1 = -(x * geometric 2) := by
  rw [group, boundary_formula (by decide)]
  rw [show Ico 1 1 = ∅ by decide, sum_empty, add_zero]
  change -(x ^ 1 * (1 - x ^ 1) * G 2) = _
  rw [mul_assoc, pow_one, remove_one (by decide : 0 < 2), remove_one_eq_tail 1]
  simp [geometricProduct]

theorem group_two : group 2 = x ^ 5 * (1 + x) * (geometric 3 * geometric 4) := by
  rw [absorbed_decomposition (by decide : 2 ≤ 2)]
  rw [show (Ico 1 2).erase (2 / 2) = ∅ by decide, sum_empty, add_zero]
  change ((x ^ 5 - x ^ 5) * G 3) + (x ^ 5 - x ^ 7) * (1 - x ^ 2) * G 4 = _
  rw [sub_self, zero_mul, zero_add]
  have hfactor : x ^ 5 - x ^ 7 = x ^ 5 * (1 + x) * (1 - x) := by ring
  rw [hfactor]
  calc
    _ = x ^ 5 * (1 + x) * ((1 - x ^ 2) * ((1 - x) * G 4)) := by ring
    _ = _ := by
      rw [remove_one (by decide : 0 < 4), remove_extra (by decide : 2 ≤ 2) (by decide : 2 ≤ 4)]
      rw [show (factors 4).erase (2 - 1) = {2, 3} by decide]
      simp [product]

theorem pair_three_two :
    pair 3 2 = x ^ 8 * (1 + x ^ 2 + x ^ 7) * geometricProduct 1 5 := by
  rw [negative_formula (by decide : 0 < 2) (by decide : 2 < 3) (by decide : 3 < 2 * 2)]
  change x ^ 8 * ((1 - x ^ 3) - x ^ 1 * (1 - x ^ 1) * (1 - x ^ evenLength 3)) *
    G (evenLength 3) = _
  rw [mul_assoc, negative_numerator_one_eq (by decide : 2 ≤ 3)]
  change x ^ 8 * ((1 + x ^ 2 * geomSum 1 + x ^ 7) * product (factors 6)) = _
  rw [remove_one_eq_tail 5]
  simp [geomSum, mul_assoc]

private theorem coeff_mul_lower {f g : PowerSeries ℤ} (hf : CoeffNonneg f)
    (hg : CoeffNonneg g) (r u : ℕ) :
    coeff r f * coeff u g ≤ coeff (r + u) (f * g) := by
  rw [coeff_mul]
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => coeff p.1 f * coeff p.2 g)
    (fun p _ => mul_nonneg (hf _) (hg _)) (a := (r, u)) (by simp)

private theorem geometric_34_lower {r : ℕ} (hr : r = 3 ∨ r = 4 ∨ 6 ≤ r) :
    1 ≤ coeff r (geometric 3 * geometric 4) := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, r = 3 * a + 4 * b := by
    rcases hr with rfl | rfl | hr
    · exact ⟨1, 0, by decide⟩
    · exact ⟨0, 1, by decide⟩
    · rcases show r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 by omega with h | h | h
      · exact ⟨r / 3, 0, by omega⟩
      · exact ⟨(r - 4) / 3, 1, by omega⟩
      · exact ⟨(r - 8) / 3, 2, by omega⟩
  rw [hab]
  have hm := coeff_mul_lower (geometric_nonneg 3) (geometric_nonneg 4) (3 * a) (4 * b)
  simpa [coeff_geometric] using hm

private theorem group_two_coeff {m : ℕ} (hm : 6 ≤ m) :
    coeff m (group 2) =
      coeff (m - 5) (geometric 3 * geometric 4) + coeff (m - 6) (geometric 3 * geometric 4) := by
  rw [group_two, mul_add, mul_one, ← pow_succ, add_mul, map_add,
    coeff_X_pow_mul', coeff_X_pow_mul', ite_eq_left (by omega), ite_eq_left hm]

theorem group_two_lower {m : ℕ} (hm : 8 ≤ m) : 1 ≤ coeff m (group 2) := by
  rw [group_two_coeff (by omega)]
  have h₁ := nn_mul (geometric_nonneg 3) (geometric_nonneg 4) (m - 5)
  have h₂ := nn_mul (geometric_nonneg 3) (geometric_nonneg 4) (m - 6)
  rcases show m = 8 ∨ m = 9 ∨ m = 10 ∨ 11 ≤ m by omega with h | h | h | h
  · have := geometric_34_lower (r := m - 5) (by omega)
    omega
  · have := geometric_34_lower (r := m - 5) (by omega)
    omega
  · have := geometric_34_lower (r := m - 6) (by omega)
    omega
  · have := geometric_34_lower (r := m - 5) (by omega)
    omega

theorem group_two_strict {m : ℕ} (hm : 8 ≤ m) (ho : Odd m) (hne : m ≠ 11) :
    2 ≤ coeff m (group 2) := by
  have hp := Nat.odd_iff.mp ho
  rw [group_two_coeff (by omega)]
  have h₁ := geometric_34_lower (r := m - 5) (by omega)
  have h₂ := geometric_34_lower (r := m - 6) (by omega)
  omega

private theorem coeff_geometricProduct_1_5_three :
    1 ≤ coeff 3 (geometricProduct 1 5) := by
  have h₂ := coeff_mul_lower (geometric_nonneg 2) (geometric_nonneg 3) 0 3
  have hz : 1 ≤ coeff 3 (geometricProduct 1 2) := by
    simpa [geometricProduct, coeff_geometric] using h₂
  have step (s : ℕ) (hs : 1 ≤ coeff 3 (geometricProduct 1 s)) :
      1 ≤ coeff 3 (geometricProduct 1 (s + 1)) := by
    have h := coeff_mul_lower (geometricProduct_nonneg 1 s) (geometric_nonneg (1 + s + 1)) 3 0
    simp only [Nat.add_zero, coeff_geometric, dvd_zero, ite_true, mul_one] at h
    exact hs.trans h
  exact step 4 (step 3 (step 2 hz))

theorem group_three_at_eleven : 1 ≤ coeff 11 (group 3) := by
  have hr := group_reserve (h := 3) (by decide) 11
  rw [show (Ico 1 3).erase (3 / 2) = {2} by decide, sum_singleton, pair_three_two] at hr
  rw [mul_assoc, coeff_X_pow_mul', ite_eq_left (by decide : 8 ≤ 11)] at hr
  change coeff 3 ((1 + x ^ 2 + x ^ 7) * geometricProduct 1 5) ≤ _ at hr
  rw [add_mul, add_mul, one_mul, map_add, map_add] at hr
  have h₁ := nn_mul (nn_pow 2) (geometricProduct_nonneg 1 5) 3
  have h₂ := nn_mul (nn_pow 7) (geometricProduct_nonneg 1 5) 3
  have h₃ := coeff_geometricProduct_1_5_three
  omega

theorem group_one_coeff (m : ℕ) :
    coeff m (group 1) = if Odd m then -1 else 0 := by
  rw [group_one, map_neg, ← pow_one x, coeff_X_pow_mul', coeff_geometric]
  by_cases hm : 1 ≤ m
  · rw [ite_eq_left hm]
    by_cases ho : Odd m
    · have hd : 2 ∣ m - 1 := Nat.dvd_iff_mod_eq_zero.mpr (by have := Nat.odd_iff.mp ho; omega)
      simp [ho, hd]
    · have hd : ¬ 2 ∣ m - 1 := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.odd_iff] at *
        omega
      simp [ho, hd]
  · have hz : m = 0 := by omega
    simp [hz]

end

noncomputable section

open AlanaziParity Finset PowerSeries

def parity (b : Bool) : ℕ := if b then 0 else 1

def indices (b : Bool) (h : ℕ) (e : Bool) : Finset ℕ :=
  if b && !e then Ico 1 h else range h

def lower (b : Bool) (h : ℕ) (e : Bool) (i : ℕ) : ℕ :=
  if b && !e then bOddLower h i else aLower h i

def upper (b : Bool) (e : Bool) (i : ℕ) : ℕ :=
  if e then 2 * i + 1 else if b then 2 * i - 1 else 2 * i

def length (h : ℕ) (e : Bool) : ℕ :=
  if e then evenLength h else oddLength h

def exponent (b : Bool) (h : ℕ) (e : Bool) (i : ℕ) : ℕ :=
  if b then bExponent (lower b h e i) (upper b e i)
  else aExponent (lower b h e i) (upper b e i)

private theorem tag_shape {b e : Bool} {h i : ℕ} (hi : i ∈ indices b h e) :
    0 < lower b h e i ∧ (if b then Odd (upper b e i) else Odd (lower b h e i)) ∧
      lower b h e i + upper b e i = length h e := by
  cases b <;> cases e <;>
    simp [indices, lower, upper, length, aLower, bOddLower, evenLength, oddLength,
      Nat.odd_iff] at hi ⊢ <;> omega

private theorem tag_unique (b : Bool) {h h' i i' : ℕ} {e e' : Bool}
    (hi : i ∈ indices b h e) (hi' : i' ∈ indices b h' e')
    (hl : lower b h e i = lower b h' e' i')
    (hu : upper b e i = upper b e' i') :
    h = h' ∧ e = e' ∧ i = i' := by
  have hs := (tag_shape hi).2.2
  have hs' := (tag_shape hi').2.2
  cases b <;> cases e <;> cases e' <;>
    simp [lower, upper, length, aLower, bOddLower, evenLength, oddLength, indices]
      at hi hi' hl hu hs hs' ⊢ <;> omega

private theorem tag_exists (b : Bool) {m l u : ℕ} (hl : 0 < l) (hs : l + u ≤ m)
    (ho : if b then Odd u else Odd l) :
    ∃ h ∈ Icc 1 (m + 1), ∃ (e : Bool) (i : ℕ), i ∈ indices b h e ∧
      lower b h e i = l ∧ upper b e i = u := by
  let h := (l + u + 1) / 2
  have hh : h ∈ Icc 1 (m + 1) := mem_Icc.mpr ⟨by dsimp [h]; omega, by dsimp [h]; omega⟩
  refine ⟨h, hh, ?_⟩
  cases b
  · have hop : l % 2 = 1 := Nat.odd_iff.mp ho
    by_cases hu : u % 2 = 0
    · refine ⟨false, u / 2, ?_⟩
      simp [h, indices, lower, upper, aLower]
      omega
    · refine ⟨true, u / 2, ?_⟩
      simp [h, indices, lower, upper, aLower]
      omega
  · have hop : u % 2 = 1 := Nat.odd_iff.mp ho
    by_cases hp : (l + u) % 2 = 0
    · refine ⟨true, u / 2, ?_⟩
      simp [h, indices, lower, upper, aLower]
      omega
    · refine ⟨false, (u + 1) / 2, ?_⟩
      simp [h, indices, lower, upper, bOddLower]
      omega

private abbrev Tagged (b : Bool) (m : ℕ) :=
  Σ h : ↥(Icc 1 (m + 1)), Σ e : Bool, Σ i : ↥(indices b h.val e),
    FixedFamily (parity b) (lower b h.val e i.val) (upper b e i.val) (2 * m + 1)

private def untag (b : Bool) (m : ℕ) (t : Tagged b m) :
    {q : Nat.Partition (2 * m + 1) // InConventionA (parity b) q} := by
  rcases t with ⟨h, e, i, q⟩
  refine ⟨q.val, q.property.1, ?_⟩
  rw [q.property.2.1]
  exact (tag_shape i.property).1

private def taggedEquiv (b : Bool) (m : ℕ) :
    Tagged b m ≃ {q : Nat.Partition (2 * m + 1) // InConventionA (parity b) q} :=
  Equiv.ofBijective (untag b m) ⟨by
    rintro ⟨h, e, i, q⟩ ⟨h', e', i', q'⟩ he
    have hq : q.val = q'.val := congrArg Subtype.val he
    have hl := q.property.2.1.symm.trans ((congrArg (lowerCount (parity b)) hq).trans q'.property.2.1)
    have hu := q.property.2.2.symm.trans ((congrArg (upperCount (parity b)) hq).trans q'.property.2.2)
    obtain ⟨hh, he, hi⟩ := tag_unique b i.property i'.property hl hu
    have hsub : h = h' := Subtype.ext hh
    subst h'
    subst e'
    have hisub : i = i' := Subtype.ext hi
    subst i'
    have hqsub : q = q' := Subtype.ext hq
    subst q'
    rfl, by
    rintro ⟨q, hq, hl⟩
    let l := lowerCount (parity b) q
    let u := upperCount (parity b) q
    have hs : l + u ≤ m := (counts_add _ q).trans_le (length_le_half hq)
    have ho : if b then Odd u else Odd l := by
      cases b
      · exact odd_lower ⟨q, hq, rfl, rfl⟩
      · exact odd_upper ⟨q, hq, rfl, rfl⟩
    obtain ⟨h, hh, e, i, hi, hli, hui⟩ := tag_exists b hl hs ho
    refine ⟨⟨⟨h, hh⟩, e, ⟨i, hi⟩, ⟨q, hq, hli.symm, hui.symm⟩⟩, rfl⟩⟩

def series (b : Bool) (h : ℕ) : PowerSeries ℤ :=
  (∑ i ∈ indices b h true, shiftedGaps (length h true) (exponent b h true i)) +
  (∑ i ∈ indices b h false, shiftedGaps (length h false) (exponent b h false i))

private theorem fixed_card (b e : Bool) (h i m : ℕ) (hi : i ∈ indices b h e) :
    (Nat.card (FixedFamily (parity b) (lower b h e i) (upper b e i) (2 * m + 1)) : ℤ) =
      coeff m (shiftedGaps (length h e) (exponent b h e i)) := by
  obtain ⟨hl, ho, hs⟩ := tag_shape hi
  cases b
  · simp only [parity, Bool.false_eq_true, ite_false]
    rw [Nat.card_congr (aGapEquiv _ _ m ho), card_weightedGapsAt_eq_coeff, hs]
    rfl
  · simp only [parity, ite_true]
    rw [Nat.card_congr (bGapEquiv _ _ m hl ho), card_weightedGapsAt_eq_coeff, hs]
    rfl

private theorem card_at (b e : Bool) (h m : ℕ) :
    (Nat.card (Σ i : ↥(indices b h e),
      FixedFamily (parity b) (lower b h e i.val) (upper b e i.val) (2 * m + 1)) : ℤ) =
      coeff m (∑ i ∈ indices b h e, shiftedGaps (length h e) (exponent b h e i)) := by
  rw [Nat.card_sigma, Nat.cast_sum, map_sum, ← Finset.sum_attach (indices b h e),
    Finset.attach_eq_univ]
  exact Finset.sum_congr rfl fun i _ => fixed_card b e h i.val m i.property

theorem card_eq_coeff (b : Bool) (m : ℕ) :
    (count (parity b) (2 * m + 1) : ℤ) = coeff m (∑ h ∈ Icc 1 (m + 1), series b h) := by
  classical
  rw [count, ← Nat.card_congr (taggedEquiv b m), Nat.card_sigma, Nat.cast_sum, map_sum,
    ← Finset.sum_attach (Icc 1 (m + 1)), Finset.attach_eq_univ]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Nat.card_sigma, Fintype.sum_bool, Nat.cast_add,
    card_at b false h.val m, card_at b true h.val m, series, map_add, add_comm]

private theorem erase_zero_range (h : ℕ) : (range h).erase 0 = Ico 1 h := by
  ext i
  simp
  omega

theorem series_difference {h : ℕ} (hh : 0 < h) :
    series true h - series false h = group h := by
  have hz : 0 ∈ range h := mem_range.mpr hh
  change ((∑ i ∈ range h, shiftedGaps (evenLength h) (be h i)) +
      ∑ i ∈ Ico 1 h, shiftedGaps (oddLength h) (bo h i)) -
    ((∑ i ∈ range h, shiftedGaps (evenLength h) (ae h i)) +
      ∑ i ∈ range h, shiftedGaps (oddLength h) (ao h i)) = _
  unfold group boundary pair oddSurplus evenSurplus shiftedGaps
  rw [← sum_erase_add _ _ hz, ← sum_erase_add _ _ hz, ← sum_erase_add _ _ hz, erase_zero_range]
  simp only [sum_add_distrib, sub_mul, sum_sub_distrib]
  ring

theorem margin (m : ℕ) (hm : 8 ≤ m) :
    1 ≤ ∑ h ∈ Icc 1 (m + 1), coeff m (group h) := by
  classical
  let s := (Icc 1 (m + 1)).erase 1
  have h₁ : 1 ∈ Icc 1 (m + 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h₂ : 2 ∈ s := mem_erase.mpr ⟨by decide, mem_Icc.mpr ⟨by decide, by omega⟩⟩
  have h₃ : 3 ∈ s := mem_erase.mpr ⟨by decide, mem_Icc.mpr ⟨by decide, by omega⟩⟩
  have hn : ∀ h ∈ s, 0 ≤ coeff m (group h) := fun h hs => by
    obtain ⟨hne, hh⟩ := mem_erase.mp hs
    have hge := (mem_Icc.mp hh).1
    exact group_nonneg (by omega) m
  rw [← sum_erase_add _ _ h₁, group_one_coeff]
  change 1 ≤ (∑ h ∈ s, coeff m (group h)) + _
  by_cases ho : Odd m
  · rw [ite_eq_left ho]
    by_cases he : m = 11
    · have hsum := Finset.sum_le_sum_of_subset_of_nonneg
        (show {2, 3} ⊆ s by
          intro h hs
          simp only [mem_insert, mem_singleton] at hs
          rcases hs with rfl | rfl
          · exact h₂
          · exact h₃)
        (fun h hs _ => hn h hs)
      rw [sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)), sum_singleton] at hsum
      have hleft := group_two_lower hm
      have hright : 1 ≤ coeff m (group 3) := he ▸ group_three_at_eleven
      omega
    · have hsum := Finset.single_le_sum hn h₂
      have hstrict := group_two_strict hm ho he
      omega
  · rw [ite_eq_right ho]
    have hsum := Finset.single_le_sum hn h₂
    have hleft := group_two_lower hm
    omega

theorem odd_convention_A (n : ℕ) (hn : Odd n) (hgt : 15 < n) :
    count 1 n < count 0 n := by
  obtain ⟨m, rfl⟩ := hn
  have hm : 8 ≤ m := by omega
  have hleft := card_eq_coeff false m
  have hright := card_eq_coeff true m
  change (count 1 (2 * m + 1) : ℤ) = _ at hleft
  change (count 0 (2 * m + 1) : ℤ) = _ at hright
  have hdiff : (count 0 (2 * m + 1) : ℤ) - count 1 (2 * m + 1) =
      ∑ h ∈ Icc 1 (m + 1), coeff m (group h) := by
    rw [hleft, hright, ← map_sub, ← sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [series_difference (by have := (mem_Icc.mp hh).1; omega)]
  have hmargin := margin m hm
  omega

end

open AlanaziParity

/-- The source predicates on Mathlib partitions, with the two blocks specified
by their parities. The existential only concerns the lower block. -/
@[expose] public def PublishedFamily {n : ℕ} (p : ℕ) (q : Nat.Partition n) : Prop :=
  (1 ∉ q.parts) ∧
  (q.parts.filter (fun a => a % 2 = p)).Nodup ∧
  (∃ a ∈ q.parts, a % 2 = p) ∧
  ∀ a ∈ q.parts, ∀ b ∈ q.parts, a % 2 = p → b % 2 = 1 - p → a < b

private theorem source_predicate {n p : ℕ} (hp : p ≤ 1) (q : Nat.Partition n) :
    InConventionA p q ↔ PublishedFamily p q := by
  unfold InConventionA InSeparatedFamily lowerCount PublishedFamily
  rw [Multiset.card_pos_iff_exists_mem]
  simp only [Multiset.mem_filter]
  constructor
  · rintro ⟨⟨h1, hd, hs⟩, hl⟩
    refine ⟨h1, hd, hl, fun a ha b hb hap hbp => hs a ha b hb hap ?_⟩
    omega
  · rintro ⟨h1, hd, hl, hs⟩
    refine ⟨⟨h1, hd, fun a ha b hb hap hbp => hs a ha b hb hap ?_⟩, hl⟩
    omega

private theorem source_count {n p : ℕ} (hp : p ≤ 1) :
    count p n = Nat.card {q : Nat.Partition n // PublishedFamily p q} :=
  Nat.card_congr (Equiv.subtypeEquivRight (source_predicate hp))

public theorem published (n : ℕ) (hn : Odd n) (hgt : 15 < n) :
    Nat.card {q : Nat.Partition n // PublishedFamily 1 q} <
      Nat.card {q : Nat.Partition n // PublishedFamily 0 q} := by
  rw [← source_count (by decide : 1 ≤ 1), ← source_count (by decide : 0 ≤ 1)]
  exact odd_convention_A n hn hgt

end AlanaziOdd
