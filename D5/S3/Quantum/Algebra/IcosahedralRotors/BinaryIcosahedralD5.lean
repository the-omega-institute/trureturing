/- GID: D5/S3/Quantum/Algebra/IcosahedralRotors/BinaryIcosahedralD5
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/IcosahedralRotors/BinaryIcosahedralD5
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The 120 golden half-icosians form a perfect double cover of A5. -/

import D5.S0.Carrier.Ring
import Mathlib.Algebra.Quaternion
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import OmegaBuild.Commands

/-! The binary icosahedral group in doubled golden coordinates. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4096

namespace D5.S3.Quantum.Algebra.IcosahedralRotors.BinaryIcosahedralD5

open scoped commutatorElement
open D5.S0.Carrier (GoldenInt)

/-- Doubled coordinates in the Hamilton basis, in scalar, i, j, k order. -/
abbrev Icosian := Quaternion GoldenInt

/-- The real embedding of the golden quadratic integers. -/
noncomputable def goldenEmbedding : GoldenInt →+* ℝ where
  toFun x := (x.a : ℝ) + (x.b : ℝ) * Real.goldenRatio
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by
    simp only [D5.S0.Carrier.a_add, D5.S0.Carrier.b_add, Int.cast_add]
    ring
  map_mul' x y := by
    simp only [D5.S0.Carrier.a_mul, D5.S0.Carrier.b_mul, Int.cast_add, Int.cast_mul]
    linear_combination -(x.b : ℝ) * (y.b : ℝ) * Real.goldenRatio_sq

private theorem golden_injective : Function.Injective goldenEmbedding := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  change (x.a : ℝ) + (x.b : ℝ) * Real.goldenRatio = 0 at hx
  have hb : x.b = 0 := by
    by_contra h
    have hb' : (x.b : ℝ) ≠ 0 := by exact_mod_cast h
    have hrat : Real.goldenRatio = ((-x.a : ℤ) : ℝ) / x.b := by
      apply (eq_div_iff hb').2
      push_cast
      linear_combination hx
    exact (Real.goldenRatio_irrational.ne_rational (-x.a) x.b) hrat
  have ha : x.a = 0 := by
    rw [hb, Int.cast_zero, zero_mul, add_zero] at hx
    exact_mod_cast hx
  exact GoldenInt.ext ha hb

/-- Convert the doubled coefficients to real quaternion coordinates. -/
noncomputable def Icosian.toQuaternion (q : Icosian) : Quaternion ℝ :=
  ⟨goldenEmbedding q.re / 2, goldenEmbedding q.imI / 2,
    goldenEmbedding q.imJ / 2, goldenEmbedding q.imK / 2⟩

private theorem icosian_injective : Function.Injective Icosian.toQuaternion := by
  intro p q h
  apply Quaternion.ext
  all_goals
    apply golden_injective
    first
    | have he := congrArg (fun p : Quaternion ℝ => p.re) h
      change goldenEmbedding p.re / 2 = goldenEmbedding q.re / 2 at he
      linarith only [he]
    | have he := congrArg (fun p : Quaternion ℝ => p.imI) h
      change goldenEmbedding p.imI / 2 = goldenEmbedding q.imI / 2 at he
      linarith only [he]
    | have he := congrArg (fun p : Quaternion ℝ => p.imJ) h
      change goldenEmbedding p.imJ / 2 = goldenEmbedding q.imJ / 2 at he
      linarith only [he]
    | have he := congrArg (fun p : Quaternion ℝ => p.imK) h
      change goldenEmbedding p.imK / 2 = goldenEmbedding q.imK / 2 at he
      linarith only [he]

private theorem real_mul_iff (p q r : Icosian) :
    r.toQuaternion = p.toQuaternion * q.toQuaternion ↔ r + r = p * q := by
  simp only [QuaternionAlgebra.ext_iff, Icosian.toQuaternion, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]
  simp only [← golden_injective.eq_iff, map_add, map_sub, map_mul]
  constructor
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    exact ⟨by linear_combination 4 * h₀, by linear_combination 4 * h₁,
      by linear_combination 4 * h₂, by linear_combination 4 * h₃⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    exact ⟨by linear_combination h₀ / 4, by linear_combination h₁ / 4,
      by linear_combination h₂ / 4, by linear_combination h₃ / 4⟩

private theorem real_star (q : Icosian) :
    (star q).toQuaternion = star q.toQuaternion := by
  ext <;> simp [Icosian.toQuaternion, neg_div]

private instance : DecidableEq Icosian := fun q r =>
  decidable_of_iff
    (q.re = r.re ∧ q.imI = r.imI ∧ q.imJ = r.imJ ∧ q.imK = r.imK)
    QuaternionAlgebra.ext_iff.symm

private def pack (p : Fin 4 → GoldenInt) : Icosian := ⟨p 0, p 1, p 2, p 3⟩

private def signed (b : Bool) (a : GoldenInt) : GoldenInt := if b then -a else a

/-- Coordinate orders of the even permutations of four places. -/
private def evenOrders : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2), (1, 0, 3, 2),
   (1, 2, 0, 3), (1, 3, 2, 0), (2, 0, 1, 3), (2, 1, 3, 0),
   (2, 3, 0, 1), (3, 0, 2, 1), (3, 1, 0, 2), (3, 2, 1, 0)]

/-- The three families of doubled icosian coordinates. -/
private def points : List Icosian :=
  let axes := (List.finRange 4).flatMap fun i =>
    [pack (fun j => if j = i then 2 else 0), pack (fun j => if j = i then -2 else 0)]
  let corners := (List.range 16).map fun n =>
    pack (fun j => signed (n.testBit (3 - j.val)) 1)
  let golden := evenOrders.flatMap fun (a, b, c, d) =>
    (List.range 8).map fun n =>
      let p : Fin 4 → GoldenInt := ![0, signed (n.testBit 2) 1,
        signed (n.testBit 1) ⟨-1, 1⟩, signed (n.testBit 0) ⟨0, 1⟩]
      ⟨p a, p b, p c, p d⟩
  axes ++ corners ++ golden

private theorem points_length : points.length = 120 := by decide

/-- An index into the ordered families of 8, 16 and 96 golden half-icosians. -/
def BinaryIcosahedral := Fin 120

instance : DecidableEq BinaryIcosahedral := inferInstanceAs (DecidableEq (Fin 120))

instance : Fintype BinaryIcosahedral := inferInstanceAs (Fintype (Fin 120))

/-- The doubled golden coordinates of a binary icosahedral element. -/
def doubled (g : BinaryIcosahedral) : Icosian :=
  points.get (Fin.cast points_length.symm g)

private theorem doubled_injective : Function.Injective doubled := by
  have hn : points.Nodup := by decide +kernel
  intro g h hgh
  exact Fin.ext (congrArg Fin.val (hn.injective_get hgh))

private theorem doubled_norm (g : BinaryIcosahedral) : Quaternion.normSq (doubled g) = 4 := by
  have cert : ∀ i : Fin 120, Quaternion.normSq (doubled i) = 4 := by decide +kernel
  exact cert g

private noncomputable def realPoint (g : BinaryIcosahedral) : Quaternion ℝ :=
  (doubled g).toQuaternion

private theorem realPoint_injective : Function.Injective realPoint :=
  icosian_injective.comp doubled_injective

private theorem realPoint_norm (g : BinaryIcosahedral) : Quaternion.normSq (realPoint g) = 1 := by
  have h := congrArg goldenEmbedding (doubled_norm g)
  simp only [Quaternion.normSq_def', map_add, map_pow, map_ofNat] at h
  simp only [realPoint, Icosian.toQuaternion, Quaternion.normSq_def']
  change (goldenEmbedding (doubled g).re / 2) ^ 2 +
    (goldenEmbedding (doubled g).imI / 2) ^ 2 +
    (goldenEmbedding (doubled g).imJ / 2) ^ 2 +
    (goldenEmbedding (doubled g).imK / 2) ^ 2 = 1
  linear_combination h / 4


/- The transition rows are checked against the doubled Hamilton product.
   The words are checked by replay from the scalar unit. -/

private def leftS : Array Nat :=
  #[112, 119, 94, 89, 52, 51, 26, 29, 40, 36, 66, 57, 72, 84, 98,
    110, 105, 101, 83, 79, 62, 69, 35, 47, 90, 75, 44, 7, 6, 43,
    76, 93, 16, 81, 74, 49, 54, 77, 86, 15, 68, 28, 17, 41, 46,
    14, 27, 67, 32, 116, 4, 102, 97, 5, 115, 39, 88, 73, 56, 13,
    18, 63, 78, 95, 42, 12, 92, 108, 107, 91, 19, 45, 24, 38, 60,
    21, 10, 59, 33, 31, 82, 11, 113, 37, 34, 118, 20, 85, 2, 58,
    70, 30, 25, 65, 61, 3, 8, 99, 104, 53, 50, 111, 100, 23, 64,
    117, 9, 103, 96, 22, 114, 71, 80, 1, 48, 109, 106, 55, 0, 87]

private def leftT : Array Nat :=
  #[8, 23, 17, 14, 20, 11, 18, 13, 16, 4, 2, 9, 6, 12, 10,
    0, 1, 21, 19, 7, 22, 3, 5, 15, 105, 38, 70, 73, 78, 65,
    33, 110, 97, 46, 62, 81, 86, 57, 41, 102, 113, 30, 54, 89, 94,
    49, 25, 118, 74, 66, 34, 106, 109, 37, 69, 77, 90, 50, 26, 114,
    117, 29, 53, 93, 82, 58, 42, 98, 101, 45, 61, 85, 60, 84, 99,
    43, 44, 100, 83, 59, 52, 92, 115, 27, 28, 116, 91, 51, 68, 76,
    107, 35, 36, 108, 75, 67, 24, 119, 88, 55, 48, 95, 112, 31, 40,
    103, 80, 63, 56, 87, 96, 47, 32, 111, 72, 71, 64, 79, 104, 39]

private def conjugates : Array Nat :=
  #[0, 1, 3, 2, 5, 4, 7, 6, 15, 14, 13, 12, 11, 10, 9,
    8, 23, 22, 21, 20, 19, 18, 17, 16, 31, 30, 29, 28, 27, 26,
    25, 24, 39, 38, 37, 36, 35, 34, 33, 32, 47, 46, 45, 44, 43,
    42, 41, 40, 51, 50, 49, 48, 55, 54, 53, 52, 59, 58, 57, 56,
    63, 62, 61, 60, 67, 66, 65, 64, 71, 70, 69, 68, 77, 76, 79,
    78, 73, 72, 75, 74, 85, 84, 87, 86, 81, 80, 83, 82, 93, 92,
    95, 94, 89, 88, 91, 90, 102, 103, 100, 101, 98, 99, 96, 97, 110,
    111, 108, 109, 106, 107, 104, 105, 118, 119, 116, 117, 114, 115, 112, 113]

private def words : Array String :=
  #["", "111", "110011000", "011001", "111101100", "101100", "100110001", "111100110001",
    "1", "11101100", "10011000", "1101100", "00110001", "0110011", "0011000", "11111",
    "11", "1110011000", "1100110001", "11100110001", "1111101100", "11110011000", "01100", "1111",
    "11111011", "011001100", "110110001", "00110011001", "100110011",
    "100110011000", "11001100110", "11011",
    "10", "01100110011", "111100110", "001100", "111001100",
    "100110", "001100110", "11110",
    "01", "1001100110", "111011000", "10011001100", "110011001", "011000", "0110011001", "11101",
    "11110110", "1011000", "11100110", "111100", "100", "00110", "1111011000", "10110",
    "11110001", "1100110", "10110001", "110011", "111110011", "00110011000", "1111100110", "10001",
    "11111000", "0110001", "11011000", "111001", "001", "11111011000", "1110110001", "11000",
    "11110011", "01100110", "111110110", "0011001100", "10011001", "110110", "1100110011", "10011",
    "00", "1001100", "000", "01100110001", "00110011", "111000", "1111001100", "11100",
    "11111001", "0011001", "111110001", "11111001100", "11001100", "110001", "0110011000", "11001",
    "1111011", "110", "1111001", "0110", "1110110", "1001", "111110", "1011",
    "1111101", "011", "1111100", "0001", "1110001", "1100", "111011", "1101",
    "0", "101", "1110011", "1000", "1111000", "0011", "111101", "1110"]

private def label (n : ℕ) : BinaryIcosahedral := Fin.ofNat 120 n

/-- The element with doubled coordinates (phi, phi minus one, 1, 0). -/
def s : BinaryIcosahedral := label 112

/-- The element with doubled coordinates (1, 1, 1, 1). -/
def t : BinaryIcosahedral := label 8

/-- The positive imaginary unit along the j axis. -/
def jUnit : BinaryIcosahedral := label 4

/-- The central scalar minus one. -/
def minusOne : BinaryIcosahedral := label 1

private def scalarOne : BinaryIcosahedral := label 0

private def generator (b : Bool) : BinaryIcosahedral := if b then t else s

private def step (b : Bool) (g : BinaryIcosahedral) : BinaryIcosahedral :=
  label ((if b then leftT else leftS)[(show Fin 120 from g).val]!)

private def word (g : BinaryIcosahedral) : List Bool :=
  (words[(show Fin 120 from g).val]!).toList.map (· == '1')

private def follow (w : List Bool) (g : BinaryIcosahedral) : BinaryIcosahedral :=
  w.foldr step g

private def inverse (g : BinaryIcosahedral) : BinaryIcosahedral :=
  label (conjugates[(show Fin 120 from g).val]!)

private theorem edge_certificate (b : Bool) (g : BinaryIcosahedral) :
    doubled (step b g) + doubled (step b g) = doubled (generator b) * doubled g := by
  have hs : ∀ x : Fin 120,
      doubled (step false x) + doubled (step false x) = doubled s * doubled x := by
    decide +kernel
  have ht : ∀ x : Fin 120,
      doubled (step true x) + doubled (step true x) = doubled t * doubled x := by
    decide +kernel
  cases b
  · exact hs g
  · exact ht g

private theorem word_certificate (g : BinaryIcosahedral) : follow (word g) scalarOne = g := by
  have cert : ∀ g : Fin 120, follow (word g) scalarOne = (show BinaryIcosahedral from g) := by
    decide +kernel
  exact cert g

private theorem inverse_certificate (g : BinaryIcosahedral) :
    doubled (inverse g) = star (doubled g) := by
  have cert : ∀ g : Fin 120, doubled (inverse g) = star (doubled g) := by decide +kernel
  exact cert g

private theorem realPoint_one : realPoint scalarOne = 1 := by
  have htwo : goldenEmbedding (2 : GoldenInt) = 2 := map_ofNat goldenEmbedding 2
  ext <;> norm_num [realPoint, Icosian.toQuaternion, htwo,
    show doubled scalarOne = ⟨2, 0, 0, 0⟩ by decide]

private theorem realPoint_step (b : Bool) (g : BinaryIcosahedral) :
    realPoint (step b g) = realPoint (generator b) * realPoint g :=
  (real_mul_iff _ _ _).2 (edge_certificate b g)

private theorem realPoint_follow (w : List Bool) (g : BinaryIcosahedral) :
    realPoint (follow w g) = (w.map (realPoint ∘ generator)).prod * realPoint g := by
  induction w with
  | nil => simp [follow]
  | cons b w ih =>
    change realPoint (step b (follow w g)) =
      (realPoint (generator b) * (w.map (realPoint ∘ generator)).prod) * realPoint g
    rw [realPoint_step, ih, mul_assoc]

private theorem realPoint_mul (g h : BinaryIcosahedral) :
    realPoint (follow (word g) h) = realPoint g * realPoint h := by
  have hg := realPoint_follow (word g) scalarOne
  rw [word_certificate, realPoint_one, mul_one] at hg
  rw [realPoint_follow, ← hg]

private theorem realPoint_inverse (g : BinaryIcosahedral) :
    realPoint (inverse g) = star (realPoint g) := by
  simp only [realPoint, inverse_certificate, real_star]

private def product (g h : BinaryIcosahedral) : BinaryIcosahedral :=
  follow (word g) h

private theorem product_assoc (a b c : BinaryIcosahedral) :
    product (product a b) c = product a (product b c) :=
  realPoint_injective (by simp only [product, realPoint_mul, mul_assoc])

private theorem product_one_left (a : BinaryIcosahedral) : product scalarOne a = a :=
  realPoint_injective (by simp only [product, realPoint_mul, realPoint_one, one_mul])

private theorem product_one_right (a : BinaryIcosahedral) : product a scalarOne = a :=
  realPoint_injective (by simp only [product, realPoint_mul, realPoint_one, mul_one])

private theorem product_inverse_left (a : BinaryIcosahedral) :
    product (inverse a) a = scalarOne :=
  realPoint_injective (by
    simp only [product, realPoint_mul, realPoint_inverse, Quaternion.star_mul_self, realPoint_norm,
      realPoint_one, Quaternion.coe_one])

instance : Group BinaryIcosahedral where
  one := scalarOne
  mul := product
  inv := inverse
  mul_assoc := product_assoc
  one_mul := product_one_left
  mul_one := product_one_right
  inv_mul_cancel := product_inverse_left

/-- The multiplicative realization of the half-icosians as real quaternions. -/
noncomputable def toQuaternion : BinaryIcosahedral →* Quaternion ℝ where
  toFun := realPoint
  map_one' := realPoint_one
  map_mul' := realPoint_mul

/-- The norm-one subgroup of the invertible real quaternions. -/
noncomputable def unitQuaternions : Subgroup (Quaternion ℝ)ˣ :=
  (Quaternion.normSq.toMonoidHom.comp (Units.coeHom (Quaternion ℝ))).ker

/-- The real realization with its unit-quaternion codomain. -/
noncomputable def toUnitQuaternion : BinaryIcosahedral →* unitQuaternions :=
  toQuaternion.toHomUnits.codRestrict unitQuaternions (fun g => by
    change Quaternion.normSq (toQuaternion g) = 1
    exact realPoint_norm g)

/-- The embedding is faithful and preserves the exact norm, doubled product, and inverse. -/
theorem golden_quaternion_embedding :
    Function.Injective toQuaternion ∧
      ∀ g : BinaryIcosahedral, Quaternion.normSq (doubled g) = 4 ∧
        Quaternion.normSq (toQuaternion g) = 1 ∧ doubled g⁻¹ = star (doubled g) ∧
        ∀ h : BinaryIcosahedral, doubled (g * h) + doubled (g * h) = doubled g * doubled h := by
  refine ⟨realPoint_injective, fun g => ⟨doubled_norm g, realPoint_norm g,
    inverse_certificate g, fun h => ?_⟩⟩
  exact (real_mul_iff _ _ _).1 (map_mul toQuaternion g h)

private theorem generator_product (g : BinaryIcosahedral) :
    (word g |>.map generator).prod = g := by
  have helper (w : List Bool) : follow w scalarOne = (w.map generator).prod := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      change step b (follow w scalarOne) = generator b * (w.map generator).prod
      rw [← ih]
      apply realPoint_injective
      exact (realPoint_step b _).trans (map_mul toQuaternion _ _).symm
  exact (helper _).symm.trans (word_certificate g)

private def hurwitzLabel (k : Fin 24) : BinaryIcosahedral := ⟨k.val, by omega⟩

private def hurwitzList : List BinaryIcosahedral := (List.finRange 24).map hurwitzLabel

/-- The 24 Hurwitz units, represented as the first two coordinate families. -/
def hurwitz : Finset BinaryIcosahedral := hurwitzList.toFinset

private theorem mem_hurwitz (g : BinaryIcosahedral) :
    g ∈ hurwitz ↔ (show Fin 120 from g).val < 24 := by
  simp only [hurwitz, hurwitzList, List.mem_toFinset, List.mem_map,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    exact k.isLt
  · intro hg
    exact ⟨⟨(show Fin 120 from g).val, hg⟩, rfl⟩

/-- The Hurwitz units form the binary tetrahedral subgroup of the half-icosians. -/
def hurwitzSubgroup : Subgroup BinaryIcosahedral where
  carrier := hurwitz
  one_mem' := (mem_hurwitz 1).2 (by decide)
  mul_mem' := by
    intro a b ha hb
    have cert : ∀ x y : Fin 24,
        (show Fin 120 from (hurwitzLabel x * hurwitzLabel y : BinaryIcosahedral)).val < 24 := by
      decide +kernel
    exact (mem_hurwitz (a * b)).2
      (cert ⟨(show Fin 120 from a).val, (mem_hurwitz a).1 ha⟩
        ⟨(show Fin 120 from b).val, (mem_hurwitz b).1 hb⟩)
  inv_mem' := by
    intro a ha
    have cert : ∀ x : Fin 24,
        (show Fin 120 from ((hurwitzLabel x)⁻¹ : BinaryIcosahedral)).val < 24 := by decide +kernel
    exact (mem_hurwitz a⁻¹).2
      (cert ⟨(show Fin 120 from a).val, (mem_hurwitz a).1 ha⟩)

/-- Apply quaternion conjugation by a group element to a finite configuration. -/
def conjugateSet (g : BinaryIcosahedral) (X : Finset BinaryIcosahedral) :
    Finset BinaryIcosahedral :=
  X.map (MulAut.conj g).toEquiv.toEmbedding

private theorem conjugateSet_mul (g h : BinaryIcosahedral) (X : Finset BinaryIcosahedral) :
    conjugateSet (g * h) X = conjugateSet g (conjugateSet h X) := by
  unfold conjugateSet
  rw [map_mul, Finset.map_map]
  rfl

private theorem conjugateSet_one (X : Finset BinaryIcosahedral) : conjugateSet 1 X = X := by
  unfold conjugateSet
  rw [map_one]
  exact Finset.map_refl

/-- The five conjugate Hurwitz configurations, ordered by powers of s. -/
def hurwitzConjugate (k : Fin 5) : Finset BinaryIcosahedral :=
  conjugateSet (s ^ k.val) hurwitz

private def sPerm : Equiv.Perm (Fin 5) where
  toFun := ![1, 2, 3, 4, 0]
  invFun := ![4, 0, 1, 2, 3]
  left_inv := by decide
  right_inv := by decide

private def tPerm : Equiv.Perm (Fin 5) where
  toFun := ![0, 4, 1, 3, 2]
  invFun := ![0, 2, 4, 3, 1]
  left_inv := by decide
  right_inv := by decide

private def generatorPerm (b : Bool) : Equiv.Perm (Fin 5) := if b then tPerm else sPerm

private def conjugateList (g : BinaryIcosahedral) (xs : List BinaryIcosahedral) :
    List BinaryIcosahedral := xs.map (MulAut.conj g)

private theorem conjugateList_toFinset (g : BinaryIcosahedral) (xs : List BinaryIcosahedral) :
    (conjugateList g xs).toFinset = conjugateSet g xs.toFinset := by
  ext x
  simp only [conjugateList, conjugateSet, List.mem_toFinset, List.mem_map, Finset.mem_map]
  rfl

private def frameList (k : Fin 5) : List BinaryIcosahedral :=
  conjugateList (s ^ k.val) hurwitzList

private theorem frameList_toFinset (k : Fin 5) :
    (frameList k).toFinset = hurwitzConjugate k :=
  conjugateList_toFinset _ _

private def frameTag (k : Fin 5) : BinaryIcosahedral :=
  label (![2, 25, 27, 26, 24] k)

private theorem hurwitzConjugate_inj : Function.Injective hurwitzConjugate := by
  have tag : ∀ i j : Fin 5, frameTag i ∈ frameList j ↔ i = j := by decide +kernel
  intro i j h
  have hi : frameTag i ∈ hurwitzConjugate i :=
    frameList_toFinset i ▸ List.mem_toFinset.2 ((tag i i).2 rfl)
  exact (tag i j).1 (List.mem_toFinset.1 (frameList_toFinset j ▸ (h ▸ hi)))

private def sameMembers (xs ys : List BinaryIcosahedral) : Bool :=
  (xs.all fun x => ys.contains x) && (ys.all fun y => xs.contains y)

private theorem toFinset_eq_of_sameMembers {xs ys : List BinaryIcosahedral}
    (h : sameMembers xs ys = true) : xs.toFinset = ys.toFinset := by
  have hboth := Bool.and_eq_true_iff.1 h
  ext x
  simp only [List.mem_toFinset]
  exact ⟨fun hx => List.contains_iff_mem.1 (List.all_eq_true.1 hboth.1 x hx),
    fun hx => List.contains_iff_mem.1 (List.all_eq_true.1 hboth.2 x hx)⟩

set_option maxHeartbeats 1500000 in
-- The generator action on five sets is checked by finite lists of exact products.
private theorem conjugateSet_generator (b : Bool) (k : Fin 5) :
    conjugateSet (generator b) (hurwitzConjugate k) = hurwitzConjugate (generatorPerm b k) := by
  have hs : ∀ k : Fin 5, sameMembers (conjugateList s (frameList k))
      (frameList (sPerm k)) = true := by decide +kernel
  have ht : ∀ k : Fin 5, sameMembers (conjugateList t (frameList k))
      (frameList (tPerm k)) = true := by decide +kernel
  have h : sameMembers (conjugateList (generator b) (frameList k))
      (frameList (generatorPerm b k)) = true := by
    cases b
    · exact hs k
    · exact ht k
  have hh := toFinset_eq_of_sameMembers
    (xs := conjugateList (generator b) (frameList k))
    (ys := frameList (generatorPerm b k)) h
  rw [conjugateList_toFinset (generator b) (frameList k), frameList_toFinset k,
    frameList_toFinset (generatorPerm b k)] at hh
  exact hh

private def permutation (g : BinaryIcosahedral) : Equiv.Perm (Fin 5) :=
  ((word g).map generatorPerm).prod

set_option maxHeartbeats 500000 in
-- The generator words transport the conjugation identity through the concrete group.
private theorem conjugateSet_permutation (g : BinaryIcosahedral) (k : Fin 5) :
    conjugateSet g (hurwitzConjugate k) = hurwitzConjugate (permutation g k) := by
  have onWords (w : List Bool) (k : Fin 5) :
      conjugateSet (w.map generator).prod (hurwitzConjugate k) =
        hurwitzConjugate ((w.map generatorPerm).prod k) := by
    induction w generalizing k with
    | nil => simp [conjugateSet_one]
    | cons b w ih =>
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, conjugateSet_mul, ih,
        conjugateSet_generator]
  calc
    conjugateSet g (hurwitzConjugate k) =
        conjugateSet ((word g).map generator).prod (hurwitzConjugate k) :=
      congrArg (fun h => conjugateSet h (hurwitzConjugate k)) (generator_product g).symm
    _ = hurwitzConjugate (permutation g k) := onWords (word g) k

private theorem permutation_mem (g : BinaryIcosahedral) :
    permutation g ∈ alternatingGroup (Fin 5) := by
  have generator_mem (b : Bool) : generatorPerm b ∈ alternatingGroup (Fin 5) := by
    cases b
    · change Equiv.Perm.sign sPerm = 1
      have hs : sPerm =
          Equiv.swap (0 : Fin 5) 4 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1 :=
        Equiv.ext (by decide)
      rw [hs]
      simp only [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 4),
        Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 3),
        Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1)]
      decide
    · change Equiv.Perm.sign tPerm = 1
      have ht : tPerm = Equiv.swap (1 : Fin 5) 2 * Equiv.swap 1 4 :=
        Equiv.ext (by decide)
      rw [ht]
      simp only [map_mul, Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 4)]
      decide
  unfold permutation
  apply Subgroup.list_prod_mem
  intro p hp
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 hp
  exact generator_mem b

set_option maxHeartbeats 500000 in
-- The explicit permutation and the action have distinct multiplication representations.
/-- Conjugation on the five conjugates of the Hurwitz configuration. -/
def π : BinaryIcosahedral →* alternatingGroup (Fin 5) where
  toFun g := ⟨permutation g, permutation_mem g⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro k
    apply hurwitzConjugate_inj
    exact (conjugateSet_permutation 1 k).symm.trans (conjugateSet_one _)
  map_mul' g h := by
    apply Subtype.ext
    apply Equiv.ext
    intro k
    apply hurwitzConjugate_inj
    change hurwitzConjugate (permutation (g * h) k) =
      hurwitzConjugate (permutation g (permutation h k))
    calc
      _ = conjugateSet (g * h) (hurwitzConjugate k) := (conjugateSet_permutation _ _).symm
      _ = conjugateSet g (conjugateSet h (hurwitzConjugate k)) := conjugateSet_mul _ _ _
      _ = conjugateSet g (hurwitzConjugate (permutation h k)) :=
        congrArg (conjugateSet g) (conjugateSet_permutation h k)
      _ = _ := conjugateSet_permutation g (permutation h k)

private theorem kernel_iff (g : BinaryIcosahedral) : g ∈ π.ker ↔ g = 1 ∨ g = minusOne := by
  have cert : ∀ g : Fin 120, (∀ k : Fin 5, permutation g k = k) ↔
      (show BinaryIcosahedral from g) = scalarOne ∨
      (show BinaryIcosahedral from g) = minusOne := by decide +kernel
  rw [MonoidHom.mem_ker]
  exact (show π g = 1 ↔ ∀ k : Fin 5, permutation g k = k from
    ⟨fun h k => congrArg (fun p : alternatingGroup (Fin 5) => p.val k) h,
      fun h => Subtype.ext (Equiv.ext h)⟩).trans (cert g)

private theorem ker_card : Nat.card π.ker = 2 := by
  let f (k : Fin 2) : π.ker :=
    if k = 0 then ⟨1, (kernel_iff _).2 (.inl rfl)⟩
    else ⟨minusOne, (kernel_iff _).2 (.inr rfl)⟩
  have hne : (1 : BinaryIcosahedral) ≠ minusOne := by decide
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hne (congrArg Subtype.val hab)).elim
    · exact (hne (congrArg Subtype.val hab).symm).elim
    · rfl
  have hsurj : Function.Surjective f := by
    intro g
    rcases (kernel_iff g.val).1 g.property with h | h
    · exact ⟨0, Subtype.ext h.symm⟩
    · exact ⟨1, Subtype.ext h.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)]
  simp

private theorem pi_surjective : Function.Surjective π := by
  have hc := Subgroup.card_ker_mul_card_range π
  rw [ker_card] at hc
  have hbinary : Nat.card BinaryIcosahedral = 120 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  have halt : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    calc
      _ = (Nat.card (Fin 5)).factorial / 2 := nat_card_alternatingGroup
      _ = (5 : ℕ).factorial / 2 := congrArg (fun n => n.factorial / 2) (Nat.card_fin 5)
      _ = 60 := by decide
  rw [hbinary] at hc
  exact MonoidHom.range_eq_top.mp (π.range.eq_top_of_card_eq (by omega))

set_option maxHeartbeats 500000 in
-- The statement uses both the finite index type and the induced group operations.
/-- The five conjugates give a surjection of order 120 with the scalar kernel of order two. -/
theorem icosahedral_double_cover :
    Fintype.card BinaryIcosahedral = 120 ∧ Function.Injective hurwitzConjugate ∧
      (∀ (g : BinaryIcosahedral) (k : Fin 5),
        conjugateSet g (hurwitzConjugate k) = hurwitzConjugate ((π g).val k)) ∧
      Function.Surjective π ∧ (π.ker : Set BinaryIcosahedral) = {1, minusOne} ∧
      Nat.card π.ker = 2 := by
  refine ⟨rfl, hurwitzConjugate_inj, conjugateSet_permutation, pi_surjective, ?_, ker_card⟩
  ext g
  exact kernel_iff g

private theorem generated_by_pair (H : Subgroup BinaryIcosahedral) (hs : s ∈ H) (ht : t ∈ H) :
    H = ⊤ := by
  apply top_unique
  intro g _
  rw [← generator_product g]
  apply H.list_prod_mem
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
  cases b
  · exact hs
  · exact ht

/-- The commutator of the two designated generators. -/
def c : BinaryIcosahedral := ⁅s, t⁆

/-- Conjugation of the commutator by the positive j unit. -/
def d : BinaryIcosahedral := jUnit * c * jUnit⁻¹

private theorem commutator_words : s = c * d ∧ t = c * d * d := by decide +kernel

private theorem pair_top :
    Subgroup.closure ({c, d} : Set BinaryIcosahedral) = ⊤ := by
  let H := Subgroup.closure ({c, d} : Set BinaryIcosahedral)
  have hc : c ∈ H := Subgroup.subset_closure (by simp)
  have hd : d ∈ H := Subgroup.subset_closure (by simp)
  apply generated_by_pair
  · exact commutator_words.1 ▸ H.mul_mem hc hd
  · exact commutator_words.2 ▸ H.mul_mem (H.mul_mem hc hd) hd

private theorem pair_top_A5 :
    Subgroup.closure ({π c, π d} : Set (alternatingGroup (Fin 5))) = ⊤ := by
  have h := congrArg (Subgroup.map π) pair_top
  rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
    Subgroup.map_top_of_surjective π pi_surjective] at h
  exact h

private theorem perfect_binary : commutator BinaryIcosahedral = ⊤ := by
  apply top_unique
  rw [← pair_top, Subgroup.closure_le]
  have hc : c ∈ commutator BinaryIcosahedral := by
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top s) (Subgroup.mem_top t)
  intro g hg
  change g = c ∨ g = d at hg
  rcases hg with rfl | rfl
  · exact hc
  · exact (inferInstance : (commutator BinaryIcosahedral).Normal).conj_mem _ hc jUnit

private theorem quaternion_neg_one : toQuaternion minusOne = -1 := by
  have htwo : goldenEmbedding (2 : GoldenInt) = 2 := map_ofNat goldenEmbedding 2
  change realPoint minusOne = (-1 : Quaternion ℝ)
  ext <;> norm_num [realPoint, Icosian.toQuaternion, htwo,
    show doubled minusOne = ⟨-2, 0, 0, 0⟩ by decide]

/-- A commutator and one conjugate generate both groups. Both derived series stay nontrivial. -/
theorem commutator_generation_and_perfection :
    s = c * d ∧ t = c * d * d ∧
    Subgroup.closure ({c, d} : Set BinaryIcosahedral) = ⊤ ∧
    Subgroup.closure ({π c, π d} : Set (alternatingGroup (Fin 5))) = ⊤ ∧
    commutator BinaryIcosahedral = ⊤ ∧ commutator (alternatingGroup (Fin 5)) = ⊤ ∧
    ¬ Group.IsSolvable BinaryIcosahedral ∧ ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  letI : Nontrivial BinaryIcosahedral := ⟨⟨1, minusOne, by decide⟩⟩
  letI : Nontrivial (alternatingGroup (Fin 5)) := by
    classical
    apply Fintype.one_lt_card_iff_nontrivial.1
    rw [card_alternatingGroup]
    decide
  have hA5 : commutator (alternatingGroup (Fin 5)) = ⊤ := by
    apply top_unique
    rw [← pair_top_A5, Subgroup.closure_le]
    have hc : π c ∈ commutator (alternatingGroup (Fin 5)) := by
      rw [c, map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (π s)) (Subgroup.mem_top (π t))
    intro g hg
    change g = π c ∨ g = π d at hg
    rcases hg with rfl | rfl
    · exact hc
    · simpa [d, map_mul, map_inv] using
        (inferInstance : (commutator (alternatingGroup (Fin 5))).Normal).conj_mem _ hc (π jUnit)
  letI : Group.IsPerfect BinaryIcosahedral := ⟨perfect_binary⟩
  letI : Group.IsPerfect (alternatingGroup (Fin 5)) := ⟨hA5⟩
  exact ⟨commutator_words.1, commutator_words.2, pair_top, pair_top_A5,
    perfect_binary, hA5, Group.IsPerfect.not_isSolvable BinaryIcosahedral,
    Group.IsPerfect.not_isSolvable (alternatingGroup (Fin 5))⟩

/-- Every homomorphism to an abelian group sends all half-icosians to the identity. -/
theorem abelian_hom_trivial {A : Type*} [CommGroup A] (f : BinaryIcosahedral →* A)
    (g : BinaryIcosahedral) : f g = 1 := by
  have hc : f c = 1 := by
    rw [c, map_commutatorElement]
    exact (Commute.all (f s) (f t)).commutator_eq
  have hd : f d = 1 := by simp [d, hc]
  have hle : Subgroup.closure ({c, d} : Set BinaryIcosahedral) ≤ f.ker := by
    apply (Subgroup.closure_le f.ker).mpr
    intro x hx
    change x = c ∨ x = d at hx
    rcases hx with rfl | rfl
    · exact hc
    · exact hd
  rw [pair_top] at hle
  exact hle (Subgroup.mem_top g)

/-- Homomorphisms from either group to a solvable group have nontrivial kernel. -/
theorem binary_icosahedral_hom_to_solvable :
    (∀ (S : Type*) [Group S] [Group.IsSolvable S] (f : BinaryIcosahedral →* S),
      ¬ Function.Injective f ∧ f.ker ≠ ⊥) ∧
    (∀ (S : Type*) [Group S] [Group.IsSolvable S] (g : alternatingGroup (Fin 5) →* S),
      ¬ Function.Injective g ∧ g.ker ≠ ⊥) := by
  obtain ⟨_, _, _, _, _, _, binaryNotSolvable, alternatingNotSolvable⟩ :=
    commutator_generation_and_perfection
  constructor
  · intro S _ _ f
    have h : ¬ Function.Injective f := fun hf =>
      binaryNotSolvable (Group.isSolvable_of_isSolvable_injective (f := f) hf)
    exact ⟨h, fun hk => h ((MonoidHom.ker_eq_bot_iff f).1 hk)⟩
  · intro S _ _ g
    have h : ¬ Function.Injective g := fun hg =>
      alternatingNotSolvable (Group.isSolvable_of_isSolvable_injective (f := g) hg)
    exact ⟨h, fun hk => h ((MonoidHom.ker_eq_bot_iff g).1 hk)⟩

example : doubled s = ⟨⟨0, 1⟩, ⟨-1, 1⟩, 1, 0⟩ := by decide
example : (1 : BinaryIcosahedral) ≠ minusOne := by decide
example : toQuaternion minusOne = -1 := quaternion_neg_one
example : π s ≠ 1 := by decide
example : (1 : BinaryIcosahedral →* Multiplicative ℤ) s = 1 := abelian_hom_trivial 1 s
example :
    (¬ Function.Injective (1 : BinaryIcosahedral →* Multiplicative ℤ)) ∧
    (¬ Function.Injective (1 : alternatingGroup (Fin 5) →* Multiplicative ℤ)) := by
  obtain ⟨binaryCase, alternatingCase⟩ := binary_icosahedral_hom_to_solvable.{0, 0}
  exact ⟨(binaryCase (Multiplicative ℤ) 1).1, (alternatingCase (Multiplicative ℤ) 1).1⟩

end D5.S3.Quantum.Algebra.IcosahedralRotors.BinaryIcosahedralD5
