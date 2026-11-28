import OmegaMath.Combinatorics.Graph.PinnedSimplexTrees
import OmegaMath.Combinatorics.Graph.PinnedDualFlow
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! Omega original.

# Certificates with a symmetric final simplex block

The early coordinates index arbitrary label-dependent axial data. The last
coordinate is a centered regular simplex of dimension `q`, with `q + 1`
labels. All checks are rational, including the squared upper bounds for mass.
The five partitions of three labels suffice for the old-clique triangle check.
-/

open scoped BigOperators
namespace SimpleGraph.PinnedSimplex.LastBlock

abbrev Axis (n : ℕ) := Fin n → ℚ
abbrev Row (n : ℕ) := Axis n × ℚ
abbrev Formal (n : ℕ) := Axis n × (Fin 3 → ℚ)
variable {h n q : ℕ}

def sizes (m : Fin h → ℕ) (q : ℕ) (r : Fin (h + 1)) : ℕ :=
  if hr : r.val < h then m ⟨r.val, hr⟩ else q + 1

def fullLabel (m : Fin h → ℕ) (q : ℕ) (x : Label m)
    (j : Fin (q + 1)) : Label (sizes m q) := fun r =>
  if hr : r.val < h then
    ⟨(x ⟨r.val, hr⟩).val, by simpa [sizes, hr] using (x ⟨r.val, hr⟩).isLt⟩
  else ⟨j.val, by simpa [sizes, hr] using j.isLt⟩

def earlyLabel (m : Fin h → ℕ) (q : ℕ) (x : Label (sizes m q)) : Label m := fun r =>
  ⟨(x r.castSucc).val, by simpa [sizes] using (x r.castSucc).isLt⟩

def lastLabel (m : Fin h → ℕ) (q : ℕ) (x : Label (sizes m q)) : Fin (q + 1) :=
  ⟨(x (Fin.last h)).val, by simpa [sizes] using (x (Fin.last h)).isLt⟩

def branch (m : Fin h → ℕ) (q : ℕ) (s : Fin (h + 1)) (x : Label m) :
    Fresh (sizes m q) :=
  ⟨s, fun r =>
    let hr : r.val.val < h := lt_of_lt_of_le r.property (Nat.le_of_lt_succ s.isLt)
    ⟨(x ⟨r.val.val, hr⟩).val,
      by simpa [sizes, hr] using (x ⟨r.val.val, hr⟩).isLt⟩⟩

/-- A finite test for two prefixes belonging to one ordered branch. -/
def ancestor (m : Fin h → ℕ) (q : ℕ) (p r : Fresh (sizes m q)) : Prop :=
  p.1 < r.1 ∧ ∃ x : Label m, branch m q p.1 x = p ∧ branch m q r.1 x = r

/-- Mixed-radix ordinal of an early label. -/
def labelCode (m : Fin h → ℕ) (x : Label m) : ℕ :=
  ∑ r, (x r).val * ∏ t, if r < t then m t else 1

/-- The ordinal of the early label obtained by filling a prefix with zeros. -/
def prefixCode (m : Fin h → ℕ) (q : ℕ) (p : Fresh (sizes m q)) : ℕ :=
  ∑ r : Fin h,
    (if hr : r.val < p.1.val then (p.2 ⟨r.castSucc, hr⟩).val else 0) *
      ∏ t, if r < t then m t else 1

def lookup (rows : List (List ℤ)) (i j : ℕ) : ℚ :=
  (((rows[i]?.getD [])[j]?.getD 0 : ℤ) : ℚ)

def lookupRow (n : ℕ) (rows : List (List ℤ)) (i : ℕ) : Row n :=
  (fun r => lookup rows i r.val, lookup rows i n)

def nodeCode (m : Fin h → ℕ) (q : ℕ) (branches : List (List ℕ))
    (p : Fresh (sizes m q)) : ℕ :=
  ((branches[p.1.val]?.getD [])[prefixCode m q p]?.getD 0)

/-- The first differing early coordinate, or the final coordinate when equal. -/
def splitLevel (m : Fin h → ℕ) (x y : Label m) : Fin (h + 1) :=
  ⟨min (((List.finRange h).takeWhile (fun r => decide (x r = y r))).length) h,
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem splitLevel_symm (m : Fin h → ℕ) (x y : Label m) :
    splitLevel m x y = splitLevel m y x := by
  simp only [splitLevel, eq_comm]

def oldCard (m : Fin h → ℕ) (q : ℕ) : ℕ := Fintype.card (Label m) * (q + 1)

def axisSq (v : Axis n) : ℚ := ∑ r, v r ^ 2

def axisPair (v w : Axis n) : ℚ := ∑ r, v r * w r

def ell (q : ℕ) : ℚ := (q : ℚ) / (q + 1)

def rowSq (q : ℕ) (v : Row n) : ℚ := axisSq v.1 + ell q * v.2 ^ 2

def rowPair (q : ℕ) (v w : Row n) : ℚ := axisPair v.1 w.1 + ell q * v.2 * w.2

def axial (v : Axis n) : Row n := (v, 0)

/-- Squared distance with either equal or distinct final simplex labels. -/
def crossSq (q : ℕ) (v w : Row n) (same : Bool) : ℚ :=
  axisSq (v.1 - w.1) + ell q * (v.2 ^ 2 + w.2 ^ 2) -
    2 * v.2 * w.2 * (if same then ell q else -1 / (q + 1 : ℚ))

def formalSite (v : Row n) (i : Fin 3) : Formal n :=
  (v.1, fun j => if j = i then v.2 else 0)

/-- The Gram form of three distinct centered coordinate vectors. -/
def formalSq (q : ℕ) (v : Formal n) : ℚ :=
  axisSq v.1 + (∑ i, v.2 i ^ 2) - (∑ i, v.2 i) ^ 2 / (q + 1 : ℚ)

/-- Canonical representatives of all equality partitions of three labels. -/
def pattern : Fin 5 → Fin 3 → Fin 3 :=
  ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![0, 1, 2]]

structure Data (m : Fin h → ℕ) (n q : ℕ) where
  site : Fin (h + 1) → Label m → Row n
  gain : Fresh (sizes m q) → Fresh (sizes m q) → Axis n
  spoke : Fin (h + 1) → Label m → Row n
  flow : Fresh (sizes m q) → Fresh (sizes m q) → Axis n
  spokeCap : Fin (h + 1) → Label m → ℚ
  freshCap : Fresh (sizes m q) → Fresh (sizes m q) → ℚ
  length : ℕ
  correction : ℚ
  threshold : ℚ

namespace Data
variable {m : Fin h → ℕ} (C : Data m n q)

def formalOldGain (x y : Label m) (i j : Fin 3) : Formal n :=
  if x = y ∧ i = j then 0 else
    (1 / 2 : ℚ) • (formalSite (C.site (splitLevel m x y) x) i -
      formalSite (C.site (splitLevel m x y) y) j)

def formalOldCurl (x y z : Label m) (p : Fin 5) : Formal n :=
  C.formalOldGain x y (pattern p 0) (pattern p 1) +
    C.formalOldGain y z (pattern p 1) (pattern p 2) -
    C.formalOldGain x z (pattern p 0) (pattern p 2)

def numerator : ℚ :=
  (∑ s, ∑ x, rowPair q (C.site s x) (C.spoke s x)) +
    ∑ p, ∑ r, axisPair (C.gain p r) (C.flow p r)

def massCap : ℚ :=
  (∑ s, ∑ x, C.spokeCap s x) + ∑ p, ∑ r, C.freshCap p r

def energy : ℚ :=
  Fintype.card (Label m) * ∑ x : Label m, rowSq q (∑ s, C.spoke s x)

/-- Axial balance at every actual prefix vertex. -/
def freshDivergence (p : Fresh (sizes m q)) : Axis n :=
  (∑ r, C.flow p r) - (∑ r, C.flow r p) -
    ∑ s, ∑ x : Label m, if branch m q s x = p then (C.spoke s x).1 else 0

/-- Finite rational checks on the prefix graph and its triangle classes. -/
structure Certificate : Prop where
  early_sizes : ∀ r, 2 ≤ m r
  final_dimension : 1 ≤ q
  support : ∀ p r, ¬ancestor m q p r →
    C.gain p r = 0 ∧ C.flow p r = 0 ∧ C.freshCap p r = 0
  old : ∀ x y (same : Bool), (x = y → same = false) →
    formalSq q (C.formalOldGain x y 0 (if same then 0 else 1)) ≤ 1
  oldTriangle : ∀ x y z (p : Fin 5), (p = 4 → 2 ≤ q) →
    formalSq q (C.formalOldCurl x y z p) ≤ 1
  twoOld : ∀ x y (s : Fin (h + 1)) (same : Bool),
    (x = y → same = false) → s ≤ splitLevel m x y →
    crossSq q (C.site s x - (1 / 2 : ℚ) • C.site (splitLevel m x y) x)
      (C.site s y - (1 / 2 : ℚ) • C.site (splitLevel m x y) y) same ≤ 1
  oneOld : ∀ x s t, s < t →
    rowSq q (C.site s x - C.site t x +
      axial (C.gain (branch m q s x) (branch m q t x))) ≤ 1
  fresh : ∀ x s t u, s < t → t < u →
    axisSq (C.gain (branch m q s x) (branch m q t x) +
      C.gain (branch m q t x) (branch m q u x) -
      C.gain (branch m q s x) (branch m q u x)) ≤ 1
  balance : ∀ p, C.freshDivergence p = 0
  spokeMass : ∀ s x, 0 ≤ C.spokeCap s x ∧ rowSq q (C.spoke s x) ≤ C.spokeCap s x ^ 2
  freshMass : ∀ p r, 0 ≤ C.freshCap p r ∧ axisSq (C.flow p r) ≤ C.freshCap p r ^ 2
  old_card_pos : 1 ≤ oldCard m q
  length_pos : 1 ≤ C.length
  correction_pos : 0 < C.correction
  mass_pos : 0 < C.massCap
  threshold_nonneg : 0 ≤ C.threshold
  word_error_bound : C.massCap ^ 2 * ((oldCard m q : ℚ) - 1) ≤
    C.length * C.correction ^ 2
  energy_bound : C.energy ≤ C.length * C.correction ^ 2
  strict_gap : C.threshold * (C.massCap + C.correction) < C.numerator - C.correction

/-- The standard copying error is bounded by the rational correction. -/
theorem Certificate.word_error_le (H : C.Certificate) :
    (C.massCap : ℝ) * Real.sqrt (((oldCard m q : ℝ) - 1) / C.length) ≤
      (C.correction : ℝ) := by
  have hs : (1 : ℝ) ≤ oldCard m q := by exact_mod_cast H.old_card_pos
  have hL : (0 : ℝ) < C.length := by
    exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 1) H.length_pos)
  have hM : (0 : ℝ) < C.massCap := by exact_mod_cast H.mass_pos
  have hb : (0 : ℝ) < C.correction := by exact_mod_cast H.correction_pos
  have hw : (C.massCap : ℝ) ^ 2 * ((oldCard m q : ℝ) - 1) ≤
      (C.length : ℝ) * (C.correction : ℝ) ^ 2 := by
    exact_mod_cast H.word_error_bound
  have hsq : (Real.sqrt (((oldCard m q : ℝ) - 1) / C.length)) ^ 2 =
      ((oldCard m q : ℝ) - 1) / C.length :=
    Real.sq_sqrt (div_nonneg (by linarith) hL.le)
  have he : ((C.massCap : ℝ) *
      Real.sqrt (((oldCard m q : ℝ) - 1) / C.length)) ^ 2 ≤
      (C.correction : ℝ) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hL).mp
    calc
      _ = (C.massCap : ℝ) ^ 2 * ((oldCard m q : ℝ) - 1) := by
        rw [mul_pow, hsq]
        field_simp
        <;> ring
      _ ≤ (C.length : ℝ) * (C.correction : ℝ) ^ 2 := hw
      _ = _ := by ring
  nlinarith [mul_nonneg hM.le (Real.sqrt_nonneg
    (((oldCard m q : ℝ) - 1) / C.length))]

/-- Passage to reals preserves the exact corrected ratio inequality. -/
theorem Certificate.corrected_ratio (H : C.Certificate) :
    (C.threshold : ℝ) < ((C.numerator : ℝ) - C.correction) /
      ((C.massCap : ℝ) + C.correction) := by
  have hm : (0 : ℝ) < C.massCap := by exact_mod_cast H.mass_pos
  have hb : (0 : ℝ) < C.correction := by exact_mod_cast H.correction_pos
  apply (lt_div_iff₀ (add_pos hm hb)).mpr
  exact_mod_cast H.strict_gap

end Data
end SimpleGraph.PinnedSimplex.LastBlock
