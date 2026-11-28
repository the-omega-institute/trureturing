/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedCertificates/LastBlock
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Last-block chordal witness certificate. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedSimplexTrees
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedDualFlow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.TakeWhile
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

/-- Directed fresh edges go from a proper prefix towards an extension. -/
abbrev ancestor (m : Fin h → ℕ) (q : ℕ) (p r : Fresh (sizes m q)) : Prop :=
  Precedes (sizes m q) p r

instance (m : Fin h → ℕ) (q : ℕ) (p r : Fresh (sizes m q)) :
    Decidable (ancestor m q p r) := by
  unfold ancestor Precedes Agree
  infer_instance

@[simp] theorem earlyLabel_full (m : Fin h → ℕ) (q : ℕ) (x : Label m)
    (i : Fin (q + 1)) : earlyLabel m q (fullLabel m q x i) = x := by
  funext r
  apply Fin.ext
  simp [earlyLabel, fullLabel, r.isLt]

@[simp] theorem lastLabel_full (m : Fin h → ℕ) (q : ℕ) (x : Label m)
    (i : Fin (q + 1)) : lastLabel m q (fullLabel m q x i) = i := by
  apply Fin.ext
  simp [lastLabel, fullLabel]

theorem branch_freshAt (m : Fin h → ℕ) (q : ℕ)
    (s : Fin (h + 1)) (x : Label (sizes m q)) :
    branch m q s (earlyLabel m q x) = freshAt (sizes m q) s x := by
  rfl

theorem branch_extends (m : Fin h → ℕ) (q : ℕ)
    (s : Fin (h + 1)) (x : Label m) (i : Fin (q + 1)) :
    Extends (sizes m q) (branch m q s x) (fullLabel m q x i) := by
  have he := branch_freshAt m q s (fullLabel m q x i)
  rw [earlyLabel_full] at he
  rw [he]
  exact extends_freshAt _ _ _

theorem branch_eq_of_extends (m : Fin h → ℕ) (q : ℕ)
    (p : Fresh (sizes m q)) {x : Label (sizes m q)} (hx : Extends (sizes m q) p x) :
    branch m q p.1 (earlyLabel m q x) = p := by
  rw [branch_freshAt]
  rcases p with ⟨s, p⟩
  unfold freshAt
  congr 1
  funext r
  exact (hx r.val r.property).symm

theorem earlier_extends (m : Fin h → ℕ) (q : ℕ)
    {p r : Fresh (sizes m q)} (hp : ancestor m q p r)
    {x : Label (sizes m q)} (hx : Extends (sizes m q) r x) :
    Extends (sizes m q) p x := by
  intro i hi
  exact (hp.2 i hi (hi.trans hp.1)).trans (hx i (hi.trans hp.1))

theorem label_ext (m : Fin h → ℕ) (q : ℕ) {x y : Label (sizes m q)}
    (he : earlyLabel m q x = earlyLabel m q y)
    (hl : lastLabel m q x = lastLabel m q y) : x = y := by
  funext r
  apply Fin.ext
  by_cases hr : r.val < h
  · have he' := congrArg (fun x : Label m => (x ⟨r.val, hr⟩).val) he
    have hcast : (⟨r.val, hr⟩ : Fin h).castSucc = r := Fin.ext rfl
    rw [← hcast]
    exact he'
  · have hr' : r = Fin.last h := by
      apply Fin.ext
      rw [Fin.val_last]
      exact (Nat.le_of_lt_succ r.isLt).antisymm (Nat.le_of_not_gt hr)
    subst r
    exact congrArg (fun a : Fin (q + 1) => a.val) hl

/-- Split a full label into its early coordinates and its final coordinate. -/
def labelEquiv (m : Fin h → ℕ) (q : ℕ) :
    Label (sizes m q) ≃ Label m × Fin (q + 1) where
  toFun x := (earlyLabel m q x, lastLabel m q x)
  invFun x := fullLabel m q x.1 x.2
  left_inv x := label_ext m q (earlyLabel_full ..) (lastLabel_full ..)
  right_inv x := Prod.ext (earlyLabel_full ..) (lastLabel_full ..)

theorem old_card_eq (m : Fin h → ℕ) (q : ℕ) :
    Fintype.card (Label (sizes m q)) = Fintype.card (Label m) * (q + 1) := by
  rw [Fintype.card_congr (labelEquiv m q), Fintype.card_prod, Fintype.card_fin]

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
  ⟨(List.finRange h).findIdx (fun r => decide (x r ≠ y r)), by
    have hk := List.findIdx_le_length (p := fun r : Fin h => decide (x r ≠ y r))
      (xs := List.finRange h)
    simp only [List.length_finRange] at hk
    omega⟩

theorem splitLevel_symm (m : Fin h → ℕ) (x y : Label m) :
    splitLevel m x y = splitLevel m y x := by
  simp only [splitLevel, ne_comm]

theorem splitLevel_ge (m : Fin h → ℕ) (q : ℕ)
    {p : Fresh (sizes m q)} {x y : Label (sizes m q)}
    (hx : Extends (sizes m q) p x) (hy : Extends (sizes m q) p y) :
    p.1 ≤ splitLevel m (earlyLabel m q x) (earlyLabel m q y) := by
  by_contra! hn
  change (splitLevel m (earlyLabel m q x) (earlyLabel m q y)).val < p.1.val at hn
  have hr := Nat.lt_of_lt_of_le hn (Nat.le_of_lt_succ p.1.isLt)
  have hfind := List.findIdx_getElem
    (xs := List.finRange h)
    (p := fun r => decide (earlyLabel m q x r ≠ earlyLabel m q y r))
    (w := by simpa only [List.length_finRange, splitLevel] using hr)
  have hne : earlyLabel m q x ⟨(splitLevel m _ _).val, hr⟩ ≠
      earlyLabel m q y ⟨(splitLevel m _ _).val, hr⟩ := by
    let t := (List.finRange h).findIdx (fun r => decide (earlyLabel m q x r ≠ earlyLabel m q y r))
    have ht : t < (List.finRange h).length := by
      simpa only [List.length_finRange, t, splitLevel] using hr
    have hget : (List.finRange h)[t] = ⟨(splitLevel m _ _).val, hr⟩ :=
      (List.getElem_finRange ht).trans (Fin.ext rfl)
    rw [← hget]
    exact of_decide_eq_true hfind
  apply hne
  apply Fin.ext
  let r : Fin h := ⟨(splitLevel m (earlyLabel m q x) (earlyLabel m q y)).val, hr⟩
  have hcast : r.castSucc = splitLevel m (earlyLabel m q x) (earlyLabel m q y) := Fin.ext rfl
  change (x r.castSucc).val = (y r.castSucc).val
  rw [hcast]
  exact congrArg (fun a => a.val) ((hx _ hn).symm.trans (hy _ hn))

def oldCard (m : Fin h → ℕ) (q : ℕ) : ℕ := Fintype.card (Label m) * (q + 1)

def axisSq (v : Axis n) : ℚ := ∑ r, v r ^ 2

def axisPair (v w : Axis n) : ℚ := ∑ r, v r * w r

def ell (q : ℕ) : ℚ := (q : ℚ) / (q + 1)

def rowSq (q : ℕ) (v : Row n) : ℚ := axisSq v.1 + ell q * v.2 ^ 2

def rowPair (q : ℕ) (v w : Row n) : ℚ := axisPair v.1 w.1 + ell q * v.2 * w.2

def axial (v : Axis n) : Row n := (v, 0)

/-- Gram pairing with either equal or distinct final simplex labels. -/
def crossPair (q : ℕ) (v w : Row n) (same : Bool) : ℚ :=
  axisPair v.1 w.1 + v.2 * w.2 * (if same then ell q else -1 / (q + 1 : ℚ))

/-- Squared distance with either equal or distinct final simplex labels. -/
def crossSq (q : ℕ) (v w : Row n) (same : Bool) : ℚ :=
  rowSq q v + rowSq q w - 2 * crossPair q v w same

/-- Squared norm of the sum of three vectors with a specified equality pattern. -/
def threeSq (q : ℕ) (v w z : Row n) (i j k : Fin 3) : ℚ :=
  rowSq q v + rowSq q w + rowSq q z +
    2 * (crossPair q v w (decide (i = j)) + crossPair q v z (decide (i = k)) +
      crossPair q w z (decide (j = k)))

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

def oldDistanceSq (x y : Label m) (same : Bool) : ℚ :=
  crossSq q (C.site (splitLevel m x y) x) (C.site (splitLevel m x y) y) same

def oldCurlSq (x y z : Label m) (p : Fin 5) : ℚ :=
  threeSq q
    (C.site (splitLevel m x y) x - C.site (splitLevel m x z) x)
    (C.site (splitLevel m y z) y - C.site (splitLevel m x y) y)
    (C.site (splitLevel m x z) z - C.site (splitLevel m y z) z)
    (pattern p 0) (pattern p 1) (pattern p 2)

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

/-- Test branch membership by comparing the level and each prefix coordinate. -/
def branchMatches (p : Fresh (sizes m q)) (s : Fin (h + 1)) (x : Label m) : Prop :=
  s = p.1 ∧ Extends (sizes m q) p (fullLabel m q x 0)

instance (p : Fresh (sizes m q)) (s : Fin (h + 1)) (x : Label m) :
    Decidable (branchMatches p s x) := by
  unfold branchMatches Extends
  infer_instance

theorem branchMatches_iff (p : Fresh (sizes m q)) (s : Fin (h + 1)) (x : Label m) :
    branchMatches p s x ↔ branch m q s x = p := by
  constructor
  · rintro ⟨rfl, hx⟩
    simpa only [earlyLabel_full] using branch_eq_of_extends m q p hx
  · intro he
    subst p
    exact ⟨rfl, branch_extends m q s x 0⟩

theorem freshDivergence_apply (p : Fresh (sizes m q)) (k : Fin n) :
    C.freshDivergence p k =
      (∑ r, C.flow p r k) - (∑ r, C.flow r p k) -
        (∑ s, ∑ x, if branchMatches p s x then (C.spoke s x).1 k else 0) := by
  simp only [freshDivergence, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply, ite_apply,
    branchMatches_iff]

/-- Finite rational checks on the prefix graph and its triangle classes. -/
structure Certificate : Prop where
  early_sizes : ∀ r, 2 ≤ m r
  final_dimension : 1 ≤ q
  support : ∀ p r, ¬ancestor m q p r →
    C.gain p r = 0 ∧ C.flow p r = 0 ∧ C.freshCap p r = 0
  old : ∀ x y (same : Bool), C.oldDistanceSq x y same ≤ 4
  oldTriangle : ∀ x y z (p : Fin 5), (p = 4 → 2 ≤ q) →
    C.oldCurlSq x y z p ≤ 4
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
