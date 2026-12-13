/- GID: D5/S3/Combinatorics/Graph/Eccentric/Poklukar/DiameterCandidates
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Eccentric/Poklukar/DiameterCandidates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: All rational score winners from rounded residue-class vertices. -/

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic of maximizing diameters in Poklukar, arXiv:2612.16448v1

The score below is the rational expression in Equations (7) and (8).
For the graph application, Proposition 5.1 must identify this expression with
the inverse connective eccentricity index of the canonical caterpillar.
Theorem 4.9 must then identify the maximizing trees of exact maximum degree
`Δ` via those caterpillars. Both graph statements are outside this module.
-/

namespace Poklukar.Quadratic

/-- The value of a rational quadratic with coefficients in descending degree order. -/
def eval (a b t x : ℚ) : ℚ :=
  a * x ^ 2 + b * x + t

/-- The vertex coordinate of a quadratic with nonzero leading coefficient. -/
def vertex (a b : ℚ) : ℚ :=
  -b / (2 * a)

private theorem eval_sub_eval {a b t x y : ℚ} (ha : a ≠ 0) :
    eval a b t x - eval a b t y =
      a * ((x - vertex a b) ^ 2 - (y - vertex a b) ^ 2) := by
  have hden : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have hv : vertex a b * (2 * a) = -b := by
    exact (div_mul_cancel₀ (-b) hden)
  calc
    eval a b t x - eval a b t y =
        a * ((x - vertex a b) ^ 2 - (y - vertex a b) ^ 2) +
          (vertex a b * (2 * a) + b) * (x - y) := by
            unfold eval
            ring
    _ = _ := by rw [hv, neg_add_cancel, zero_mul, add_zero]

/-- The quadratic has a smaller score exactly at a greater distance from its vertex. -/
theorem eval_lt_eval_iff {a b t x y : ℚ} (ha : a < 0) :
    eval a b t x < eval a b t y ↔ |y - vertex a b| < |x - vertex a b| := by
  rw [← sub_lt_zero, eval_sub_eval ha.ne, mul_sub, sub_lt_zero,
    mul_lt_mul_left_of_neg ha, sq_lt_sq]

/-- The weak score comparison is the reversed weak comparison of vertex distances. -/
theorem eval_le_eval_iff {a b t x y : ℚ} (ha : a < 0) :
    eval a b t x ≤ eval a b t y ↔ |y - vertex a b| ≤ |x - vertex a b| := by
  simpa only [not_lt] using
    not_congr (eval_lt_eval_iff (b := b) (t := t) (x := y) (y := x) ha)

/-- Clamp an integer to the closed interval with endpoints `lo` and `hi`. -/
def clamp (lo hi k : ℤ) : ℤ :=
  max lo (min hi k)

/-- The floor of `v`, clamped to the integer interval. -/
def floorCandidate (lo hi : ℤ) (v : ℚ) : ℤ :=
  clamp lo hi ⌊v⌋

/-- The ceiling of `v`, clamped to the integer interval. -/
def ceilCandidate (lo hi : ℤ) (v : ℚ) : ℤ :=
  clamp lo hi ⌈v⌉

/-- An integer is feasible and has score at least every feasible score. -/
def ArgmaxOn (score : ℤ → ℚ) (lo hi k : ℤ) : Prop :=
  lo ≤ k ∧ k ≤ hi ∧ ∀ j : ℤ, lo ≤ j → j ≤ hi → score j ≤ score k

private theorem clamp_bounds {lo hi : ℤ} (h : lo ≤ hi) (k : ℤ) :
    lo ≤ clamp lo hi k ∧ clamp lo hi k ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

private theorem candidate_closer {lo hi k : ℤ} (v : ℚ) (hlo : lo ≤ k) (hhi : k ≤ hi) :
    ∃ j : ℤ, (j = floorCandidate lo hi v ∨ j = ceilCandidate lo hi v) ∧
      (k = j ∨ |(j : ℚ) - v| < |(k : ℚ) - v|) := by
  by_cases hk : (k : ℚ) ≤ v
  · let j := floorCandidate lo hi v
    refine ⟨j, Or.inl rfl, ?_⟩
    have hkFloor : k ≤ ⌊v⌋ := Int.le_floor.2 hk
    have hj : j = min hi ⌊v⌋ := max_eq_right (le_min (hlo.trans hhi) (hlo.trans hkFloor))
    have hkj : k ≤ j := hj ▸ le_min hhi hkFloor
    rcases hkj.eq_or_lt with heq | hlt
    · exact Or.inl heq
    · right
      have hjFloor : (j : ℚ) ≤ v := Int.le_floor.1 (hj ▸ min_le_right hi ⌊v⌋)
      rw [abs_of_nonpos (sub_nonpos.mpr hjFloor), abs_of_nonpos (sub_nonpos.mpr hk)]
      exact neg_lt_neg (sub_lt_sub_right (Int.cast_lt.mpr hlt) v)
  · let j := ceilCandidate lo hi v
    refine ⟨j, Or.inr rfl, ?_⟩
    have hvk : v ≤ (k : ℚ) := (lt_of_not_ge hk).le
    have hCeilK : ⌈v⌉ ≤ k := Int.ceil_le.2 hvk
    have hCeilHi : ⌈v⌉ ≤ hi := hCeilK.trans hhi
    have hj : j = max lo ⌈v⌉ := by
      unfold j ceilCandidate clamp
      rw [min_eq_right hCeilHi]
    have hjk : j ≤ k := hj ▸ max_le hlo hCeilK
    rcases hjk.eq_or_lt with heq | hlt
    · exact Or.inl heq.symm
    · right
      have hCeilJ : v ≤ (j : ℚ) := Int.ceil_le.1 (hj ▸ le_max_right lo ⌈v⌉)
      rw [abs_of_nonneg (sub_nonneg.mpr hCeilJ), abs_of_nonneg (sub_nonneg.mpr hvk)]
      exact sub_lt_sub_right (Int.cast_lt.mpr hlt) v

/-- All interval maximizers are exactly the clamped floor and ceiling candidates
whose score is at least the other candidate's score. Both qualify on a tie. -/
theorem argmaxOn_iff {a b t : ℚ} {lo hi k : ℤ} (ha : a < 0) (h : lo ≤ hi) :
    let left := floorCandidate lo hi (vertex a b)
    let right := ceilCandidate lo hi (vertex a b)
    ArgmaxOn (fun j => eval a b t (j : ℚ)) lo hi k ↔
      (k = left ∧ eval a b t (right : ℚ) ≤ eval a b t (left : ℚ)) ∨
      (k = right ∧ eval a b t (left : ℚ) ≤ eval a b t (right : ℚ)) := by
  let left := floorCandidate lo hi (vertex a b)
  let right := ceilCandidate lo hi (vertex a b)
  change ArgmaxOn (fun j => eval a b t (j : ℚ)) lo hi k ↔
      (k = left ∧ eval a b t (right : ℚ) ≤ eval a b t (left : ℚ)) ∨
      (k = right ∧ eval a b t (left : ℚ) ≤ eval a b t (right : ℚ))
  have leftBounds : lo ≤ left ∧ left ≤ hi := clamp_bounds h _
  have rightBounds : lo ≤ right ∧ right ≤ hi := clamp_bounds h _
  constructor
  · rintro ⟨hlo, hhi, hmax⟩
    obtain ⟨j, hj, heq | hdist⟩ := candidate_closer (vertex a b) hlo hhi
    · subst k
      rcases hj with hleft | hright
      · refine Or.inl ⟨hleft, ?_⟩
        simpa only [hleft] using hmax right rightBounds.1 rightBounds.2
      · refine Or.inr ⟨hright, ?_⟩
        simpa only [hright] using hmax left leftBounds.1 leftBounds.2
    · have hjBounds : lo ≤ j ∧ j ≤ hi := by
        rcases hj with hleft | hright
        · exact hleft ▸ leftBounds
        · exact hright ▸ rightBounds
      exact False.elim ((not_lt_of_ge (hmax j hjBounds.1 hjBounds.2))
        ((eval_lt_eval_iff ha).2 hdist))
  · intro hbest
    have hmax
        (hleft : eval a b t (left : ℚ) ≤ eval a b t (k : ℚ))
        (hright : eval a b t (right : ℚ) ≤ eval a b t (k : ℚ))
        (j : ℤ) (hlo : lo ≤ j) (hhi : j ≤ hi) :
        eval a b t (j : ℚ) ≤ eval a b t (k : ℚ) := by
      obtain ⟨i, hiCandidate, hbetter⟩ := candidate_closer (vertex a b) hlo hhi
      have hji : eval a b t (j : ℚ) ≤ eval a b t (i : ℚ) := by
        rcases hbetter with rfl | hdist
        · exact le_rfl
        · exact ((eval_lt_eval_iff ha).2 hdist).le
      refine hji.trans ?_
      rcases hiCandidate with hl | hr
      · exact hl ▸ hleft
      · exact hr ▸ hright
    rcases hbest with ⟨rfl, hscore⟩ | ⟨rfl, hscore⟩
    · exact ⟨leftBounds.1, leftBounds.2, hmax le_rfl hscore⟩
    · exact ⟨rightBounds.1, rightBounds.2, hmax hscore le_rfl⟩


end Poklukar.Quadratic

namespace Poklukar

/-- The parity bit in Equation (7). -/
def parity (d : ℤ) : ℚ := (d % 2 : ℤ)

/-- The attachment coefficient in Proposition 5.1. -/
def attachment (k : ℚ) : ℚ := k + 1 / (k + 2) - 1 / 2

/-- Equation (8) with the Equation (7) path term substituted. At remainder zero
the last term vanishes because `attachment 0 = 0`. -/
def score (n c d : ℤ) : ℚ :=
  let q := (n - 1 - d) / c
  let r := (n - 1 - d) % c
  3 * (d : ℚ)^2 / 8 + 3 * d / 2 + parity d / 8 + ((n - 1 - d : ℤ) : ℚ) +
    attachment c * ((q : ℚ) * d - (⌊((q : ℚ) + 1)^2 / 4⌋ : ℤ)) +
    attachment r * (d - (⌈((q : ℚ) + 1) / 2⌉ : ℤ))

private theorem quotient_parity (q : ℤ) :
    ((⌊((q : ℚ) + 1)^2 / 4⌋ : ℤ) : ℚ) =
        (((q : ℚ) + 1)^2 - (1 - parity q)) / 4 ∧
    ((⌈((q : ℚ) + 1) / 2⌉ : ℤ) : ℚ) = ((q : ℚ) + 2 - parity q) / 2 := by
  let h : ℤ := q / 2
  have hq : q = 2 * h + q % 2 := by dsimp [h]; omega
  have hp : q % 2 = 0 ∨ q % 2 = 1 := by omega
  have hc : (q : ℚ) = 2 * (h : ℚ) + ((q % 2 : ℤ) : ℚ) := by exact_mod_cast hq
  rcases hp with hp | hp
  · rw [hp, Int.cast_zero, add_zero] at hc
    simp only [parity, hp, Int.cast_zero, hc]
    have hfloor : ⌊((2 * (h : ℚ) + 1)^2 / 4)⌋ = h^2 + h := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> nlinarith
    have hceil : ⌈(2 * (h : ℚ) + 1) / 2⌉ = h + 1 := by
      apply Int.ceil_eq_iff.mpr
      push_cast
      constructor <;> linarith
    rw [hfloor, hceil]
    push_cast
    constructor <;> ring
  · rw [hp, Int.cast_one] at hc
    simp only [parity, hp, Int.cast_one, hc]
    have hfloor : ⌊((2 * (h : ℚ) + 1 + 1)^2 / 4)⌋ = (h + 1)^2 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> nlinarith
    have hceil : ⌈(2 * (h : ℚ) + 1 + 1) / 2⌉ = h + 1 := by
      apply Int.ceil_eq_iff.mpr
      push_cast
      constructor <;> linarith
    rw [hfloor, hceil]
    push_cast
    constructor <;> ring

/-- Coefficient of the square of the diameter. -/
def leading (c : ℚ) : ℚ := 3 / 8 - attachment c * (1 / c + 1 / (4 * c^2))

/-- Coefficient of the diameter, where `m = n - 1 - r`. -/
def linear (c m r : ℚ) : ℚ :=
  1 / 2 + attachment c * (m / c + (m + c) / (2 * c^2)) +
    attachment r * (1 + 1 / (2 * c))

/-- Constant term with the diameter and quotient parity bits held fixed. -/
def offset (n c m r diameterParity quotientParity : ℚ) : ℚ :=
  n - 1 + diameterParity / 8 -
    attachment c * ((m / c + 1)^2 - (1 - quotientParity)) / 4 -
    attachment r * (m / c + 2 - quotientParity) / 2

/-- The exact rational expansion of Equation (8). -/
private theorem score_quadratic (n c d : ℤ) (hc : c ≠ 0) :
    let r := (n - 1 - d) % c
    let m := n - 1 - r
    score n c d =
      leading c * (d : ℚ)^2 + linear c m r * d +
        offset n c m r (parity d) (parity ((n - 1 - d) / c)) := by
  dsimp only
  set q := (n - 1 - d) / c
  set r := (n - 1 - d) % c
  let m := n - 1 - r
  change score n c d = leading c * (d : ℚ)^2 + linear c m r * d +
    offset n c m r (parity d) (parity q)
  have hInt : q * c + r = n - 1 - d := by
    simpa [q, r, mul_comm] using Int.mul_ediv_add_emod (n - 1 - d) c
  have hRat : (q : ℚ) * c + r = (n : ℚ) - 1 - d := by exact_mod_cast hInt
  have hcRat : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hq : (q : ℚ) = ((m : ℚ) - d) / c := by
    apply (eq_div_iff hcRat).mpr
    push_cast [m]
    linarith
  rcases quotient_parity q with ⟨hfloor, hceil⟩
  change 3 * (d : ℚ)^2 / 8 + 3 * d / 2 + parity d / 8 + ((n - 1 - d : ℤ) : ℚ) +
    attachment c * ((q : ℚ) * d - (⌊((q : ℚ) + 1)^2 / 4⌋ : ℤ)) +
    attachment r * (d - (⌈((q : ℚ) + 1) / 2⌉ : ℤ)) = _
  rw [hfloor, hceil, hq]
  push_cast
  unfold leading linear offset
  field_simp [hcRat]
  ring

/-- The quadratic is strictly concave throughout the range `Δ ≥ 4`. -/
private theorem leading_neg {c : ℚ} (hc : 2 ≤ c) : leading c < 0 := by
  have hc0 : 0 < c := by linarith
  have hc2 : 0 < c + 2 := by linarith
  have hratio : attachment c / c = 1 - 1 / (2 * (c + 2)) := by
    unfold attachment
    field_simp [hc0.ne', hc2.ne']
    ring
  have hfrac : 1 / (2 * (c + 2)) ≤ (1 : ℚ) / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (c + 2))).mpr
    linarith
  have hratioPos : 0 < attachment c / c := by linarith
  have ha : 0 < attachment c := (div_pos_iff_of_pos_right hc0).mp hratioPos
  have hterm : 0 < attachment c * (1 / (4 * c^2)) := by positivity
  have hdiv : attachment c * (1 / c) = attachment c / c := by ring
  unfold leading
  rw [mul_add, hdiv]
  linarith

/-- Lower endpoint of Equation (4), with `c = Δ - 2`. -/
def firstDiameter (n c : ℤ) : ℤ := ⌈((n : ℚ) + c - 1) / (c + 1)⌉

/-- Upper endpoint of Equation (4), with `c = Δ - 2`. -/
def lastDiameter (n c : ℤ) : ℤ := n - c - 1

def Feasible (n c d : ℤ) : Prop := firstDiameter n c ≤ d ∧ d ≤ lastDiameter n c

/-- There are enough extra leaves to saturate one vertex and enough capacity
across the `d - 1` internal vertices. -/
theorem feasible_iff_leaf_budget {n c d : ℤ} (hc : 0 < c) :
    Feasible n c d ↔ c ≤ n - 1 - d ∧ n - 1 - d ≤ c * (d - 1) := by
  have hcRat : (0 : ℚ) < c := by exact_mod_cast hc
  have hc1 : (0 : ℚ) < (c : ℚ) + 1 := by linarith
  unfold Feasible firstDiameter lastDiameter
  rw [Int.ceil_le, div_le_iff₀ hc1]
  have hl : (n : ℚ) + c - 1 ≤ (d : ℚ) * (c + 1) ↔
      n - 1 - d ≤ c * (d - 1) := by
    have hcast : ((n - 1 - d : ℤ) : ℚ) ≤ ((c * (d - 1) : ℤ) : ℚ) ↔
        n - 1 - d ≤ c * (d - 1) := Int.cast_le
    rw [← hcast]
    push_cast
    constructor <;> intro h <;> linarith
  rw [hl]
  omega

theorem feasible_last {n c : ℤ} (hc : 0 < c) (hn : c + 3 ≤ n) :
    Feasible n c (lastDiameter n c) := by
  apply (feasible_iff_leaf_budget hc).mpr
  have hK : n - 1 - lastDiameter n c = c := by unfold lastDiameter; omega
  rw [hK]
  refine ⟨le_rfl, ?_⟩
  calc
    c = c * 1 := (mul_one c).symm
    _ ≤ c * (lastDiameter n c - 1) :=
      mul_le_mul_of_nonneg_left (by unfold lastDiameter; omega) hc.le

/-- Substituting a diameter on the affine lattice preserves the remainder and
both parity bits used by Equation (8). -/
private theorem residue_parameters (n c s k : ℤ) (hc : c ≠ 0) :
    let d := s + (2 * c) * k
    (n - 1 - d) % c = (n - 1 - s) % c ∧
    parity d = parity s ∧
    parity ((n - 1 - d) / c) = parity ((n - 1 - s) / c) := by
  dsimp only
  have hbudget : n - 1 - (s + (2 * c) * k) = (n - 1 - s) + c * (-(2 * k)) := by
    ring
  have hdiameter : s + (2 * c) * k = s + (c * k) * 2 := by ring
  have hquotient : (n - 1 - (s + (2 * c) * k)) / c =
      (n - 1 - s) / c + (-k) * 2 := by
    rw [hbudget, Int.add_mul_ediv_left _ _ hc]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hbudget, Int.add_mul_emod_self_left]
  · rw [hdiameter, parity, parity, Int.add_mul_emod_self_right]
  · rw [hquotient, parity, parity, Int.add_mul_emod_self_right]

/-- Equation (8) is one quadratic in the diameter throughout a residue class
modulo `2c`. The remainder and both parity bits are read at its representative. -/
theorem score_on_residue (n c s k : ℤ) (hc : c ≠ 0) :
    let r := (n - 1 - s) % c
    let m := n - 1 - r
    let d := s + (2 * c) * k
    score n c d =
      leading c * (d : ℚ)^2 + linear c m r * d +
        offset n c m r (parity s) (parity ((n - 1 - s) / c)) := by
  dsimp only
  rw [score_quadratic n c _ hc]
  rcases residue_parameters n c s k hc with ⟨hr, hd, hq⟩
  rw [hr, hd, hq]

/-- First feasible lattice index in the class represented by `s`. -/
def firstIndex (n c s : ℤ) : ℤ := ⌈((firstDiameter n c : ℚ) - s) / (2 * c)⌉

/-- Last feasible lattice index in the class represented by `s`. -/
def lastIndex (n c s : ℤ) : ℤ := ⌊((lastDiameter n c : ℚ) - s) / (2 * c)⌋

private theorem feasible_on_residue {n c s k : ℤ} (hc : 0 < c) :
    Feasible n c (s + (2 * c) * k) ↔ firstIndex n c s ≤ k ∧ k ≤ lastIndex n c s := by
  have hcRat : (0 : ℚ) < c := by exact_mod_cast hc
  have hstep : (0 : ℚ) < 2 * (c : ℚ) := by linarith
  unfold Feasible firstIndex lastIndex
  rw [Int.ceil_le, Int.le_floor, div_le_iff₀ hstep, le_div_iff₀ hstep]
  have hL : firstDiameter n c ≤ s + (2 * c) * k ↔
      (firstDiameter n c : ℚ) ≤ (s : ℚ) + 2 * c * k := by
    exact_mod_cast (Iff.rfl : firstDiameter n c ≤ s + 2 * c * k ↔ _)
  have hU : s + (2 * c) * k ≤ lastDiameter n c ↔
      (s : ℚ) + 2 * c * k ≤ (lastDiameter n c : ℚ) := by
    exact_mod_cast (Iff.rfl : s + 2 * c * k ≤ lastDiameter n c ↔ _)
  rw [hL, hU]
  constructor <;> rintro ⟨hL, hU⟩ <;> constructor <;> linarith

/-- The diameter represented by index `k` in the residue class `s`. -/
def diameterAt (c s k : ℤ) : ℤ := s + (2 * c) * k

/-- The vertex of the diameter-space quadratic in this residue class. -/
def diameterVertex (n c s : ℤ) : ℚ :=
  let r := (n - 1 - s) % c
  Quadratic.vertex (leading c) (linear c (n - 1 - r : ℤ) r)

/-- The same vertex in lattice-index coordinates. -/
def indexVertex (n c s : ℤ) : ℚ := (diameterVertex n c s - s) / (2 * c)

def floorIndex (n c s : ℤ) : ℤ :=
  Quadratic.floorCandidate (firstIndex n c s) (lastIndex n c s) (indexVertex n c s)

def ceilIndex (n c s : ℤ) : ℤ :=
  Quadratic.ceilCandidate (firstIndex n c s) (lastIndex n c s) (indexVertex n c s)

/-- Every class maximizer is obtained by rounding its rational vertex to the
floor or ceiling index, clamping, and comparing the two resulting scores. -/
theorem residue_argmax_iff {n c s k : ℤ} (hc : 2 ≤ c)
    (h : firstIndex n c s ≤ lastIndex n c s) :
    let f := fun j => score n c (diameterAt c s j)
    Quadratic.ArgmaxOn f (firstIndex n c s) (lastIndex n c s) k ↔
      (k = floorIndex n c s ∧ f (ceilIndex n c s) ≤ f (floorIndex n c s)) ∨
      (k = ceilIndex n c s ∧ f (floorIndex n c s) ≤ f (ceilIndex n c s)) := by
  let r := (n - 1 - s) % c
  let m := n - 1 - r
  let a := leading (c : ℚ)
  let b := linear c m r
  let t := offset n c m r (parity s) (parity ((n - 1 - s) / c))
  let step : ℚ := 2 * (c : ℚ)
  let f := fun j => score n c (diameterAt c s j)
  let g := fun j : ℤ => Quadratic.eval (a * step^2) (step * (2 * a * s + b))
    (Quadratic.eval a b t s) j
  have hcRat : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have ha : a < 0 := leading_neg hcRat
  have hstep : 0 < step := by dsimp [step]; linarith
  have hleading : a * step^2 < 0 := mul_neg_of_neg_of_pos ha (sq_pos_of_pos hstep)
  have hf : f = g := by
    funext j
    change score n c (s + (2 * c) * j) = g j
    rw [score_on_residue n c s j (by omega)]
    unfold g Quadratic.eval
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    change a * ((s : ℚ) + step * j)^2 + b * ((s : ℚ) + step * j) + t = _
    ring
  have hv : Quadratic.vertex (a * step^2) (step * (2 * a * s + b)) = indexVertex n c s := by
    change Quadratic.vertex (a * step^2) (step * (2 * a * s + b)) =
      (Quadratic.vertex a b - s) / step
    unfold Quadratic.vertex
    field_simp [ha.ne, hstep.ne']
    ring
  change Quadratic.ArgmaxOn f (firstIndex n c s) (lastIndex n c s) k ↔
    (k = floorIndex n c s ∧ f (ceilIndex n c s) ≤ f (floorIndex n c s)) ∨
    (k = ceilIndex n c s ∧ f (floorIndex n c s) ≤ f (ceilIndex n c s))
  rw [hf]
  simpa only [hv, floorIndex, ceilIndex] using
    (Quadratic.argmaxOn_iff (k := k) (b := step * (2 * a * s + b)) (t := Quadratic.eval a b t s) hleading h)

/-- A feasible diameter maximizes the score on its class exactly when it is
nearest to the diameter-space vertex. Equal distances allow equal maxima. -/
theorem residue_argmax_iff_nearest {n c s k : ℤ} (hc : 2 ≤ c) :
    let v := diameterVertex n c s
    Quadratic.ArgmaxOn (fun j => score n c (diameterAt c s j))
      (firstIndex n c s) (lastIndex n c s) k ↔
      firstIndex n c s ≤ k ∧ k ≤ lastIndex n c s ∧
        ∀ j : ℤ, firstIndex n c s ≤ j → j ≤ lastIndex n c s →
          |(diameterAt c s k : ℚ) - v| ≤ |(diameterAt c s j : ℚ) - v| := by
  have hcRat : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have ha := leading_neg hcRat
  have hcNe : c ≠ 0 := by omega
  have hcompare (j : ℤ) :
      score n c (diameterAt c s j) ≤ score n c (diameterAt c s k) ↔
        |(diameterAt c s k : ℚ) - diameterVertex n c s| ≤
          |(diameterAt c s j : ℚ) - diameterVertex n c s| := by
    unfold diameterAt
    rw [score_on_residue n c s j hcNe, score_on_residue n c s k hcNe]
    exact Quadratic.eval_le_eval_iff ha
  constructor
  · rintro ⟨hl, hu, hmax⟩
    exact ⟨hl, hu, fun j hjl hju => (hcompare j).mp (hmax j hjl hju)⟩
  · rintro ⟨hl, hu, hnearest⟩
    exact ⟨hl, hu, fun j hjl hju => (hcompare j).mpr (hnearest j hjl hju)⟩

/-- Representatives in `[0,2c)` whose classes contain feasible diameters. -/
private def nonemptyClasses (n c : ℤ) : Finset ℕ :=
  (Finset.range (2 * c).toNat).filter fun s => firstIndex n c s ≤ lastIndex n c s

/-- The two clamped images of each nonempty class. Duplicates are removed. -/
def candidates (n c : ℤ) : Finset ℤ :=
  let classes := nonemptyClasses n c
  (classes.image fun s : ℕ => diameterAt c s (floorIndex n c s)) ∪
    (classes.image fun s : ℕ => diameterAt c s (ceilIndex n c s))

private theorem mem_nonemptyClasses {n c : ℤ} {s : ℕ} (hc : 0 < c) :
    s ∈ nonemptyClasses n c ↔ (s : ℤ) < 2 * c ∧ firstIndex n c s ≤ lastIndex n c s := by
  simp only [nonemptyClasses, Finset.mem_filter, Finset.mem_range]
  omega

private theorem mem_candidates {n c d : ℤ} :
    d ∈ candidates n c ↔ ∃ s ∈ nonemptyClasses n c,
      d = diameterAt c s (floorIndex n c s) ∨ d = diameterAt c s (ceilIndex n c s) := by
  simp only [candidates, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨s, hs, Or.inl rfl⟩
    · exact ⟨s, hs, Or.inr rfl⟩
  · rintro ⟨s, hs, rfl | rfl⟩
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩

private theorem feasible_of_mem_candidates {n c d : ℤ} (hc : 0 < c) (hd : d ∈ candidates n c) :
    Feasible n c d := by
  obtain ⟨s, hs, rfl | rfl⟩ := mem_candidates.mp hd <;>
    exact (feasible_on_residue hc).mpr
      (Quadratic.clamp_bounds ((mem_nonemptyClasses hc).mp hs).2 _)

/-- Canonical lattice coordinates of a feasible diameter. -/
private theorem feasible_coordinates {n c d : ℤ} (hc : 0 < c) (hd : Feasible n c d) :
    ∃ (s : ℕ) (k : ℤ), s ∈ nonemptyClasses n c ∧
      firstIndex n c s ≤ k ∧ k ≤ lastIndex n c s ∧ d = diameterAt c s k := by
  let step := 2 * c
  have hstep : 0 < step := by dsimp [step]; omega
  let s := (d % step).toNat
  let k := d / step
  have hs : (s : ℤ) = d % step := Int.toNat_of_nonneg (Int.emod_nonneg _ hstep.ne')
  have hrepr : d = diameterAt c s k := by
    unfold diameterAt
    rw [hs, Int.add_comm]
    exact (Int.mul_ediv_add_emod d step).symm
  have hbounds := (feasible_on_residue hc).mp (hrepr ▸ hd)
  have hres : (s : ℤ) < 2 * c := hs ▸ Int.emod_lt_of_pos _ hstep
  exact ⟨s, k, (mem_nonemptyClasses hc).mpr ⟨hres, hbounds.1.trans hbounds.2⟩,
    hbounds.1, hbounds.2, hrepr⟩

/-- Each feasible diameter is weakly dominated by one of the candidates
in its own residue class. -/
private theorem exists_candidate_ge {n c d : ℤ} (hc : 2 ≤ c) (hd : Feasible n c d) :
    ∃ e ∈ candidates n c, score n c d ≤ score n c e := by
  obtain ⟨s, k, hs, hfirst, hlast, rfl⟩ := feasible_coordinates (by omega) hd
  let f := fun j => score n c (diameterAt c s j)
  let lo := floorIndex n c s
  let hi := ceilIndex n c s
  have harg (j : ℤ) := residue_argmax_iff (k := j) hc (hfirst.trans hlast)
  rcases le_total (f hi) (f lo) with h | h
  · have hmax := (harg lo).mpr (Or.inl ⟨rfl, h⟩)
    exact ⟨diameterAt c s lo, mem_candidates.mpr ⟨s, hs, Or.inl rfl⟩,
      hmax.2.2 k hfirst hlast⟩
  · have hmax := (harg hi).mpr (Or.inr ⟨rfl, h⟩)
    exact ⟨diameterAt c s hi, mem_candidates.mpr ⟨s, hs, Or.inr rfl⟩,
      hmax.2.2 k hfirst hlast⟩

def MaximizesScore (n c d : ℤ) : Prop :=
  Feasible n c d ∧ ∀ e, Feasible n c e → score n c e ≤ score n c d

/-- All maximizing diameters for the arithmetic score, including ties within
and between residue classes. The finite comparison uses at most `4c` diameters. -/
theorem maximizesScore_iff {n c d : ℤ} (hc : 2 ≤ c) :
    MaximizesScore n c d ↔ d ∈ candidates n c ∧
      ∀ e ∈ candidates n c, score n c e ≤ score n c d := by
  have hcPos : 0 < c := by omega
  constructor
  · rintro ⟨hd, hmax⟩
    obtain ⟨s, k, hs, hfirst, hlast, rfl⟩ := feasible_coordinates hcPos hd
    have hlocal : Quadratic.ArgmaxOn (fun j => score n c (diameterAt c s j))
        (firstIndex n c s) (lastIndex n c s) k :=
      ⟨hfirst, hlast, fun j hj₁ hj₂ => hmax _ ((feasible_on_residue hcPos).mpr ⟨hj₁, hj₂⟩)⟩
    have hmem : diameterAt c s k ∈ candidates n c := by
      apply mem_candidates.mpr
      refine ⟨s, hs, ?_⟩
      rcases (residue_argmax_iff hc (hfirst.trans hlast)).mp hlocal with ⟨hk, _⟩ | ⟨hk, _⟩
      · exact Or.inl (congrArg (diameterAt c s) hk)
      · exact Or.inr (congrArg (diameterAt c s) hk)
    exact ⟨hmem, fun e he => hmax e (feasible_of_mem_candidates hcPos he)⟩
  · rintro ⟨hd, hmax⟩
    refine ⟨feasible_of_mem_candidates hcPos hd, fun e he => ?_⟩
    obtain ⟨candidate, hmem, hle⟩ := exists_candidate_ge hc he
    exact hle.trans (hmax candidate hmem)


end Poklukar
