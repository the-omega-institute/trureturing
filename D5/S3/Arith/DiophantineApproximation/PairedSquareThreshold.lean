/- GID: D5/S3/Arith/DiophantineApproximation/PairedSquareThreshold
   generality: G
   mirror-B: D5/B/S3/Arith/DiophantineApproximation/PairedSquareThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Eliminate a common signed coordinate and certify an integer ratio bound. -/

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

namespace D5.S3.Arith.DiophantineApproximation.PairedSquareThreshold

/-- The two tests from a row use opposite signs on its third coefficient. -/
structure Row where
  l : ℤ
  j : ℤ
  k : ℤ
  scale : ℤ

namespace Row

def normSq (r : Row) : ℤ := r.l ^ 2 + r.j ^ 2 + r.k ^ 2

def planar (r : Row) (x y : ℤ) : ℤ := r.scale * (r.l * x + r.j * y) ^ 2

def denominator (r : Row) : ℤ := max 1 r.normSq

def score (r : Row) (x y : ℤ) : ℚ := (r.planar x y : ℚ) / (r.denominator : ℚ)

def valid (r : Row) (opened : Bool) : Prop :=
  0 < r.scale ∧ (opened = true → r.scale * r.k ^ 2 ≤ r.normSq)

def pair (r : Row) (opened : Bool) (x y z m : ℤ) : Prop :=
  let a := r.l * x + r.j * y
  let b := r.k * z
  if opened then
    r.normSq * m < r.scale * (a + b) ^ 2 ∧
      r.normSq * m < r.scale * (a - b) ^ 2
  else
    r.scale * (a + b) ^ 2 ≤ r.normSq * m ∧
      r.scale * (a - b) ^ 2 ≤ r.normSq * m

private theorem pair_zero (r : Row) {opened : Bool} {x y z m : ℤ}
    (hr : r.valid opened) (hm : z ^ 2 ≤ m) (h : r.pair opened x y z m) :
    r.pair opened x y 0 m := by
  let a := r.l * x + r.j * y
  let b := r.k * z
  obtain ⟨hscale, hkb⟩ := hr
  have hnorm : 0 ≤ r.normSq := by unfold normSq; positivity
  cases opened
  · change r.scale * (a + b) ^ 2 ≤ r.normSq * m ∧
      r.scale * (a - b) ^ 2 ≤ r.normSq * m at h
    have hb : 0 ≤ r.scale * b ^ 2 := mul_nonneg hscale.le (sq_nonneg b)
    have hplanar : r.scale * a ^ 2 ≤ r.normSq * m := by
      nlinarith only [h.1, h.2, hb]
    simpa [pair, a] using (And.intro hplanar hplanar)
  · change r.normSq * m < r.scale * (a + b) ^ 2 ∧
      r.normSq * m < r.scale * (a - b) ^ 2 at h
    have hb : r.scale * b ^ 2 ≤ r.normSq * m := calc
      r.scale * b ^ 2 = (r.scale * r.k ^ 2) * z ^ 2 := by dsimp [b]; ring
      _ ≤ r.normSq * z ^ 2 :=
        mul_le_mul_of_nonneg_right (hkb rfl) (sq_nonneg z)
      _ ≤ r.normSq * m := mul_le_mul_of_nonneg_left hm hnorm
    have hplanar : r.normSq * m < r.scale * a ^ 2 := by
      by_contra! ha
      have hdiff : abs (|a| - |b|) ≤ max |a| |b| := abs_le.mpr ⟨by
        have h := le_max_right |a| |b|
        have hzero := abs_nonneg a
        omega, by
        have h := le_max_left |a| |b|
        have hzero := abs_nonneg b
        omega⟩
      have hdiffSq := sq_le_sq.mpr (show abs (|a| - |b|) ≤ abs (max (abs a) (abs b)) by
        simpa [abs_of_nonneg ((abs_nonneg a).trans (le_max_left _ _))] using hdiff)
      have hmax : r.scale * (max |a| |b|) ^ 2 ≤ r.normSq * m := by
        rcases le_total |a| |b| with hle | hle
        · simpa [max_eq_right hle, sq_abs] using hb
        · simpa [max_eq_left hle, sq_abs] using ha
      have hsmall := (mul_le_mul_of_nonneg_left hdiffSq hscale.le).trans hmax
      have hp := abs_mul a b
      by_cases hab : 0 ≤ a * b
      · rw [abs_of_nonneg hab] at hp
        have he : (|a| - |b|) ^ 2 = (a - b) ^ 2 := by
          nlinarith only [sq_abs a, sq_abs b, hp]
        exact (not_lt_of_ge (he ▸ hsmall)) h.2
      · rw [abs_of_nonpos (le_of_not_ge hab)] at hp
        have he : (|a| - |b|) ^ 2 = (a + b) ^ 2 := by
          nlinarith only [sq_abs a, sq_abs b, hp]
        exact (not_lt_of_ge (he ▸ hsmall)) h.1
    simpa [pair, a] using (And.intro hplanar hplanar)

private theorem planar_zero {r : Row} (h : r.normSq = 0) (x y : ℤ) :
    r.planar x y = 0 := by
  have h' : r.l ^ 2 + r.j ^ 2 + r.k ^ 2 = 0 := h
  have hl : r.l = 0 := by
    by_contra hne
    nlinarith only [h', sq_pos_of_ne_zero hne, sq_nonneg r.j, sq_nonneg r.k]
  have hj : r.j = 0 := by
    by_contra hne
    nlinarith only [h', sq_nonneg r.l, sq_pos_of_ne_zero hne, sq_nonneg r.k]
  simp [planar, hl, hj]

private theorem denominator_pos (r : Row) : 0 < r.denominator :=
  (show (0 : ℤ) < 1 by decide).trans_le (le_max_left _ _)

private theorem denominator_eq {r : Row} (h : 0 < r.normSq) : r.denominator = r.normSq :=
  max_eq_right (by omega)

private theorem score_le_iff (r : Row) {x y m : ℤ} (hm : 0 ≤ m) :
    r.score x y ≤ (m : ℚ) ↔ r.planar x y ≤ r.normSq * m := by
  by_cases h : 0 < r.normSq
  · have hq : (0 : ℚ) < (r.normSq : ℚ) := by exact_mod_cast h
    rw [score, denominator_eq h, div_le_iff₀ hq, mul_comm (m : ℚ)]
    constructor <;> intro h <;> exact_mod_cast h
  · have hn : 0 ≤ r.normSq := by unfold normSq; positivity
    have hz : r.normSq = 0 := by omega
    simp [score, planar_zero hz, hz, hm]

private theorem lt_score_iff (r : Row) {x y m : ℤ} (hm : 0 ≤ m) :
    (m : ℚ) < r.score x y ↔ r.normSq * m < r.planar x y := by
  rw [← not_le, ← not_le, score_le_iff r hm]

end Row

/-- The least nonnegative integer upper bound of the normalized scores for the closed rows. -/
def leastThreshold {ι : Type*} [Fintype ι] (rows : ι → Row) (opened : ι → Bool)
    (x y : ℤ) : ℕ :=
  Finset.univ.sup fun i => if opened i then 0 else ⌈(rows i).score x y⌉₊

/-- At a fixed integer threshold the paired decisions are jointly realizable precisely when
the threshold covers every closed score and is strictly below every open score. The hidden
coordinate can be chosen to be zero. -/
private theorem realization_at_iff {ι : Type*} [Fintype ι] (rows : ι → Row) (opened : ι → Bool)
    (x y m : ℤ) (hv : ∀ i, (rows i).valid (opened i)) :
    (∃ z : ℤ, z ^ 2 ≤ m ∧ ∀ i, (rows i).pair (opened i) x y z m) ↔
      (leastThreshold rows opened x y : ℤ) ≤ m ∧
        ∀ i, opened i = true → (m : ℚ) < (rows i).score x y := by
  constructor
  · rintro ⟨z, hm, hall⟩
    have hm0 := (sq_nonneg z).trans hm
    have hz i := Row.pair_zero (rows i) (hv i) hm (hall i)
    have hbound : leastThreshold rows opened x y ≤ m.toNat := by
      apply Finset.sup_le
      intro i _
      cases hi : opened i
      · have hoff := hz i
        rw [hi] at hoff
        have h : (rows i).planar x y ≤ (rows i).normSq * m := by
          simpa [Row.pair, Row.planar] using hoff
        have he := (Row.score_le_iff (rows i) hm0).2 h
        have hcast : (m.toNat : ℚ) = (m : ℚ) := by
          exact_mod_cast Int.toNat_of_nonneg hm0
        rw [← hcast] at he
        simpa [hi, Nat.ceil_le] using he
      · simp
    refine ⟨(Int.ofNat_le.mpr hbound).trans_eq (Int.toNat_of_nonneg hm0), ?_⟩
    intro i hi
    have he := hz i
    rw [hi] at he
    have hopen : (rows i).normSq * m < (rows i).planar x y := by
      simpa [Row.pair, Row.planar] using he
    exact (Row.lt_score_iff (rows i) hm0).2 hopen
  · rintro ⟨hm, h⟩
    have hm0 := (Int.natCast_nonneg _).trans hm
    refine ⟨0, by simpa using hm0, ?_⟩
    intro i
    cases hi : opened i
    · have hs := Finset.le_sup (f := fun a => if opened a then 0 else
          ⌈(rows a).score x y⌉₊) (Finset.mem_univ i)
      have hc : ⌈(rows i).score x y⌉₊ ≤ leastThreshold rows opened x y := by
        simpa [leastThreshold, hi] using hs
      have hn : ((leastThreshold rows opened x y : ℕ) : ℚ) ≤ (m : ℚ) := by
        exact_mod_cast hm
      have hs : (rows i).score x y ≤ (m : ℚ) := (Nat.ceil_le.mp hc).trans hn
      simpa [hi, Row.pair, Row.planar] using
        (Row.score_le_iff (rows i) hm0).1 hs
    · simpa [hi, Row.pair, Row.planar] using
        (Row.lt_score_iff (rows i) hm0).1 (h i hi)


/-- The feasible integer thresholds form an interval. Its lower endpoint is the least
nonnegative integer covering the closed scores. The interval is nonempty exactly when that
endpoint is strictly below the open scores. -/
theorem realization_iff {ι : Type*} [Fintype ι] (rows : ι → Row) (opened : ι → Bool)
    (x y : ℤ) (hv : ∀ i, (rows i).valid (opened i)) :
    (∀ m : ℤ, (∃ z : ℤ, z ^ 2 ≤ m ∧ ∀ i, (rows i).pair (opened i) x y z m) ↔
      (leastThreshold rows opened x y : ℤ) ≤ m ∧
        ∀ i, opened i = true → (m : ℚ) < (rows i).score x y) ∧
    ((∃ z m : ℤ, z ^ 2 ≤ m ∧ ∀ i, (rows i).pair (opened i) x y z m) ↔
      ∀ i, opened i = true → (leastThreshold rows opened x y : ℚ) < (rows i).score x y) := by
  refine ⟨fun m => realization_at_iff rows opened x y m hv, ?_⟩
  constructor
  · rintro ⟨z, m, hz, hp⟩
    obtain ⟨hm, ho⟩ := (realization_at_iff rows opened x y m hv).mp ⟨z, hz, hp⟩
    have hq : (leastThreshold rows opened x y : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    exact fun i hi => hq.trans_lt (ho i hi)
  · intro h
    let m : ℤ := leastThreshold rows opened x y
    have ho : ∀ i, opened i = true → (m : ℚ) < (rows i).score x y := by
      simpa [m] using h
    obtain ⟨z, hz, hp⟩ := (realization_at_iff rows opened x y m hv).mpr ⟨le_rfl, ho⟩
    exact ⟨z, m, hz, hp⟩

/-- An ordered choice of an open row and a closed row of the observed pattern. -/
structure Comparison {ι : Type*} (opened : ι → Bool) where
  openRow : ι
  closedRow : ι
  isOpen : opened openRow = true
  isClosed : opened closedRow = false

namespace Comparison

/-- Difference of projected scores after clearing the positive denominators. -/
def gap {ι : Type*} {opened : ι → Bool} (p : Comparison opened) (rows : ι → Row)
    (x y : ℤ) : ℤ :=
  (rows p.closedRow).denominator * (rows p.openRow).planar x y -
    (rows p.openRow).denominator * (rows p.closedRow).planar x y

private theorem gap_pos {ι : Type*} {opened : ι → Bool} (p : Comparison opened)
    (rows : ι → Row) {x y z m : ℤ} (hv : ∀ i, (rows i).valid (opened i))
    (hm : z ^ 2 ≤ m) (hall : ∀ i, (rows i).pair (opened i) x y z m) :
    0 < p.gap rows x y := by
  have hop := Row.pair_zero (rows p.openRow) (hv p.openRow) hm (hall p.openRow)
  have hcl := Row.pair_zero (rows p.closedRow) (hv p.closedRow) hm (hall p.closedRow)
  rw [p.isOpen] at hop
  rw [p.isClosed] at hcl
  have ha : (rows p.openRow).normSq * m < (rows p.openRow).planar x y := by
    simpa [Row.pair, Row.planar] using hop
  have hb : (rows p.closedRow).planar x y ≤ (rows p.closedRow).normSq * m := by
    simpa [Row.pair, Row.planar] using hcl
  have hopPos : 0 < (rows p.openRow).normSq := by
    have hnorm : 0 ≤ (rows p.openRow).normSq := by unfold Row.normSq; positivity
    rcases eq_or_lt_of_le hnorm with he | hp
    · rw [← he, Row.planar_zero he.symm, zero_mul] at ha
      exact (lt_irrefl (0 : ℤ) ha).elim
    · exact hp
  rw [← Row.denominator_eq hopPos] at ha
  have hclosed : (rows p.closedRow).planar x y ≤ (rows p.closedRow).denominator * m :=
    hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ((sq_nonneg z).trans hm))
  have hleft := mul_le_mul_of_nonneg_left hclosed (Row.denominator_pos (rows p.openRow)).le
  have hright := mul_lt_mul_of_pos_left ha (Row.denominator_pos (rows p.closedRow))
  apply sub_pos.mpr
  calc
    (rows p.openRow).denominator * (rows p.closedRow).planar x y
        ≤ (rows p.openRow).denominator * ((rows p.closedRow).denominator * m) := hleft
    _ = (rows p.closedRow).denominator * ((rows p.openRow).denominator * m) := by ring
    _ < (rows p.closedRow).denominator * (rows p.openRow).planar x y := hright

private theorem gap_abs {ι : Type*} {opened : ι → Bool} (p : Comparison opened)
    (rows : ι → Row) {x y : ℤ} (hsame : 0 < x * y) :
    p.gap rows |x| |y| = p.gap rows x y := by
  rcases mul_pos_iff.mp hsame with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_nonneg hx.le, abs_of_nonneg hy.le]
  · rw [abs_of_nonpos hx.le, abs_of_nonpos hy.le]
    unfold gap Row.planar
    ring

end Comparison

private theorem positive_linear {a b x y : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hx : 0 < x) (hy : 0 < y) :
    0 < a * x + b * y := by
  by_cases h : 0 < a
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos (by omega) hy)

/-- A reflected comparison determines the sign of the coordinate product. Two factored
score differences certify a strict ratio interval and give a denominator bound when
the determinant is one. The factor identities are required for the compared rows themselves. -/
theorem coordinate_bound {ι : Type*} (rows : ι → Row) (opened : ι → Bool)
    (sign lower upper : Comparison opened) (x y z m l j k scale c d e f : ℤ)
    (hv : ∀ i, (rows i).valid (opened i)) (hm : z ^ 2 ≤ m)
    (hall : ∀ i, (rows i).pair (opened i) x y z m)
    (hcoef : 0 < l * j)
    (hsignOpen : rows sign.openRow = ⟨l, j, k, scale⟩)
    (hsignClosed : rows sign.closedRow = ⟨l, -j, k, scale⟩)
    (hd : 0 < d) (hf : 0 < f)
    (p q r s : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : 0 < r + s)
    (hlower : ∀ u v : ℤ, lower.gap rows u v = (p * u + q * v) * (d * v - c * u))
    (hupper : ∀ u v : ℤ, upper.gap rows u v = (r * u + s * v) * (e * u - f * v)) :
    0 < x * y ∧ c * |x| < d * |y| ∧ f * |y| < e * |x| ∧
      (d * e - c * f = 1 → d + f ≤ |x|) := by
  have hscale : 0 < scale := by
    have h := (hv sign.openRow).1
    simpa [hsignOpen] using h
  have hsign := sign.gap_pos rows hv hm hall
  have hl : l ≠ 0 := fun he => by simp [he] at hcoef
  have hls : 1 ≤ l ^ 2 := by have := sq_pos_of_ne_zero hl; omega
  have hN : 1 ≤ l ^ 2 + j ^ 2 + k ^ 2 := by
    linarith only [hls, sq_nonneg j, sq_nonneg k]
  have heq : sign.gap rows x y =
      (4 * (l ^ 2 + j ^ 2 + k ^ 2) * scale * (l * j)) * (x * y) := by
    rw [Comparison.gap, hsignOpen, hsignClosed]
    simp only [Row.denominator, Row.normSq, Row.planar, neg_sq, max_eq_right hN]
    ring
  rw [heq] at hsign
  have hfactor : 0 < 4 * (l ^ 2 + j ^ 2 + k ^ 2) * scale * (l * j) := by positivity
  have hxy := pos_of_mul_pos_right hsign hfactor.le
  have hx : 0 < |x| := abs_pos.mpr fun h => by simp [h] at hxy
  have hy : 0 < |y| := abs_pos.mpr fun h => by simp [h] at hxy
  have hlo := lower.gap_pos rows hv hm hall
  have hup := upper.gap_pos rows hv hm hall
  rw [← lower.gap_abs rows hxy, hlower] at hlo
  rw [← upper.gap_abs rows hxy, hupper] at hup
  have hlo' := pos_of_mul_pos_right hlo (positive_linear hp hq hpq hx hy).le
  have hup' := pos_of_mul_pos_right hup (positive_linear hr hs hrs hx hy).le
  refine ⟨hxy, sub_pos.mp hlo', sub_pos.mp hup', ?_⟩
  intro hdet
  have hleft : f * 1 ≤ f * (d * |y| - c * |x|) :=
    mul_le_mul_of_nonneg_left (by omega) hf.le
  have hright : d * 1 ≤ d * (e * |x| - f * |y|) :=
    mul_le_mul_of_nonneg_left (by omega) hd.le
  calc
    d + f ≤ f * (d * |y| - c * |x|) + d * (e * |x| - f * |y|) := by omega
    _ = |x| := by linear_combination |x| * hdet

end D5.S3.Arith.DiophantineApproximation.PairedSquareThreshold
