/- GID: D5/S3/Observer/Conditioning/PhaseChordReconstruction
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/PhaseChordReconstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reconstruct the ordered endpoints and masses of a two-point circle law from an interior mean and its chord direction, and compute its displacement variance. -/
import Mathlib.Tactic

noncomputable section

namespace D5.S3.Observer.Conditioning.PhaseChordReconstruction

/-- The point at signed displacement t from (x,y) along (c,s) lies on the unit circle. -/
def onCircle (x y c s t : ℝ) : Prop := (x + t * c) ^ 2 + (y + t * s) ^ 2 = 1

def halfSpan (x y c s : ℝ) : ℝ := Real.sqrt ((x * c + y * s) ^ 2 + (1 - (x ^ 2 + y ^ 2)))

/-- The quadratic roots and barycentric mass specify the chord law. -/
def prescribed (x y c s a b p : ℝ) : Prop :=
  a = -(x * c + y * s) - halfSpan x y c s ∧
  b = -(x * c + y * s) + halfSpan x y c s ∧ p = b / (b - a)

/-- The negative and positive offsets and the probability of the negative endpoint are unique.
Their variance is the radial deficit of the mean, independently of the chosen unit direction. -/
theorem chord_law_iff (x y c s : ℝ) (inside : x ^ 2 + y ^ 2 < 1)
    (unit : c ^ 2 + s ^ 2 = 1) (a b p : ℝ) :
    ((a < 0 ∧ 0 < b ∧ 0 < p ∧ p < 1 ∧ onCircle x y c s a ∧ onCircle x y c s b ∧
      p * a + (1 - p) * b = 0) ↔ prescribed x y c s a b p) ∧
    (prescribed x y c s a b p → p * a ^ 2 + (1 - p) * b ^ 2 = 1 - (x ^ 2 + y ^ 2)) := by
  let k := x * c + y * s
  let h := halfSpan x y c s
  have hk : h ^ 2 = k ^ 2 + (1 - (x ^ 2 + y ^ 2)) :=
    Real.sq_sqrt (by nlinarith [sq_nonneg k])
  have hn : 0 ≤ h := Real.sqrt_nonneg _
  have two : -k - h < 0 ∧ 0 < -k + h := by
    have hsq : k ^ 2 < h ^ 2 := by linarith
    have ab : |k| < h := by simpa [abs_of_nonneg hn] using (sq_lt_sq.mp hsq)
    have bounds := abs_lt.mp ab
    constructor <;> linarith
  have intersect (t : ℝ) : onCircle x y c s t ↔ t = -k - h ∨ t = -k + h := by
    have identity : (x + t * c) ^ 2 + (y + t * s) ^ 2 - 1 =
        (t - (-k - h)) * (t - (-k + h)) := by
      linear_combination (t ^ 2) * unit + hk
    change (x + t * c) ^ 2 + (y + t * s) ^ 2 = 1 ↔ _
    rw [← sub_eq_zero, identity, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have law : (a < 0 ∧ 0 < b ∧ 0 < p ∧ p < 1 ∧ onCircle x y c s a ∧ onCircle x y c s b ∧
      p * a + (1 - p) * b = 0) ↔ prescribed x y c s a b p := by
    constructor
    · rintro ⟨ha, hb, _, _, ca, cb, balance⟩
      have left : a = -k - h := (intersect a).mp ca |>.resolve_right (by linarith [two.2])
      have right : b = -k + h := (intersect b).mp cb |>.resolve_left (by linarith [two.1])
      have weight : p = b / (b - a) := (eq_div_iff (by linarith)).mpr (by linarith)
      exact ⟨left, right, weight⟩
    · rintro ⟨left, right, weight⟩
      change a = -k - h at left
      change b = -k + h at right
      have ha : a < 0 := left.trans_lt two.1
      have hb : 0 < b := two.2.trans_eq right.symm
      have den : 0 < b - a := by linarith
      refine ⟨ha, hb, weight ▸ div_pos hb den, weight ▸ (div_lt_one den).mpr (by linarith),
        (intersect a).mpr (Or.inl left), (intersect b).mpr (Or.inr right), ?_⟩
      linarith [(eq_div_iff den.ne').mp weight]
  refine ⟨law, ?_⟩
  intro data
  obtain ⟨_, _, _, _, _, _, balance⟩ := law.mpr data
  rcases data with ⟨left, right, weight⟩
  change a = -k - h at left
  change b = -k + h at right
  have product : a * b = x ^ 2 + y ^ 2 - 1 := by
    rw [left, right]
    nlinarith only [hk]
  linear_combination (a + b) * balance - product

end D5.S3.Observer.Conditioning.PhaseChordReconstruction
