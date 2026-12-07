/- GID: D5/S3/Observer/Conditioning/TwoSignPhaseArc
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/TwoSignPhaseArc
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two calibrated quadratures determine the sharp attainable interval of the worst paired-angle two-sign error. -/
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.TwoSignPhaseArc

/-- Total variation of the four signed address differences when the first marginal agrees. -/
def addressTV (a b : ℝ) := (|a+b|+|a-b|)/4

def magnitude (a b : ℝ) := max |a| |b|

/-- The larger of the two errors at opposite phase increments, in twice-TV units. -/
def paired (c s a b x y : ℝ) :=
  max (magnitude (c*a+s*x) (c*b+s*y)) (magnitude (c*a-s*x) (c*b-s*y))

private lemma abs_pair (a b : ℝ) : max |a+b| |a-b| = |a|+|b| := by
  simp only [abs_eq_max_neg]
  grind

private lemma address (a b : ℝ) : addressTV a b=magnitude a b/2 := by
  have h := abs_pair (a+b) (a-b)
  have h1 : a+b+(a-b)=2*a := by ring
  have h2 : a+b-(a-b)=2*b := by ring
  rw [h1,h2,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
  unfold addressTV magnitude
  rcases le_total |a| |b| with l|l
  · rw [max_eq_right l]
    rw [max_eq_right (by linarith : 2*|a|≤2*|b|)] at h
    linarith
  · rw [max_eq_left l]
    rw [max_eq_left (by linarith : 2*|b|≤2*|a|)] at h
    linarith

private lemma paired_formula (c s a b x y : ℝ) : paired c s a b x y =
    max (|c| * |a|+|s| * |x|) (|c| * |b|+|s| * |y|) := by
  unfold paired magnitude
  have reorder (p q r t : ℝ) : max (max p q) (max r t)=max (max p r) (max q t) := by
    grind
  rw [reorder, abs_pair, abs_pair]
  simp only [abs_mul]

/-- The full interval is attained over all signed calibration errors with the prescribed
two quadrature magnitudes. Opposite phase angles are tested on the same calibration. -/
theorem minimax_arc (c s a b x y U V M : ℝ) (hU : 0≤U) (hV : 0≤V) :
    addressTV a b=magnitude a b/2 ∧
    paired c s a b x y=max (|c| * |a|+|s| * |x|) (|c| * |b|+|s| * |y|) ∧
    ((∃ i j k l, magnitude i j=U ∧ magnitude k l=V ∧ paired c s i j k l=M) ↔
      max (|c| * U) (|s| * V) ≤ M ∧ M ≤ |c| * U+|s| * V) := by
  refine ⟨address a b, paired_formula c s a b x y, ?_⟩
  constructor
  · rintro ⟨i,j,k,l,rfl,rfl,rfl⟩
    rw [paired_formula]
    unfold magnitude
    have ci := mul_nonneg (abs_nonneg c) (abs_nonneg i)
    have cj := mul_nonneg (abs_nonneg c) (abs_nonneg j)
    have sk := mul_nonneg (abs_nonneg s) (abs_nonneg k)
    have sl := mul_nonneg (abs_nonneg s) (abs_nonneg l)
    rw [mul_max_of_nonneg _ _ (abs_nonneg c), mul_max_of_nonneg _ _ (abs_nonneg s)]
    constructor
    · refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
      · exact (le_add_of_nonneg_right sk).trans (le_max_left _ _)
      · exact (le_add_of_nonneg_right sl).trans (le_max_right _ _)
      · exact (le_add_of_nonneg_left ci).trans (le_max_left _ _)
      · exact (le_add_of_nonneg_left cj).trans (le_max_right _ _)
    · exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_le_add (le_max_right _ _) (le_max_right _ _))
  · rintro ⟨lower,upper⟩
    have lo := (le_max_left (|c| * U) (|s| * V)).trans lower
    have other := (le_max_right (|c| * U) (|s| * V)).trans lower
    by_cases zero : s=0
    · subst s
      simp only [abs_zero,zero_mul,add_zero] at lo upper ⊢
      exact ⟨U,0,0,V,by simp [magnitude,abs_of_nonneg hU,hU],
        by simp [magnitude,abs_of_nonneg hV,hV],by
          rw [paired_formula]
          simp [abs_of_nonneg hU, le_antisymm lo upper,
            (mul_nonneg (abs_nonneg c) hU).trans lo]⟩
    · have pos := abs_pos.mpr zero
      let weight := (M-|c| * U)/|s|
      have wn : 0≤weight := div_nonneg (sub_nonneg.mpr lo) pos.le
      have wv : weight≤V := (div_le_iff₀ pos).mpr (by linarith)
      have effect : |s| * weight=M-|c| * U := by dsimp [weight]; field_simp
      refine ⟨U,0,weight,V,by simp [magnitude,abs_of_nonneg hU,hU],
        by simp [magnitude,abs_of_nonneg wn,abs_of_nonneg hV,wv],?_⟩
      rw [paired_formula, abs_zero, mul_zero, zero_add, abs_of_nonneg hU, abs_of_nonneg hV,
        abs_of_nonneg wn, effect, add_sub_cancel, max_eq_left other]

end D5.S3.Observer.Conditioning.TwoSignPhaseArc
