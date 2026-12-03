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

/-- In coordinates aligned with a directed chord, saturating its centered second harmonic
forces every positive-mass phase onto the two endpoints and fixes the total endpoint masses. -/
theorem nontangent_boundary_support {ι : Type*} [Fintype ι] (w d n : ι → ℝ)
    (x y a b p : ℝ) (nontangent : y ^ 2 < 1) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (longMean : ∑ i, w i * d i = 0)
    (transMean : ∑ i, w i * n i = 0)
    (unit : ∀ i, 0 < w i → (x + d i)^2 + (y + n i)^2 = 1)
    (params : prescribed x y 1 0 a b p) :
    (∑ i, w i * ((d i)^2 - (n i)^2)) ≤ 1 - (x^2 + y^2) ∧
    ((∑ i, w i * ((d i)^2 - (n i)^2)) = 1 - (x^2 + y^2) ↔
      (∀ i, 0 < w i → n i = 0 ∧ (d i = a ∨ d i = b)) ∧
      (∑ i, if d i = a then w i else 0) = p) := by
  classical
  have energy : (∑ i, w i * ((d i)^2 + (n i)^2)) = 1 - (x^2+y^2) := by
    calc
      _ = ∑ i, ((1-(x^2+y^2))*w i - 2*x*(w i*d i) - 2*y*(w i*n i)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases pos : 0 < w i
        · linear_combination w i * unit i pos
        · simp [le_antisymm (le_of_not_gt pos) (hw i)]
      _ = _ := by simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, total, longMean,
                            transMean, mul_zero, sub_zero, mul_one]
  have defect : (∑ i, w i*((d i)^2+(n i)^2)) - (∑ i, w i*((d i)^2-(n i)^2)) =
      2 * ∑ i, w i*(n i)^2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [energy] at defect
  have nonnegative : 0 ≤ ∑ i, w i*(n i)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg (n i)))
  refine ⟨by linarith, ?_⟩
  have criterion : (∑ i, w i*((d i)^2-(n i)^2)) = 1-(x^2+y^2) ↔
      ∀ i, 0<w i → n i=0 := by
    constructor
    · intro top i pos
      have sum0 : ∑ i, w i*(n i)^2=0 := by linarith
      have zeros := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw j) (sq_nonneg (n j)))).mp sum0 i (Finset.mem_univ i)
      exact (pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp zeros).resolve_left pos.ne')
    · intro support
      have zeros (i : ι) : w i*(n i)^2=0 := by
        by_cases pos : 0<w i
        · simp [support i pos]
        · simp [le_antisymm (le_of_not_gt pos) (hw i)]
      simp only [zeros,Finset.sum_const_zero,mul_zero] at defect
      linarith
  have coordinate : halfSpan x y 1 0 = Real.sqrt (1-y^2) := by
    unfold halfSpan
    congr 1
    ring
  have hpos : 0 < Real.sqrt (1-y^2) := Real.sqrt_pos.2 (by linarith)
  have hsquare := Real.sq_sqrt (by linarith : 0 ≤ 1-y^2)
  have roots := params
  rcases roots with ⟨offA,offB,weight⟩
  simp only [coordinate, mul_one,mul_zero,add_zero] at offA offB
  have order : a < b := by linarith
  have distinct : b ≠ a := order.ne'
  have balance : p*a+(1-p)*b=0 := by
    have product := (eq_div_iff (sub_ne_zero.mpr distinct)).mp weight
    linarith
  have ends : onCircle x y 1 0 a ∧ onCircle x y 1 0 b := by
    by_cases inside : x^2+y^2<1
    · obtain ⟨_,_,_,_,left,right,_⟩ :=
        (chord_law_iff x y 1 0 inside (by norm_num) a b p).1.mpr params
      exact ⟨left,right⟩
    · unfold onCircle
      rw [offA,offB]
      constructor <;> nlinarith only [hsquare]
  obtain ⟨left,right⟩ := ends
  simp only [onCircle,mul_one,mul_zero,add_zero] at left right
  have pair : (b-a)*(b+a+2*x)=0 := by linear_combination right-left
  have sumRoots := (mul_eq_zero.mp pair).resolve_left (sub_ne_zero.mpr distinct)
  constructor
  · intro top
    have normal := criterion.mp top
    have supported (i : ι) (pos : 0<w i) : d i = a ∨ d i = b := by
      have cir := unit i pos
      rw [normal i pos,add_zero] at cir
      have prod : (d i-a)*(d i-b)=0 := by
        linear_combination cir-left-(d i-a)*sumRoots
      simpa only [sub_eq_zero] using mul_eq_zero.mp prod
    refine ⟨fun i pos => ⟨normal i pos,supported i pos⟩,?_⟩
    let W (i : ι) := if d i=a then w i else 0
    have split : ∀ i, w i*d i=a*W i+b*(w i-W i) := by
      intro i
      by_cases pos : 0<w i
      · rcases supported i pos with hi|hi
        · simp [W,hi,mul_comm]
        · simp [W,hi,distinct,mul_comm]
      · simp [W,le_antisymm (le_of_not_gt pos) (hw i)]
    have mean : 0=a*(∑ i, W i)+b*(1-∑ i, W i) := by
      rw [← longMean]
      simp only [split,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,total]
    change (∑ i, W i)=p
    have product : ((∑ i, W i)-p)*(b-a)=0 := by linear_combination mean + balance
    exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr distinct))
  · rintro ⟨support,_⟩
    exact criterion.mpr (fun i pos => (support i pos).1)

/-- In coordinates aligned with a directed chord, saturating its centered second harmonic
forces every positive-mass phase onto the two endpoints and fixes the total endpoint masses. -/
theorem boundary_support {ι : Type*} [Fintype ι] (w d n : ι → ℝ)
    (x y a b p : ℝ) (inside : x ^ 2 + y ^ 2 < 1) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (longMean : ∑ i, w i * d i = 0)
    (transMean : ∑ i, w i * n i = 0)
    (unit : ∀ i, 0 < w i → (x + d i)^2 + (y + n i)^2 = 1)
    (params : prescribed x y 1 0 a b p) :
    (∑ i, w i * ((d i)^2 - (n i)^2)) = 1 - (x^2 + y^2) ↔
      (∀ i, 0 < w i → n i = 0 ∧ (d i = a ∨ d i = b)) ∧
      (∑ i, if d i = a then w i else 0) = p := by
  exact (nontangent_boundary_support w d n x y a b p (by nlinarith [sq_nonneg x])
    hw total longMean transMean unit params).2

end D5.S3.Observer.Conditioning.PhaseChordReconstruction
