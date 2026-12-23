/- GID: D5/S3/Observer/Conditioning/IntensityRectangleMinimax
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/IntensityRectangleMinimax
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact minimax discrepancy of four sine-squared intensities is the product of the two half-gap sines. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.IntensityRectangleMinimax
open Real Set

/-- Difference and sum residues form the product of two endpoint pairs. -/
structure Rectangle where
  d : ℝ
  s : ℝ

abbrev View := Bool × Bool
abbrev Install := ℝ × ℝ
/-- Select zero or the other endpoint of one of the two phase intervals. -/
def endpoint (b : Bool) (s : ℝ) := if b then s else 0

def leftPhase (p : Rectangle) (v : View) := (endpoint v.1 p.d + endpoint v.2 p.s)/2
def rightPhase (p : Rectangle) (v : View) := (endpoint v.2 p.s - endpoint v.1 p.d)/2
def leftReading (p : Rectangle) (z : Install) (v : View) := sin (π*(z.1+leftPhase p v))^2
def rightReading (p : Rectangle) (z : Install) (v : View) := sin (π*(z.2+rightPhase p v))^2

/-- Largest of the four actual discrepancies of the two separately installed catalogues. -/
def worst (p : Rectangle) (z : Install) : ℝ :=
  let delta (i j : Bool) := |leftReading p z (i,j)-rightReading p z (i,j)|
  max (max (delta false false) (delta false true)) (max (delta true false) (delta true true))

def gap (p : Rectangle) := sin (π*p.d/2)*sin (π*p.s/2)
def midpoint (p : Rectangle) : Install := (-(p.d+p.s)/4,(p.d-p.s)/4)

private def single (x t : ℝ) := |sin (π*(x-t))|
private def width (s t : ℝ) := max (single 0 t) (single s t)

private theorem product_read (p : Rectangle) (z : Install) (b c : Bool) :
    |leftReading p z (b,c)-rightReading p z (b,c)| =
      single (endpoint b p.d) (z.2-z.1) * single (endpoint c p.s) (-z.2-z.1) := by
  let a := π*(z.1+leftPhase p (b,c))
  let e := π*(z.2+rightPhase p (b,c))
  have difference : sin (a-e)*sin (a+e)=sin a^2-sin e^2 := by
    calc
      _ = sin a^2*cos e^2-cos a^2*sin e^2 := by rw [sin_sub,sin_add];ring
      _ = _ := by linear_combination (sin a)^2*(sin_sq_add_cos_sq e)-(sin e)^2*(sin_sq_add_cos_sq a)
  change |sin a^2-sin e^2|=_
  rw [←difference,abs_mul]
  have h₁ : a-e=π*(endpoint b p.d-(z.2-z.1)) := by dsimp [a,e,leftPhase,rightPhase]; ring
  have h₂ : a+e=π*(endpoint c p.s-(-z.2-z.1)) := by dsimp [a,e,leftPhase,rightPhase]; ring
  rw [h₁,h₂];rfl

private theorem worst_eq (p : Rectangle) (z : Install) :
    worst p z = width p.d (z.2-z.1)*width p.s (-z.2-z.1) := by
  unfold worst width
  simp only [product_read,endpoint,Bool.false_eq_true,ite_false,ite_true]
  rw [max_mul_of_nonneg _ _ (le_trans (abs_nonneg _) (le_max_left _ _)),
    mul_max_of_nonneg _ _ (abs_nonneg _),mul_max_of_nonneg _ _ (abs_nonneg _)]

private theorem near (s : ℝ) (low : 0≤s) (high : s≤1/2) : 0 ≤ sin (π*s/2) := by
  apply sin_nonneg_of_mem_Icc
  exact ⟨by positivity,by nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr high),pi_pos]⟩

private theorem width_lower (s t : ℝ) (low : 0≤s) (high : s≤1/2) :
    sin (π*s/2) ≤ width s t := by
  let a := π*(0-t)
  let b := π*(s-t)
  have cp : 0≤cos (π*s) := cos_nonneg_of_mem_Icc
    ⟨by nlinarith only [mul_nonneg pi_pos.le low,pi_pos],
      by nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr high)]⟩
  have corr := mul_le_mul_of_nonneg_right (cos_le_one (a+b)) cp
  have sum : cos (2*a)+cos (2*b)=2*cos (a+b)*cos (π*s) := by
    rw [cos_add_cos,show (2*a+2*b)/2=a+b by ring,show (2*a-2*b)/2=-(π*s) by dsimp [a,b]; ring,cos_neg]
  have middle := cos_two_mul_eq_one_sub (π*s/2)
  rw [show 2*(π*s/2)=π*s by ring] at middle
  rw [cos_two_mul_eq_one_sub,cos_two_mul_eq_one_sub] at sum
  have avg : 2*sin (π*s/2)^2≤sin a^2+sin b^2 := by nlinarith only [corr,sum,middle]
  have ha : |sin a|≤width s t := le_max_left _ _
  have hb : |sin b|≤width s t := le_max_right _ _
  have wa : 0≤width s t := (abs_nonneg _).trans ha
  have qa := sq_le_sq₀ (abs_nonneg _) wa |>.mpr ha
  have qb := sq_le_sq₀ (abs_nonneg _) wa |>.mpr hb
  rw [sq_abs] at qa qb
  exact (sq_le_sq₀ (near s low high) wa).mp (by linarith)

private theorem width_mid (s : ℝ) (lo : 0≤s) (hi : s≤1/2) : width s (s/2)=sin (π*s/2) := by
  unfold width single
  rw [show π*(0-s/2)=-(π*s/2) by ring,show π*(s-s/2)=π*s/2 by ring,sin_neg,abs_neg,
    abs_of_nonneg (near s lo hi),max_self]

private theorem lower (p : Rectangle) (z : Install)
    (hd : p.d∈Icc (0:ℝ) (1/2)) (hs : p.s∈Icc (0:ℝ) (1/2)) : gap p ≤ worst p z := by
  rw [worst_eq]
  exact mul_le_mul (width_lower _ _ hd.1 hd.2) (width_lower _ _ hs.1 hs.2)
    (near _ hs.1 hs.2) ((near _ hd.1 hd.2).trans (width_lower _ _ hd.1 hd.2))

private theorem attained (p : Rectangle) (hd : p.d∈Icc (0:ℝ) (1/2))
    (hs : p.s∈Icc (0:ℝ) (1/2)) : worst p (midpoint p)=gap p := by
  rw [worst_eq,show (midpoint p).2-(midpoint p).1=p.d/2 by dsimp [midpoint];ring,
    show -(midpoint p).2-(midpoint p).1=p.s/2 by dsimp [midpoint];ring,
    width_mid _ hd.1 hd.2,width_mid _ hs.1 hs.2]
  rfl

/-- A common observed vector can be within η of both installed catalogues at all four views. -/
def compatible (p : Rectangle) (η : ℝ) : Prop := ∃ z : Install, ∃ data : View → ℝ, ∀ v,
  |data v-leftReading p z v|≤η ∧ |data v-rightReading p z v|≤η

private theorem all_le (p : Rectangle) (z : Install) (e : ℝ) :
    worst p z≤e ↔ ∀ v : View, |leftReading p z v-rightReading p z v|≤e := by
  unfold worst
  simp only [max_le_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩ ⟨i,j⟩
    cases i <;> cases j <;> assumption
  · intro h
    exact ⟨⟨h (false,false),h (false,true)⟩,h (true,false),h (true,true)⟩

private theorem tolerates (p : Rectangle) (η : ℝ)
    (hd : p.d∈Icc (0:ℝ) (1/2)) (hs : p.s∈Icc (0:ℝ) (1/2)) : compatible p η ↔ gap p≤2*η := by
  constructor
  · rintro ⟨z,data,close⟩
    apply (lower p z hd hs).trans
    apply (all_le p z _).mpr
    intro v
    obtain ⟨a,b⟩ := close v
    rw [abs_le] at a b ⊢
    constructor <;> linarith
  · intro enough
    let z := midpoint p
    have each := (all_le p z _).mp ((attained p hd hs).le.trans enough)
    refine ⟨z,fun v => (leftReading p z v+rightReading p z v)/2,?_⟩
    intro v
    obtain ⟨a,b⟩ := abs_le.mp (each v)
    constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The installed discrepancy at the specified rectangle and pair of offsets. -/
def reading (q : Rectangle × Install) := worst q.1 q.2

/-- The measured four-view discrepancy has an attained global minimum and determines the
closed additive-noise threshold for two independent observations of the same array. -/
def rectangleLaw (read : Rectangle × Install → ℝ) (p : Rectangle) : Prop :=
  (∀ z, gap p≤read (p,z)) ∧ read (p,midpoint p)=gap p ∧ ∀ η : ℝ, compatible p η ↔ read (p,midpoint p)≤2*η

/-- The sharp discrepancy between the two installed four-address catalogues is the product
of the two short-arc half-gap sines. Half that discrepancy is the exact per-side noise radius. -/
theorem rectangle_discrepancy_minimum (p : Rectangle) (hd : p.d∈Icc (0:ℝ) (1/2))
    (hs : p.s∈Icc (0:ℝ) (1/2)) : rectangleLaw reading p := by
  refine ⟨fun z => lower p z hd hs,attained p hd hs,?_⟩
  intro η
  change compatible p η ↔ worst p (midpoint p)≤2*η
  rw [attained p hd hs,tolerates p η hd hs]

end D5.S3.Observer.Conditioning.IntensityRectangleMinimax
