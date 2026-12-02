/- GID: D5/S3/Geometry/ProjectionRange/EqualShareContinuation
   generality: G
   mirror-B: D5/B/S3/Geometry/ProjectionRange/EqualShareContinuation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The largest discrepancy after equal initial shares reaches one at a line tilt of forty-five degrees. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace D5.S3.Geometry.ProjectionRange.EqualShareContinuation

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Pointer := {x : Space // ‖x‖ = 1}

/-- Cosine and sine of the angle in [0, π/2] between two unoriented memory lines, including coincident lines. -/
structure Tilt where
  c : ℝ
  s : ℝ
  hc : 0 ≤ c
  hs : 0 ≤ s
  circle : c^2+s^2=1

def first (x : Pointer) : ℝ := (x.val 0)^2
def finalShare (t : Tilt) (x : Pointer) : ℝ := (t.c*x.val 0+t.s*x.val 1)^2

structure EqualPair where
  left : Pointer
  right : Pointer
  matched : first left = first right

def gap (t : Tilt) (p : EqualPair) : ℝ := |finalShare t p.left-finalShare t p.right|

def peak (t : Tilt) : ℝ := if t.s ≤ t.c then 2*t.c*t.s else 1

private theorem norm_formula (x : Space) : ‖x‖^2=(x 0)^2+(x 1)^2+(x 2)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]

private def pointer (a b d : ℝ) (h : a^2+b^2+d^2=1) : Pointer :=
  ⟨WithLp.toLp 2 ![a,b,d], by
    have q := norm_formula (WithLp.toLp 2 ![a,b,d])
    change ‖(WithLp.toLp 2 ![a,b,d] : Space)‖^2=a^2+b^2+d^2 at q
    nlinarith [norm_nonneg (WithLp.toLp 2 ![a,b,d] : Space)]⟩

def upright : Tilt := ⟨1,0,by norm_num,by norm_num,by norm_num⟩

def lineNormal (t : Tilt) : Pointer := pointer t.c t.s 0 (by nlinarith only [t.circle])

def projectedShare (t : Tilt) (x : Pointer) : ℝ :=
  ‖(ℝ ∙ (lineNormal t).val).starProjection x.val‖^2

private theorem projection_formula (t : Tilt) (x : Pointer) :
    projectedShare t x = finalShare t x := by
  rw [projectedShare,Submodule.starProjection_unit_singleton ℝ (lineNormal t).property,
    norm_smul, (lineNormal t).property, mul_one, Real.norm_eq_abs, sq_abs,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, lineNormal, pointer, finalShare, mul_comm]

private theorem unit (x : Pointer) : (x.val 0)^2+(x.val 1)^2+(x.val 2)^2=1 := by
  simpa [x.property] using (norm_formula x.val).symm

private theorem share_bounds (t : Tilt) (x : Pointer) : 0 ≤ finalShare t x ∧ finalShare t x ≤ 1 := by
  constructor
  · exact sq_nonneg _
  · have id : (t.c*x.val 0+t.s*x.val 1)^2+(t.s*x.val 0-t.c*x.val 1)^2
        = (t.c^2+t.s^2)*((x.val 0)^2+(x.val 1)^2) := by ring
    rw [t.circle,one_mul] at id
    unfold finalShare
    nlinarith [unit x, sq_nonneg (x.val 2), sq_nonneg (t.s*x.val 0-t.c*x.val 1)]

private theorem tilted_bounds (t : Tilt) (h : t.s ≤ t.c) (x : Pointer) :
    t.s^2-t.c*t.s ≤ finalShare t x-(t.c^2-t.s^2)*first x ∧
    finalShare t x-(t.c^2-t.s^2)*first x ≤ t.s^2+t.c*t.s := by
  have cs := mul_nonneg t.hc t.hs
  have l := mul_nonneg (sub_nonneg.mpr h) t.hs
  unfold finalShare first
  constructor
  · nlinarith only [mul_nonneg cs (sq_nonneg (x.val 0+x.val 1)),
      mul_nonneg l (sq_nonneg (x.val 2)),
      congrArg (fun z : ℝ => (t.s^2-t.c*t.s)*z) (unit x)]
  · nlinarith only [mul_nonneg cs (sq_nonneg (x.val 0-x.val 1)),
      mul_nonneg (add_nonneg (sq_nonneg t.s) cs) (sq_nonneg (x.val 2)),
      congrArg (fun z : ℝ => (t.s^2+t.c*t.s)*z) (unit x)]

private theorem bound (t : Tilt) (p : EqualPair) : gap t p ≤ peak t := by
  unfold gap peak
  split_ifs with h
  · have x:=tilted_bounds t h p.left
    have y:=tilted_bounds t h p.right
    rw [p.matched] at x
    exact abs_le.mpr ⟨by linarith [x.1,y.2],by linarith [x.2,y.1]⟩
  · obtain ⟨a,b⟩:=share_bounds t p.left
    obtain ⟨d,e⟩:=share_bounds t p.right
    exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem attain (t : Tilt) : ∃ p : EqualPair, gap t p=peak t := by
  by_cases h : t.s ≤ t.c
  · let k := Real.sqrt (1/2:ℝ)
    have hk : k^2=1/2 := Real.sq_sqrt (by norm_num)
    let x := pointer k k 0 (by nlinarith)
    let y := pointer k (-k) 0 (by nlinarith)
    refine ⟨⟨x,y,rfl⟩,?_⟩
    change |(t.c*k+t.s*k)^2-(t.c*k+t.s*(-k))^2|=peak t
    have eq : (t.c*k+t.s*k)^2-(t.c*k+t.s*(-k))^2=(4*t.c*t.s)*k^2 := by ring
    rw [eq,hk]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) t.hc) t.hs) (by norm_num))]
    simp only [peak,ite_eq_left h]
    ring
  · have hs : 0<t.s := lt_of_le_of_lt t.hc (lt_of_not_ge h)
    have hc := t.circle
    have d := mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))) (add_nonneg t.hs t.hc)
    let k := Real.sqrt (t.s^2-t.c^2)
    have hk : k^2=t.s^2-t.c^2 := Real.sq_sqrt (by nlinarith only [d])
    let x := pointer t.c t.s 0 (by nlinarith)
    have hy : t.c^2+(-t.c^2/t.s)^2+(k/t.s)^2=1 := by
      field_simp [hs.ne']
      nlinarith only [hk,congrArg (fun z : ℝ => t.c^2*z) hc]
    let y := pointer t.c (-t.c^2/t.s) (k/t.s) hy
    refine ⟨⟨x,y,rfl⟩,?_⟩
    change |(t.c*t.c+t.s*t.s)^2-(t.c*t.c+t.s*(-t.c^2/t.s))^2|=peak t
    have eq : t.c*t.c+t.s*(-t.c^2/t.s)=0 := by field_simp; ring
    rw [eq,show t.c*t.c+t.s*t.s=1 by nlinarith only [hc]]
    simp [peak,h]

/-- For the supplied tilt of the pulled-back final line, the projection gap has an attained maximum.
The maximum vanishes exactly for coincident memory lines. -/
def Separation (t : Tilt) (p : EqualPair) (value : ℝ) : Prop :=
  value=gap t p ∧ value≤peak t ∧ (∃ q : EqualPair, gap t q=peak t) ∧
    ((∀ q : EqualPair, gap t q=0) ↔ t.s=0) ∧
    (∀ x : Pointer, projectedShare upright x=first x ∧ projectedShare t x=finalShare t x)

theorem equal_share_gap (t : Tilt) (p : EqualPair) : Separation t p (gap t p) := by
  refine ⟨rfl,bound t p,attain t,?_,?_⟩
  swap
  · intro x
    exact ⟨(projection_formula upright x).trans (by simp [finalShare,upright,first]),
      projection_formula t x⟩
  constructor
  · intro all
    obtain ⟨q,hq⟩:=attain t
    rw [all q] at hq
    by_cases h : t.s ≤ t.c
    · simp [peak,h] at hq
      rcases hq with z|z
      · linarith [t.hs]
      · exact z
    · simp [peak,h] at hq
  · intro hs q
    have b:=bound t q
    have z : peak t=0 := by simp [peak,hs,t.hc]
    rw [z] at b
    exact le_antisymm b (abs_nonneg _)

end D5.S3.Geometry.ProjectionRange.EqualShareContinuation
