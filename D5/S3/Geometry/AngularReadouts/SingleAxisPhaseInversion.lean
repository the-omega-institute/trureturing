/- GID: D5/S3/Geometry/AngularReadouts/SingleAxisPhaseInversion
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SingleAxisPhaseInversion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three reference and two transported scalar readings classify all compatible detector and planar rotation parameters. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace D5.S3.Geometry.AngularReadouts.SingleAxisPhaseInversion

@[ext] structure Rotation where
  c : ℝ
  s : ℝ
  unit : c^2+s^2=1

@[ext] structure Detector where
  bias : ℝ
  a : ℝ
  b : ℝ

@[ext] structure Readings where
  pos : ℝ
  neg : ℝ
  refTurn : ℝ
  out : ℝ
  outTurn : ℝ

def expose (d : Detector) (q : Rotation) : Readings :=
  ⟨d.bias+d.a,d.bias-d.a,d.bias+d.b,
   d.bias+d.a*q.c+d.b*q.s,d.bias+d.b*q.c-d.a*q.s⟩

def calibrate (r : Readings) : Detector :=
  ⟨(r.pos+r.neg)/2,(r.pos-r.neg)/2,r.refTurn-(r.pos+r.neg)/2⟩

def centered (r : Readings) : ℝ × ℝ :=
  (r.out-(calibrate r).bias,r.outTurn-(calibrate r).bias)

def gainSq (r : Readings) : ℝ := (calibrate r).a^2+(calibrate r).b^2
def outputSq (r : Readings) : ℝ := (centered r).1^2+(centered r).2^2

def recovered (r : Readings) : ℝ × ℝ :=
  (((calibrate r).a*(centered r).1+(calibrate r).b*(centered r).2)/gainSq r,
    ((calibrate r).b*(centered r).1-(calibrate r).a*(centered r).2)/gainSq r)

def prediction (r : Readings) (q : Rotation) : ℝ × ℝ :=
  ((expose (calibrate r) q).out,(expose (calibrate r) q).outTurn)

def Fits (r : Readings) (q : Rotation) : Prop := ∃ d, expose d q=r

private theorem calibrated (d : Detector) (q : Rotation) : calibrate (expose d q)=d := by
  ext <;> dsimp [calibrate,expose] <;> ring

private theorem fit_predict (r : Readings) (q : Rotation) :
    Fits r q ↔ prediction r q=(r.out,r.outTurn) := by
  constructor
  · rintro ⟨d,rfl⟩
    simp [prediction,calibrated]
  · intro p
    refine ⟨calibrate r,?_⟩
    ext
    · dsimp [expose,calibrate]; ring
    · dsimp [expose,calibrate]; ring
    · dsimp [expose,calibrate]; ring
    · exact congrArg Prod.fst p
    · exact congrArg Prod.snd p

private theorem equations (r : Readings) (q : Rotation) :
    Fits r q ↔ (calibrate r).a*q.c+(calibrate r).b*q.s=(centered r).1 ∧
      (calibrate r).b*q.c-(calibrate r).a*q.s=(centered r).2 := by
  rw [fit_predict,Prod.mk.injEq]
  dsimp [prediction,expose,centered]
  constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith

private theorem consistent {r : Readings} {q : Rotation} (f : Fits r q) : outputSq r=gainSq r := by
  obtain ⟨h,j⟩ := (equations r q).mp f
  unfold outputSq gainSq
  rw [← h,← j]
  calc
    _ = ((calibrate r).a^2+(calibrate r).b^2)*(q.c^2+q.s^2) := by ring
    _ = _ := by rw [q.unit,mul_one]

private theorem invert (r : Readings) (q : Rotation) (hg : gainSq r≠0) :
    Fits r q ↔ (q.c,q.s)=recovered r := by
  rw [equations]
  simp only [recovered,Prod.mk.injEq]
  constructor
  · rintro ⟨h,j⟩
    rw [← h,← j]
    constructor <;> field_simp [hg] <;> unfold gainSq <;> ring
  · rintro ⟨h,j⟩
    rw [h,j]
    constructor <;> field_simp [hg] <;> unfold gainSq <;> ring

private theorem gain_zero (r : Readings) :
    gainSq r=0 ↔ (calibrate r).a=0 ∧ (calibrate r).b=0 := by
  unfold gainSq
  constructor
  · intro h; constructor <;> nlinarith [sq_nonneg (calibrate r).a,sq_nonneg (calibrate r).b]
  · rintro ⟨a,b⟩; rw [a,b]; norm_num

private theorem zero_fit (r : Readings) (q : Rotation) (hg : gainSq r=0) :
    Fits r q ↔ outputSq r=0 := by
  obtain ⟨a,b⟩ := (gain_zero r).mp hg
  rw [equations,a,b]
  simp only [zero_mul,add_zero,sub_zero]
  unfold outputSq
  constructor
  · rintro ⟨x,y⟩; rw [← x,← y]; norm_num
  · intro h; constructor <;> nlinarith [sq_nonneg (centered r).1,sq_nonneg (centered r).2]

def identity : Rotation := ⟨1,0,by norm_num⟩
def halfTurn : Rotation := ⟨-1,0,by norm_num⟩

private theorem unique_fit (r : Readings) (hg : gainSq r≠0) (hn : outputSq r=gainSq r) :
    ∃! q, Fits r q := by
  let q : Rotation := ⟨(recovered r).1,(recovered r).2,by
    dsimp [recovered]
    field_simp [hg]
    calc
      _ = gainSq r * outputSq r := by unfold gainSq outputSq; ring
      _ = _ := by rw [hn]; ring⟩
  exact ⟨q,(invert r q hg).mpr rfl,fun y h => by
    have eq := (invert r y hg).mp h
    exact Rotation.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq)⟩

private theorem all_fit (r : Readings) : (∀ q, Fits r q) ↔ gainSq r=0 ∧ outputSq r=0 := by
  constructor
  · intro all
    have plus := (equations r identity).mp (all _)
    have minus := (equations r halfTurn).mp (all _)
    dsimp [identity,halfTurn] at plus minus
    have z : gainSq r=0 := (gain_zero r).mpr ⟨by linarith [plus.1,minus.1],by linarith [plus.2,minus.2]⟩
    exact ⟨z,(consistent (all identity)).trans z⟩
  · rintro ⟨g,n⟩ q; exact (zero_fit r q g).mpr n

def Classification (r : Readings) (q : Rotation) (p : ℝ × ℝ) : Prop :=
  p = prediction r q ∧ (Fits r q ↔ p=(r.out,r.outTurn)) ∧
  (∀ d, expose d q=r → d=calibrate r) ∧
  (gainSq r≠0 → (Fits r q ↔ (q.c,q.s)=recovered r)) ∧
  ((∃ q', Fits r q') ↔ outputSq r=gainSq r) ∧
  ((∃! q', Fits r q') ↔ gainSq r≠0 ∧ outputSq r=gainSq r) ∧
  ((∀ q', Fits r q') ↔ gainSq r=0 ∧ outputSq r=0)

/-- For arbitrary five real exposures on this fixed single-axis design, classify the entire
inverse image of the unknown affine detector and oriented planar rotation. -/
theorem five_exposure_inverse (r : Readings) (q : Rotation) : Classification r q (prediction r q) := by
  refine ⟨rfl,fit_predict r q,?_,invert r q,?_,?_,all_fit r⟩
  · rintro d rfl; exact (calibrated d q).symm
  · constructor
    · rintro ⟨y,f⟩; exact consistent f
    · intro hn
      by_cases hg : gainSq r=0
      · exact ⟨identity,(zero_fit r identity hg).mpr (hn.trans hg)⟩
      · exact (unique_fit r hg hn).exists
  · constructor
    · rintro ⟨y,f,only⟩
      have hn := consistent f
      refine ⟨?_,hn⟩
      intro z
      have all := (all_fit r).mpr ⟨z,hn.trans z⟩
      have h := (only identity (all _)).trans (only halfTurn (all _)).symm
      have v := congrArg Rotation.c h
      norm_num [identity,halfTurn] at v
    · rintro ⟨hg,hn⟩; exact unique_fit r hg hn

end D5.S3.Geometry.AngularReadouts.SingleAxisPhaseInversion
