/- GID: D5/S3/Geometry/UnitQuaternions/PairedApertureElimination
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PairedApertureElimination
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three fixed bilateral Hamilton apertures recover the transverse cross term off balance, and a signed fourth aperture resolves the balanced swap when the squared real coordinate exceeds the squared first imaginary coordinate. -/
import D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
import Mathlib.Tactic

namespace D5.S3.Geometry.UnitQuaternions.PairedApertureElimination
open D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment (Gate unit sign)
open scoped Quaternion
noncomputable section

abbrev Spin := ℍ[ℝ]
def exposure (g : Gate) (q : Spin) := ((unit g.1*q*star (unit g.2)).re)^2
def side : Gate := ((false,false,false),(true,true,false))
def plus : Gate := ((false,false,true),(false,true,true))
def minus : Gate := ((false,false,true),(true,false,true))
def fourth (pos : Bool) : Gate :=
  if pos then ((false,false,false),(false,true,false)) else ((false,false,false),(true,true,true))

def axial (q : Spin) := q.re^2+q.imI^2
def transverse (q : Spin) := q.imJ^2+q.imK^2
def h (q : Spin) := 2*q.re*q.imI
def y (q : Spin) := 2*q.imJ*q.imK
abbrev Data := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
def records (q : Spin) : Data := (q.re^2,q.imI^2,transverse q,exposure side q,exposure plus q,exposure minus q)
def contrast (q : Spin) := exposure plus q-exposure minus q
def adaptive (q : Spin) := exposure (fourth (decide (0≤contrast q))) q

private theorem readings (q : Spin) :
    exposure side q=q.imJ^2 ∧ exposure plus q=(q.re+q.imI+(q.imJ+q.imK))^2/4 ∧
    exposure minus q=(q.re+q.imI-(q.imJ+q.imK))^2/4 ∧
    exposure (fourth true) q=(q.re-q.imI+(q.imJ+q.imK))^2/4 ∧
    exposure (fourth false) q=(q.re-q.imI-(q.imJ+q.imK))^2/4 := by
  simp [exposure,side,plus,minus,fourth,unit,sign]
  ring_nf; simp

private theorem contrast_eq (q : Spin) : contrast q=(q.re+q.imI)*(q.imJ+q.imK) := by
  rw [contrast,(readings q).2.1,(readings q).2.2.1]
  ring

/-- Eliminate the two unknown pair products using only the recorded squared apertures. -/
def eliminate (K S a b u plusRead minusRead : ℝ) :=
  let z := 2*(plusRead+minusRead)-(K+S)
  let hy := (z^2-4*a*b-4*u*(S-u))/2
  ((plusRead-minusRead)^2-K*S-S*z-hy)/(K-S)

private lemma condFourth (q : Spin) (lift : q.imI^2<q.re^2) (ex : y q = -h q)
    (bal : axial q=transverse q) : adaptive q=transverse q+y q := by
  have orient : 0 < (q.re+q.imI)*(q.re-q.imI) := by nlinarith
  have square : (q.imJ+q.imK)^2=(q.re-q.imI)^2 := by
    unfold y h at ex; unfold axial transverse at bal; nlinarith
  by_cases non : 0≤contrast q
  · have agree : q.imJ+q.imK=q.re-q.imI := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with e|e
      · exact e
      · rw [contrast_eq,e] at non; nlinarith
    simp only [adaptive,non,decide_true,(readings q).2.2.2.1]
    rw [←agree]; unfold transverse y; ring
  · have agree : -(q.imJ+q.imK)=q.re-q.imI := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with e|e
      · rw [contrast_eq,e] at non; linarith
      · linarith
    simp only [adaptive,non,decide_false,(readings q).2.2.2.2]
    rw [←agree]; unfold transverse y; ring

private lemma data_equal {q p : Spin} (same : records q=records p) :
    axial q=axial p ∧ transverse q=transverse p ∧ h q^2=h p^2 ∧ y q^2=y p^2 ∧
    h q+y q=h p+y p ∧ contrast q=contrast p := by
  simp only [records,Prod.mk.injEq,(readings q).1,(readings p).1] at same
  obtain ⟨a,b,s,j,plusEq,minusEq⟩ := same
  refine ⟨by simp [axial,a,b],s,?_,?_,?_,by simp [contrast,plusEq,minusEq]⟩
  · simp only [h,mul_pow,a,b]
  · have k : q.imK^2=p.imK^2 := by unfold transverse at s; linarith
    simp only [y,mul_pow,j,k]
  · rw [(readings q).2.1,(readings p).2.1] at plusEq
    rw [(readings q).2.2.1,(readings p).2.2.1] at minusEq
    unfold transverse at s; unfold h y
    nlinarith only [a,b,s,plusEq,minusEq]

/-- Measure the true pair product away from balance. On the balanced locus, equal
records either agree on both products or interchange them, and the fourth gate resolves the ambiguity when the squared real coordinate exceeds the squared first imaginary coordinate. -/
theorem cross_recovery (q : Spin) :
    (axial q≠transverse q → eliminate (axial q) (transverse q) (q.re^2) (q.imI^2)
      (exposure side q) (exposure plus q) (exposure minus q)=y q) ∧
    ∀ p : Spin, records q=records p →
      ((h q=h p ∧ y q=y p) ∨ (h q=y p ∧ y q=h p)) ∧
      (q.imI^2<q.re^2 → adaptive q=adaptive p → y q=y p) := by
  constructor
  · intro unequal
    rw [(readings q).1,(readings q).2.1,(readings q).2.2.1]
    unfold eliminate; dsimp only
    apply (div_eq_iff (sub_ne_zero.mpr unequal)).mpr
    unfold axial transverse y
    ring
  · intro p same
    obtain ⟨a,s,hh,yy,sum,con⟩ := data_equal same
    have split : (h q=h p ∧ y q=y p) ∨ (h q=y p ∧ y q=h p) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with e|e <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp yy with f|f <;>
        first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith,by linarith⟩
    refine ⟨split,?_⟩
    intro lq extra
    have lp : p.imI^2<p.re^2 := by
      have hr := same
      simp only [records,Prod.mk.injEq] at hr
      rw [←hr.1,←hr.2.1]; exact lq
    by_cases eq : y q=y p
    · exact eq
    obtain ⟨e,f⟩ := split.resolve_left (fun he => eq he.2)
    have opposite : y q = -h q := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp yy with v|v <;> first | contradiction | linarith
    have opposite' : y p = -h p := by linarith
    have prod (v : Spin) : contrast v ^ 2=(axial v+h v)*(transverse v+y v) := by
      rw [contrast_eq]; unfold axial transverse h y; ring
    have id := congrArg (fun t : ℝ => t^2) con
    change contrast q^2=contrast p^2 at id
    rw [prod,prod,←a,←s,←e,←f] at id
    have z : (axial q-transverse q)*(y q-h q)=0 := by nlinarith only [id]
    have bal := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (by intro u; apply eq; linarith))
    rw [condFourth q lq opposite bal,condFourth p lp opposite' (a ▸ s ▸ bal),←s] at extra
    linarith

/-- An infinite balanced family of colliding inputs and a normalized obstruction. -/
theorem balanced_obstruction :
    (∀ a b : ℝ, let q : Spin := ⟨a,b,a,-b⟩
                let p : Spin := ⟨a,-b,a,b⟩
                records q=records p ∧ y q = -2*a*b ∧ y p=2*a*b ∧
                exposure (fourth true) q=(a-b)^2 ∧ exposure (fourth true) p=(a+b)^2) ∧
    ∃ q p : Spin, Quaternion.normSq q=1 ∧ Quaternion.normSq p=1 ∧
      records q=records p ∧ |q.imI|<q.re ∧ |p.imI|<p.re ∧
      y q ≠ y p ∧ adaptive q=1/5 ∧ adaptive p=4/5 ∧
      ¬ ∃ decode : Data → ℝ, ∀ v : Spin, Quaternion.normSq v=1 → |v.imI|<v.re →
        decode (records v)=y v := by
  have family (a b : ℝ) :
      let q : Spin := ⟨a,b,a,-b⟩
      let p : Spin := ⟨a,-b,a,b⟩
      records q=records p ∧ y q = -2*a*b ∧ y p=2*a*b ∧
      exposure (fourth true) q=(a-b)^2 ∧ exposure (fourth true) p=(a+b)^2 := by
    dsimp only
    simp only [records,transverse,y,(readings _).1,(readings _).2.1,(readings _).2.2.1,
      (readings _).2.2.2.1,Prod.mk.injEq]
    ring_nf; simp
  refine ⟨family,?_⟩
  let t := Real.sqrt (1/20)
  have ht : t^2=1/20 := Real.sq_sqrt (by norm_num)
  have hp : 0<t := Real.sqrt_pos.mpr (by norm_num)
  let q : Spin := ⟨3*t,t,3*t,-t⟩
  let p : Spin := ⟨3*t,-t,3*t,t⟩
  have nq : Quaternion.normSq q=1 := by simp [Quaternion.normSq_def',q]; nlinarith
  have np : Quaternion.normSq p=1 := by simp [Quaternion.normSq_def',p]; nlinarith
  have lq : |q.imI|<q.re := by change |t|<3*t; rw [abs_of_pos hp]; linarith
  have lp : |p.imI|<p.re := by change |-t|<3*t; rw [abs_neg,abs_of_pos hp]; linarith
  obtain ⟨rec,ey,fy,fq,fp⟩ := family (3*t) t
  change records q=records p at rec
  change y q = _ at ey; change y p = _ at fy
  change exposure (fourth true) q = _ at fq; change exposure (fourth true) p = _ at fp
  have different : y q≠y p := by rw [ey,fy]; nlinarith
  have cq : 0≤contrast q := by rw [contrast_eq]; dsimp [q]; nlinarith
  have cp : 0≤contrast p := by rw [contrast_eq]; dsimp [p]; nlinarith
  refine ⟨q,p,nq,np,rec,lq,lp,different,?_,?_,?_⟩
  · simp only [adaptive,cq,decide_true,fq]; nlinarith
  · simp only [adaptive,cp,decide_true,fp]; nlinarith
  · rintro ⟨decode,all⟩
    exact different ((all q nq lq).symm.trans ((congrArg decode rec).trans (all p np lp)))

end
end D5.S3.Geometry.UnitQuaternions.PairedApertureElimination
