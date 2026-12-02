/- GID: D5/S3/Observer/Conditioning/TwoQuadraturePhaseFit
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/TwoQuadraturePhaseFit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A pair of interval-valued readouts fits a common unit phase exactly when its adjugate radius range contains the determinant squared. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.TwoQuadraturePhaseFit

def radius (a b c d u v : ℝ) := (d*u-b*v)^2+(a*v-c*u)^2

def clip (l h t : ℝ) := max l (min h t)

def inBox (l h s t u v : ℝ) := u ∈ Set.Icc l h ∧ v ∈ Set.Icc s t

private lemma clip_mem (l h t : ℝ) (lh : l≤h) : clip l h t ∈ Set.Icc l h := by
  exact ⟨le_max_left _ _, max_le lh (min_le_left _ _)⟩

private lemma clip_min (l h t z : ℝ) (hz : z ∈ Set.Icc l h) :
    (clip l h t - t)^2 ≤ (z-t)^2 := by
  obtain ⟨hl,hh⟩ := hz
  unfold clip
  rcases le_total t l with h0|h0
  · rw [min_eq_right (h0.trans (hl.trans hh)),max_eq_left h0]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤z+l-2*t by linarith)]
  · rcases le_total t h with h1|h1
    · rw [min_eq_right h1,max_eq_right h0]
      nlinarith [sq_nonneg (z-t)]
    · rw [min_eq_left h1,max_eq_right (hl.trans hh)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤2*t-z-h by linarith)]

private lemma clip_unique (l h t z : ℝ) (hz : z ∈ Set.Icc l h)
    (bound : (z-t)^2 ≤ (clip l h t-t)^2) : z=clip l h t := by
  obtain ⟨hl,hh⟩ := hz
  unfold clip at *
  rcases le_total t l with h0|h0
  · rw [min_eq_right (h0.trans (hl.trans hh)),max_eq_left h0] at *
    by_contra hn
    have p : l<z := lt_of_le_of_ne hl (Ne.symm hn)
    nlinarith [mul_pos (sub_pos.mpr p) (show 0<z+l-2*t by linarith)]
  · rcases le_total t h with h1|h1
    · rw [min_eq_right h1,max_eq_right h0] at *
      nlinarith [sq_nonneg (z-t)]
    · rw [min_eq_left h1,max_eq_right (hl.trans hh)] at *
      by_contra hn
      have p : z<h := lt_of_le_of_ne hh hn
      nlinarith [mul_pos (sub_pos.mpr p) (show 0<2*t-z-h by linarith)]

private lemma clip_interior (l h t z : ℝ) (hl : l<z) (hh : z<h) (e : z=clip l h t) :
    z=t := by
  unfold clip at e
  grind

def bestU (a b c d l h v : ℝ) := clip l h (((d*b+c*a)*v)/(d^2+c^2))
def bestV (a b c d s t u : ℝ) := clip s t (((d*b+c*a)*u)/(b^2+a^2))

/-- The origin when admitted, or the nearest point on one of the four edges. -/
def lowerChoice (a b c d l h s t u v : ℝ) : Prop :=
  (u=0 ∧ v=0 ∧ inBox l h s t u v) ∨
  ((u=l ∨ u=h) ∧ v=bestV a b c d s t u) ∨
  ((v=s ∨ v=t) ∧ u=bestU a b c d l h v)

def corner (l h s t u v : ℝ) := (u=l ∨ u=h) ∧ (v=s ∨ v=t)

private lemma curvature (a b c d : ℝ) (hd : a*d-b*c≠0) :
    0<d^2+c^2 ∧ 0<b^2+a^2 := by
  constructor
  · by_contra! bad
    have cd : c=0 := by nlinarith [sq_nonneg c,sq_nonneg d]
    have dd : d=0 := by nlinarith [sq_nonneg c,sq_nonneg d]
    simp [cd,dd] at hd
  · by_contra! bad
    have aa : a=0 := by nlinarith [sq_nonneg a,sq_nonneg b]
    have bb : b=0 := by nlinarith [sq_nonneg a,sq_nonneg b]
    simp [aa,bb] at hd

private lemma swap (a b c d u v : ℝ) : radius a b c d u v=radius c d a b v u := by
  unfold radius
  ring

private lemma bestU_unique (a b c d l h x v : ℝ) (hp : 0<d^2+c^2)
    (hx : x ∈ Set.Icc l h) (bound : radius a b c d x v ≤ radius a b c d (bestU a b c d l h v) v) :
    x=bestU a b c d l h v := by
  let center := ((d*b+c*a)*v)/(d^2+c^2)
  let z := bestU a b c d l h v
  have eq : center*(d^2+c^2)=(d*b+c*a)*v := by dsimp [center]; field_simp
  have diff : radius a b c d x v-radius a b c d z v =
      (d^2+c^2)*((x-center)^2-(z-center)^2) := by
    unfold radius
    linear_combination 2*(x-z)*eq
  apply clip_unique _ _ _ _ hx
  change (x-center)^2 ≤ (z-center)^2
  by_contra! e
  have pos := mul_pos hp (sub_pos.mpr e)
  change radius a b c d x v ≤ radius a b c d z v at bound
  linarith

private lemma bestV_unique (a b c d s t u y : ℝ) (hp : 0<b^2+a^2)
    (hy : y ∈ Set.Icc s t) (bound : radius a b c d u y ≤ radius a b c d u (bestV a b c d s t u)) :
    y=bestV a b c d s t u := by
  have same : bestU c d a b s t u=bestV a b c d s t u := by
    unfold bestV bestU
    ring_nf
  rw [← same]
  apply bestU_unique _ _ _ _ _ _ _ _ hp hy
  simpa only [← swap a b c d, same] using bound

private lemma least_choice (a b c d l h s t : ℝ) (hd : a*d-b*c≠0)
    (lh : l≤h) (st : s≤t) :
    ∃ u v, lowerChoice a b c d l h s t u v ∧ inBox l h s t u v ∧
      ∀ i j, inBox l h s t i j → radius a b c d u v ≤ radius a b c d i j := by
  let K : Set (ℝ × ℝ) := (Set.Icc l h) ×ˢ (Set.Icc s t)
  let f := fun z : ℝ × ℝ => radius a b c d z.1 z.2
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont : Continuous f := by unfold f radius; fun_prop
  obtain ⟨⟨u,v⟩, hw, hmin⟩ := hc.exists_isMinOn (show K.Nonempty from
    ⟨(l,s),⟨le_rfl,lh⟩,⟨le_rfl,st⟩⟩) hcont.continuousOn
  have hw' : inBox l h s t u v := hw
  have least (i j : ℝ) (ij : inBox l h s t i j) : f (u,v)≤f (i,j) := hmin ij
  obtain ⟨hp,hq⟩ := curvature a b c d hd
  have hu := bestU_unique a b c d l h u v hp hw'.1
    (least _ _ ⟨clip_mem l h _ lh,hw'.2⟩)
  have hv := bestV_unique a b c d s t u v hq hw'.2
    (least _ _ ⟨hw'.1,clip_mem s t _ st⟩)
  refine ⟨u,v,?_,hw',least⟩
  by_cases eu : u=l ∨ u=h
  · exact Or.inr (Or.inl ⟨eu,hv⟩)
  by_cases ev : v=s ∨ v=t
  · exact Or.inr (Or.inr ⟨ev,hu⟩)
  have iu := clip_interior l h _ u (lt_of_le_of_ne hw'.1.1 (fun e => eu (.inl e.symm)))
    (lt_of_le_of_ne hw'.1.2 (fun e => eu (.inr e))) hu
  have iv := clip_interior s t _ v (lt_of_le_of_ne hw'.2.1 (fun e => ev (.inl e.symm)))
    (lt_of_le_of_ne hw'.2.2 (fun e => ev (.inr e))) hv
  have e1 := (eq_div_iff hp.ne').mp iu
  have e2 := (eq_div_iff hq.ne').mp iv
  have p : u*(a*d-b*c)^2=0 := by
    linear_combination (b^2+a^2)*e1+(d*b+c*a)*e2
  have q : v*(a*d-b*c)^2=0 := by
    linear_combination (d*b+c*a)*e1+(d^2+c^2)*e2
  exact Or.inl ⟨(mul_eq_zero.mp p).resolve_right (pow_ne_zero 2 hd),
    (mul_eq_zero.mp q).resolve_right (pow_ne_zero 2 hd),hw'⟩

private lemma endpoint_max (a b c d l h u v : ℝ) (xu : u ∈ Set.Icc l h) :
    radius a b c d u v ≤ max (radius a b c d l v) (radius a b c d h v) := by
  by_cases e : l=h
  · have same : u=l := le_antisymm (e.symm ▸ xu.2) xu.1
    simp [same,e]
  have width : 0<h-l := sub_pos.mpr (lt_of_le_of_ne (xu.1.trans xu.2) e)
  let high := max (radius a b c d l v) (radius a b c d h v)
  have lhigh : radius a b c d l v≤high := le_max_left _ _
  have hhigh : radius a b c d h v≤high := le_max_right _ _
  have convex : 0≤(h-u)*radius a b c d l v+(u-l)*radius a b c d h v-(h-l)*radius a b c d u v := by
    have eq : (h-u)*radius a b c d l v+(u-l)*radius a b c d h v-(h-l)*radius a b c d u v =
        (d^2+c^2)*(u-l)*(h-u)*(h-l) := by unfold radius; ring
    rw [eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr xu.1))
      (sub_nonneg.mpr xu.2)) width.le
  change radius a b c d u v ≤ high
  apply (mul_le_mul_iff_right₀ width).mp
  nlinarith only [convex,mul_nonneg (sub_nonneg.mpr lhigh) (sub_nonneg.mpr xu.2),
    mul_nonneg (sub_nonneg.mpr hhigh) (sub_nonneg.mpr xu.1)]

private lemma upper_choice (a b c d l h s t u v : ℝ) (hbox : inBox l h s t u v) :
    ∃ i j, corner l h s t i j ∧ radius a b c d u v≤radius a b c d i j := by
  obtain ⟨xi,hxi,first⟩ : ∃ xi, (xi=l ∨ xi=h) ∧ radius a b c d u v≤radius a b c d xi v := by
    have e := endpoint_max a b c d l h u v hbox.1
    rcases le_max_iff.mp e with el|er
    · exact ⟨l,Or.inl rfl,el⟩
    · exact ⟨h,Or.inr rfl,er⟩
  have e := endpoint_max c d a b s t v xi hbox.2
  simp only [← swap a b c d] at e
  rcases le_max_iff.mp e with el|er
  · exact ⟨xi,s,⟨hxi,Or.inl rfl⟩,first.trans el⟩
  · exact ⟨xi,t,⟨hxi,Or.inr rfl⟩,first.trans er⟩

private lemma lower_mem (a b c d l h s t u v : ℝ) (lh : l≤h) (st : s≤t)
    (hchoice : lowerChoice a b c d l h s t u v) : inBox l h s t u v := by
  rcases hchoice with ⟨_,_,mem⟩|⟨e,rfl⟩|⟨e,rfl⟩
  · exact mem
  · exact ⟨by rcases e with rfl|rfl <;> simp [lh],clip_mem _ _ _ st⟩
  · exact ⟨clip_mem _ _ _ lh,by rcases e with rfl|rfl <;> simp [st]⟩

private lemma corner_mem (l h s t u v : ℝ) (lh : l≤h) (st : s≤t)
    (choice : corner l h s t u v) : inBox l h s t u v := by
  rcases choice with ⟨e,f⟩
  rcases e with rfl|rfl <;> rcases f with rfl|rfl <;> simp [inBox,lh,st]

private lemma interpolate (a b c d l h s t x y z w R : ℝ)
    (start : inBox l h s t x y) (stop : inBox l h s t z w)
    (low : radius a b c d x y ≤ R) (high : R ≤ radius a b c d z w) :
    ∃ u v, inBox l h s t u v ∧ radius a b c d u v=R := by
  let f := fun k : ℝ => radius a b c d ((1-k)*x+k*z) ((1-k)*y+k*w)
  have hc : ContinuousOn f (Set.Icc 0 1) := by unfold f radius; fun_prop
  have bounds : R ∈ Set.Icc (f 0) (f 1) := by simpa [f] using And.intro low high
  obtain ⟨k,hk,target⟩ := intermediate_value_Icc zero_le_one hc bounds
  have stay (p q left right : ℝ) (hp : p ∈ Set.Icc left right) (hq : q ∈ Set.Icc left right) :
      (1-k)*p+k*q ∈ Set.Icc left right := by
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hk.2) (sub_nonneg.mpr hp.1),
        mul_nonneg hk.1 (sub_nonneg.mpr hq.1)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hk.2) (sub_nonneg.mpr hp.2),
        mul_nonneg hk.1 (sub_nonneg.mpr hq.2)]
  exact ⟨_,_,⟨stay _ _ _ _ start.1 stop.1,stay _ _ _ _ start.2 stop.2⟩,target⟩

/-- A circle of squared radius R has a point with both readouts in the reported rectangle exactly when
a member of the five candidate lower points and one of the four corners bracket the level. -/
theorem uncertainty_rectangle (a b c d l h s t R : ℝ) (hd : a*d-b*c≠0) (lh : l≤h) (st : s≤t) :
    (∃ x y, x^2+y^2=R ∧ inBox l h s t (a*x+b*y) (c*x+d*y)) ↔
    (∃ u v, lowerChoice a b c d l h s t u v ∧ radius a b c d u v≤(a*d-b*c)^2*R) ∧
    (∃ u v, corner l h s t u v ∧ (a*d-b*c)^2*R≤radius a b c d u v) := by
  constructor
  · rintro ⟨x,y,rfl,hbox⟩
    have evaluate : radius a b c d (a*x+b*y) (c*x+d*y)=(a*d-b*c)^2*(x^2+y^2) := by
      unfold radius; ring
    rw [← evaluate]
    obtain ⟨u,v,hl,_,bound⟩ := least_choice a b c d l h s t hd lh st
    exact ⟨⟨u,v,hl,bound _ _ hbox⟩,upper_choice _ _ _ _ _ _ _ _ _ _ hbox⟩
  · rintro ⟨⟨l₀,l₁,choice0,low⟩,⟨h₀,h₁,choice1,high⟩⟩
    obtain ⟨u,v,box,eq⟩ := interpolate a b c d l h s t l₀ l₁ h₀ h₁ _
      (lower_mem _ _ _ _ _ _ _ _ _ _ lh st choice0) (corner_mem _ _ _ _ _ _ lh st choice1) low high
    let det := a*d-b*c
    have hn : det ≠ 0 := hd
    let x := (d*u-b*v)/det
    let y := (a*v-c*u)/det
    have hx : x*det = d*u-b*v := div_mul_cancel₀ _ hn
    have hy : y*det = a*v-c*u := div_mul_cancel₀ _ hn
    have units : x^2+y^2=R := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hn)
      calc
        (x^2+y^2)*det^2 = (x*det)^2+(y*det)^2 := by ring
        _ = radius a b c d u v := by rw [hx,hy]; unfold radius; ring
        _ = R*det^2 := eq.trans (mul_comm _ _)
    have f : a*x+b*y=u := by
      apply mul_right_cancel₀ hn
      calc
        (a*x+b*y)*det = a*(x*det)+b*(y*det) := by ring
        _ = u*det := by rw [hx,hy]; unfold det; ring
    have g : c*x+d*y=v := by
      apply mul_right_cancel₀ hn
      calc
        (c*x+d*y)*det = c*(x*det)+d*(y*det) := by ring
        _ = v*det := by rw [hx,hy]; unfold det; ring
    exact ⟨x,y,units,by rwa [f,g]⟩

end D5.S3.Observer.Conditioning.TwoQuadraturePhaseFit
