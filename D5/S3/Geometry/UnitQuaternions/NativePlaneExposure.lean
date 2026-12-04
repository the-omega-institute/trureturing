/- GID: D5/S3/Geometry/UnitQuaternions/NativePlaneExposure
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/NativePlaneExposure
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For each native coordinate-plane catalogue a seven-slot exposure realizes its exact worst-direction intensity gain. -/
import D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.NativePlaneExposure

open Finset
open D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame

def squareLevel (h x : ℝ) : Prop := x=0 ∨ x=1 ∨ x=h ∨ x=1-h

/-- Signed coordinate permutations of the mixed direction and the three pure axes.
The unit norm is part of the underlying ray. -/
def catalogue (h : ℝ) (r : Ray) : Prop :=
  (r.a=0 ∨ r.b=0 ∨ r.c=0) ∧ squareLevel h (r.a^2) ∧ squareLevel h (r.b^2) ∧ squareLevel h (r.c^2)

def sharp (h : ℝ) := min (2*h*(1-h)/3) (h/(5*h+1))

private theorem product_cap {h t : ℝ} (hh : h ∈ Set.Icc (1/2) 1) (level : squareLevel h t) :
    t*(1-t) ≤ h*(1-h) := by
  have hn := mul_nonneg (show 0 ≤ h by linarith [hh.1]) (sub_nonneg.mpr hh.2)
  rcases level with e|e|e|e <;> rw [e] <;> nlinarith

private theorem certificates {h : ℝ} (hh : h ∈ Set.Icc (1/2) 1) (r : Ray) (hr : catalogue h r) :
    (intensity r ex)^2+(intensity r ey)^2+(intensity r ev)^2 ≤ 4*h*(1-h) ∧
    (1+h)*((intensity r ex)^2+(intensity r ey)^2)+
      4*h*((intensity r eu)^2+(intensity r ev)^2) ≤ 4*h := by
  have tangent : (intensity r eu)^2+(intensity r ev)^2=(1-r.a^2)^2 := by
    have rad : 1-r.a^2=r.b^2+r.c^2 := by linarith only [r.unit]
    rw [rad]
    dsimp [intensity,eu,ev]
    ring
  have ax : (intensity r ex)^2+(intensity r ey)^2=4*r.a^2*(1-r.a^2) := by
    dsimp [intensity,ex,ey]
    linear_combination 4*r.a^2*r.unit
  constructor
  · rcases hr.1 with zero|zero|zero
    · have prod := product_cap hh hr.2.2.1
      have unit := r.unit
      rw [zero] at unit
      have rad : r.c^2=1-r.b^2 := by nlinarith only [unit]
      have eq : (intensity r ev)^2 = 4*r.b^2*r.c^2 := by dsimp [intensity,ev]; ring
      rw [ax,eq,zero,rad]
      nlinarith only [prod]
    · rw [ax]
      have gone : intensity r ev=0 := by simp [intensity,ev,zero]
      rw [gone]
      nlinarith only [product_cap hh hr.2.1]
    · rw [ax]
      have gone : intensity r ev=0 := by simp [intensity,ev,zero]
      rw [gone]
      nlinarith only [product_cap hh hr.2.1]
  · rw [ax,tangent]
    have slack : 0 ≤ r.a^2*(r.a^2+h-1) := by
      rcases hr.2.1 with e|e|e|e
      · simp [e]
      · rw [e]; linarith [hh.1]
      · rw [e]; exact mul_nonneg (by linarith [hh.1]) (by linarith [hh.1])
      · rw [e]; ring_nf; linarith
    nlinarith only [slack]

private theorem catalogue_upper {n : ℕ} (w : Fin n → ℝ) (r : Fin n → Ray) (hw : ∀ i, 0 ≤ w i)
    (mass : ∑ i,w i=1) {h : ℝ} (hh : h ∈ Set.Icc (1/2) 1) (hr : ∀ i, catalogue h (r i))
    {g : ℝ} (bound : guarantee w r g) : g ≤ sharp h := by
  let E (H : Contrast) := ∑ i,w i*(intensity (r i) H)^2
  have hx : 2*g ≤ E ex := by simpa [E,frob,ex,mul_comm g] using bound ex
  have hy : 2*g ≤ E ey := by simpa [E,frob,ey,mul_comm g] using bound ey
  have hu : 2*g ≤ E eu := by simpa [E,frob,eu,mul_comm g] using bound eu
  have hv : 2*g ≤ E ev := by simpa [E,frob,ev,mul_comm g] using bound ev
  have sum_bound (f : Fin n → ℝ) (c : ℝ) (lim : ∀ i,f i ≤ c) : (∑ i,w i*f i) ≤ c := by
    calc
      _ ≤ ∑ i,w i*c := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lim i) (hw i)
      _ = c := by rw [← Finset.sum_mul,mass,one_mul]
  have first := sum_bound _ _ fun i => (certificates hh (r i) (hr i)).1
  simp_rw [mul_add] at first
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at first
  change E ex+E ey+E ev ≤ 4*h*(1-h) at first
  have second : (1+h)*(E ex+E ey)+4*h*(E eu+E ev) ≤ 4*h := by
    have b := sum_bound _ _ fun i => (certificates hh (r i) (hr i)).2
    dsimp [E]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply le_trans (le_of_eq (Finset.sum_congr rfl ?_)) b
    intro i _
    ring
  apply le_min
  · linarith only [hx,hy,hv,first]
  · apply (le_div_iff₀ (by linarith [hh.1] : 0 < 5*h+1)).mpr
    have a := mul_le_mul_of_nonneg_left (add_le_add hx hy) (by linarith [hh.1] : 0 ≤ 1+h)
    have b := mul_le_mul_of_nonneg_left (add_le_add hu hv) (by linarith [hh.1] : 0 ≤ 4*h)
    linarith only [a,b,second]

def seven (a b : ℝ) (hab : a^2+b^2=1) : Fin 7 → Ray :=
  ![⟨a,b,0,by nlinarith only [hab]⟩,⟨a,-b,0,by nlinarith only [hab]⟩,
    ⟨a,0,b,by nlinarith only [hab]⟩,⟨a,0,-b,by nlinarith only [hab]⟩,
    ⟨0,b,a,by nlinarith only [hab]⟩,⟨0,b,-a,by nlinarith only [hab]⟩,
    ⟨0,1,0,by norm_num⟩]

def exposure (p q : ℝ) : Fin 7 → ℝ := ![p/4,p/4,p/4,p/4,q/2,q/2,1-p-q]

private theorem supported (a b : ℝ) (hab : a^2+b^2=1) (i : Fin 7) :
    catalogue (b^2) (seven a b hab i) := by
  have la : a^2=1-b^2 := by linarith
  fin_cases i <;> simp [seven,catalogue,squareLevel,la]

private theorem exposure_positive {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (sum : p+q ≤ 1)
    (i : Fin 7) : 0 ≤ exposure p q i := by
  fin_cases i <;> simp [exposure] <;> linarith

private theorem exposure_unit (p q : ℝ) : ∑ i,exposure p q i=1 := by
  simp [Fin.sum_univ_succ,exposure]
  ring

private theorem energy (a b : ℝ) (hab : a^2+b^2=1) (p q : ℝ) (H : Contrast) :
    (∑ i, exposure p q i*(intensity (seven a b hab i) H)^2) =
    2*p*(a*b)^2*(H.x^2+H.y^2) +
    (p*b^4 + q*(b^2-a^2)^2 + (1-p-q))*H.u^2 + 4*q*(a*b)^2*H.v^2 := by
  simp [Fin.sum_univ_succ,exposure,seven,intensity]
  ring

private theorem seven_guarantee (a b : ℝ) (hab : a^2+b^2=1) (p q g : ℝ)
    (ax : g ≤ p*(a*b)^2) (diag : 2*g ≤ p*b^4 + q*(b^2-a^2)^2 + (1-p-q))
    (off : g ≤ 2*q*(a*b)^2) : guarantee (exposure p q) (seven a b hab) g := by
  intro H
  rw [energy]
  dsimp [frob]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ax) (add_nonneg (sq_nonneg H.x) (sq_nonneg H.y)),
    mul_nonneg (sub_nonneg.mpr diag) (sq_nonneg H.u),mul_nonneg (sub_nonneg.mpr off) (sq_nonneg H.v)]

private theorem seven_optimal {h : ℝ} (hh : h ∈ Set.Icc (1/2) 1) :
    ∃ (w : Fin 7 → ℝ) (r : Fin 7 → Ray),
      (∀ i,0 ≤ w i) ∧ (∑ i,w i)=1 ∧ (∀ i,catalogue h (r i)) ∧ guarantee w r (sharp h) := by
  let a := √(1-h)
  let b := √h
  have hn : 0 < h := by linarith [hh.1]
  have ha : a^2=1-h := Real.sq_sqrt (sub_nonneg.mpr hh.2)
  have hb : b^2=h := Real.sq_sqrt hn.le
  have hab : a^2+b^2=1 := by rw [ha,hb]; ring
  have supp : ∀ i,catalogue h (seven a b hab i) := fun i => hb ▸ supported a b hab i
  rcases eq_or_lt_of_le hh.2 with endpoint|interior
  · have gap : sharp h=0 := by rw [endpoint]; norm_num [sharp]
    refine ⟨exposure 0 0,seven a b hab,exposure_positive le_rfl le_rfl (by norm_num),
      exposure_unit 0 0,supp,?_⟩
    rw [gap]
    exact seven_guarantee a b hab 0 0 0 (by simp) (by norm_num) (by simp)
  · let d := h*(1-h)
    let g := sharp h
    let P := g/d
    let Q := g/(2*d)
    have hd : 0 < d := mul_pos hn (sub_pos.mpr interior)
    have hden : 0 < 5*h+1 := by positivity
    have hg : 0 ≤ g := le_min (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hh.2))
      (by norm_num)) (div_nonneg hn.le hden.le)
    have c1 : g ≤ 2*h*(1-h)/3 := min_le_left _ _
    have c2 : g ≤ h/(5*h+1) := min_le_right _ _
    have mass : P+Q ≤ 1 := by
      have eq : P+Q=(3*g)/(2*d) := by dsimp [P,Q]; field_simp; ring
      rw [eq,div_le_one (by positivity)]
      dsimp [d]
      linarith only [c1]
    refine ⟨exposure P Q,seven a b hab,exposure_positive (div_nonneg hg hd.le)
      (div_nonneg hg (by positivity)) mass,exposure_unit P Q,supp,?_⟩
    have dval : (a*b)^2=d := by rw [mul_pow,ha,hb]; dsimp [d]; ring
    have major : P*d=g := by dsimp [P]; field_simp
    have minor : 2*Q*d=g := by dsimp [Q]; field_simp
    apply seven_guarantee
    · rw [dval,major]
    · have budget := (le_div_iff₀ hden).mp c2
      have energy_eq : P*h^2 + Q*(h-(1-h))^2 + (1-P-Q) = 1-(1+h)*g/h-2*g := by
        dsimp [P,Q,d]
        field_simp [hn.ne',ne_of_gt (sub_pos.mpr interior)]
        ring
      have b4 : b^4=h^2 := by rw [← hb]; ring
      rw [b4,hb,ha]
      rw [energy_eq]
      field_simp
      linarith only [budget]
    · rw [dval,minor]

/-- At each catalogue parameter the upper bound applies to every finite exposure menu.
Seven physical slots realize it; slots can receive zero weight or coincide. -/
def nativePlaneLaw (read : Observation → ℝ) : Prop :=
  ∀ h, h ∈ Set.Icc (1/2 : ℝ) 1 →
    (∀ {n : ℕ} (w : Fin n → ℝ) (r : Fin n → Ray), (∀ i,0≤w i) → (∑ i,w i)=1 →
      (∀ i,catalogue h (r i)) → ∀ g, measuredGain w r g read → g≤sharp h) ∧
    (∃ (w : Fin 7 → ℝ) (r : Fin 7 → Ray), (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧
      (∀ i,catalogue h (r i)) ∧ measuredGain w r (sharp h) read)

/-- The largest guaranteed gain of a coordinate-plane exposure catalogue with parameter
one half through one equals the lesser of 2h(1−h)/3 and h/(5h+1). -/
theorem sharp_native_plane_exposure : nativePlaneLaw reading :=
  fun _ hh => ⟨fun w r hw hm hr _ hg => catalogue_upper w r hw hm hh hr hg,seven_optimal hh⟩

end D5.S3.Geometry.UnitQuaternions.NativePlaneExposure
