/- GID: D5/S3/Geometry/UnitQuaternions/NativePlaneExposure
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/NativePlaneExposure
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For each native coordinate-plane catalogue a seven-slot exposure realizes its exact worst-direction intensity gain. -/
import D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame
import Mathlib.Tactic
import D5.S3.Geometry.UnitQuaternions.HurwitzComountedClick
import D5.S3.Geometry.UnitQuaternions.PairedHopfSupport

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

open D5.S3.Geometry.UnitQuaternions
open HurwitzComountedClick HurwitzEndpointMoment HurwitzAxisCovariance
open DirectionalIntensityFrame

def coords (r : Ray) : Axis := ![r.a,r.b,r.c]
def pole : Axis := ![1,0,0]
def axialMount (a b : ℝ) (v : Axis) : Axis := ![v 0,b*v 1-a*v 2,a*v 1+b*v 2]

private def outerFrame : Fin 7 → Frame :=
  ![(1,false,true),(1,false,false),(2,false,false),(2,false,true),
    (0,false,false),(0,true,false),(2,false,false)]
private def innerFrame : Fin 7 → Frame :=
  ![(1,false,true),(1,false,true),(2,false,false),(2,false,false),
    (2,false,false),(2,false,false),(0,false,false)]

private theorem frame_table (a b : ℝ) (hab : a^2+b^2=1) (i : Fin 7) :
    act (outerFrame i) (axialMount a b (act (innerFrame i) pole)) = coords (seven a b hab i) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [act,negative,scalar,outerFrame,innerFrame,axialMount,pole,coords,seven,Fin.reduceAdd]

/-- Every setting in the attaining menu is reached by two actual address conjugations
on each side of the same axial mount. -/
private theorem reachable_seven (a b : ℝ) (hab : a^2+b^2=1) (i : Fin 7) :
    ∃ l₁ l₂ r₁ r₂ : Address,
      word [l₁,l₂] (axialMount a b (word [r₁,r₂] pole)) = coords (seven a b hab i) := by
  let l := realizingPair (outerFrame i)
  let r := realizingPair (innerFrame i)
  exact ⟨l.val.1,l.val.2,r.val.1,r.val.2,by
    rw [l.property,r.property]
    exact frame_table a b hab i⟩

open D5.S3.Geometry.UnitQuaternions
open HurwitzComountedClick HurwitzEndpointMoment HurwitzAxisCovariance
open scoped Quaternion

def imaginary (v : Axis) : ℍ[ℝ] := ⟨0,v 0,v 1,v 2⟩
def inverseAddress (a : Address) : Address := (!a.1,!a.2.1,!a.2.2)

private theorem inv_unit (a : Address) : unit (inverseAddress a)=star (unit a) := by
  obtain ⟨x,y,z⟩ := a
  cases x <;> cases y <;> cases z <;> ext <;> norm_num [inverseAddress,unit,sign]

private theorem rotate_quaternion (a : Address) (v : Axis) :
    imaginary (rotate a v)=unit a*imaginary v*star (unit a) := by
  apply Quaternion.ext
  · simp [imaginary]
    ring
  · rfl
  · rfl
  · rfl

def axialSpin (c t : ℝ) : ℍ[ℝ] := ⟨c,t,0,0⟩

private theorem axial_quaternion (c t : ℝ) (hct : c^2+t^2=1) (v : Axis) :
    imaginary (axialMount (2*c*t) (c^2-t^2) v)=axialSpin c t*imaginary v*star (axialSpin c t) := by
  have e := congrArg (fun x : ℝ => x*v 0) hct
  apply Quaternion.ext <;> simp [imaginary,axialSpin,axialMount] <;> nlinarith only [e]

/-- Bilateral chronological gate word followed by the Hopf readout at the i pole. -/
def observe (w : List Gate) (q : ℍ[ℝ]) : ℍ[ℝ] :=
  let e := run w q
  e*imaginary pole*star e

private theorem intertwines (l₁ l₂ r₁ r₂ : Address) (c t : ℝ) (hct : c^2+t^2=1) :
    observe [(l₁,inverseAddress r₂),(l₂,inverseAddress r₁)] (axialSpin c t) =
    imaginary (word [l₁,l₂] (axialMount (2*c*t) (c^2-t^2) (word [r₁,r₂] pole))) := by
  simp only [observe,run,List.foldl_cons,List.foldl_nil,inv_unit,star_star,star_mul,
    word,rotate_quaternion,axial_quaternion c t hct]
  simp only [mul_assoc]

private theorem spin_square (c t : ℝ) (hct : c^2+t^2=1) : (2*c*t)^2+(c^2-t^2)^2=1 := by
  linear_combination (c^2+t^2+1)*hct

private theorem native_seven (c t : ℝ) (hct : c^2+t^2=1) (i : Fin 7) :
    ∃ g₁ g₂ : Gate, observe [g₁,g₂] (axialSpin c t) =
      imaginary (coords (seven (2*c*t) (c^2-t^2) (spin_square c t hct) i)) := by
  obtain ⟨l₁,l₂,r₁,r₂,e⟩ := reachable_seven _ _ (spin_square c t hct) i
  exact ⟨_,_,(intertwines l₁ l₂ r₁ r₂ c t hct).trans (congrArg imaginary e)⟩

open Finset
open D5.S3.Geometry.UnitQuaternions
open HurwitzComountedClick HurwitzEndpointMoment HurwitzAxisCovariance

def vectorCatalogue (h : ℝ) (v : Axis) : Prop :=
  (∑ i, (v i)^2)=1 ∧ (∃ i,v i=0) ∧ ∀ i, squareLevel h ((v i)^2)

private def shift (a : Address) : Fin 3 :=
  if xor a.1 (xor a.2.1 a.2.2) then 2 else 1

private theorem cycle_squares (a : Address) (v : Axis) (i : Fin 3) :
    (rotate a v i)^2 = (v (i+shift a))^2 := by
  obtain ⟨p,q,r⟩ := a
  cases p <;> cases q <;> cases r <;> fin_cases i <;>
    norm_num [rotate,unit,sign,shift,Fin.reduceAdd] <;> ring

private theorem stable_rotate {h : ℝ} {v : Axis} (hv : vectorCatalogue h v) (a : Address) :
    vectorCatalogue h (rotate a v) := by
  refine ⟨?_,?_,fun i => by rw [cycle_squares]; exact hv.2.2 _⟩
  · simp_rw [cycle_squares]
    have unit := hv.1
    rw [Fin.sum_univ_three] at unit ⊢
    generalize shift a = k
    fin_cases k <;> simp [Fin.reduceAdd] <;> linarith only [unit]
  · obtain ⟨i,hi⟩ := hv.2.1
    refine ⟨i-shift a,?_⟩
    have e := cycle_squares a v (i-shift a)
    rw [sub_add_cancel,hi] at e
    nlinarith only [e]

private theorem stable_word {h : ℝ} (w : List Address) {v : Axis} (hv : vectorCatalogue h v) :
    vectorCatalogue h (word w v) := by
  induction w generalizing v with
  | nil => exact hv
  | cons a w ih => exact ih (stable_rotate hv a)

private theorem signed_pole {v : Axis} (hv : vectorCatalogue 1 v) :
    ∃ e : ℝ, e^2=1 ∧ (v=![e,0,0] ∨ v=![0,e,0] ∨ v=![0,0,e]) := by
  have unit := hv.1
  rw [Fin.sum_univ_three] at unit
  have one (i : Fin 3) (hn : v i ≠ 0) : (v i)^2=1 := by
    rcases hv.2.2 i with l|l|l|l
    · exact (hn (sq_eq_zero_iff.mp l)).elim
    · exact l
    · exact l
    · have gone : (v i)^2=0 := by simpa using l
      exact (hn (sq_eq_zero_iff.mp gone)).elim
  by_cases x : v 0=0
  · by_cases y : v 1=0
    · refine ⟨v 2,by nlinarith only [unit,x,y],Or.inr (Or.inr ?_)⟩
      funext i; fin_cases i <;> simp [x,y]
    · have hy := one 1 y
      have z : v 2=0 := by nlinarith only [hy,unit,sq_nonneg (v 0)]
      refine ⟨v 1,hy,Or.inr (Or.inl ?_)⟩
      funext i; fin_cases i <;> simp [x,z]
  · have hx := one 0 x
    have y : v 1=0 := by nlinarith only [hx,unit,sq_nonneg (v 2)]
    have z : v 2=0 := by nlinarith only [hx,unit,sq_nonneg (v 1)]
    refine ⟨v 0,hx,Or.inl ?_⟩
    funext i; fin_cases i <;> simp [y,z]

private theorem mounted_catalogue (a b : ℝ) (hu : a^2+b^2=1) {v : Axis}
    (hv : vectorCatalogue 1 v) : vectorCatalogue (b^2) (axialMount a b v) := by
  obtain ⟨e,he,H⟩ := signed_pole hv
  have ha : a^2=1-b^2 := by linarith only [hu]
  rcases H with rfl|rfl|rfl
  · refine ⟨?_,⟨1,?_⟩,?_⟩
    · simp [Fin.sum_univ_three,axialMount,he]
    · simp [axialMount]
    · intro i; fin_cases i <;> simp [axialMount,squareLevel,he]
  · refine ⟨?_,⟨0,?_⟩,?_⟩
    · simpa [Fin.sum_univ_three,axialMount,mul_pow,he,add_comm] using hu
    · rfl
    · intro i; fin_cases i <;> simp [axialMount,squareLevel,mul_pow,ha,he]
  · refine ⟨?_,⟨0,?_⟩,?_⟩
    · simpa [Fin.sum_univ_three,axialMount,mul_pow,he,add_comm] using hu
    · rfl
    · intro i; fin_cases i <;> simp [axialMount,squareLevel,mul_pow,ha,he]

private theorem closure (left right : List Address) (a b : ℝ) (hu : a^2+b^2=1) :
    vectorCatalogue (b^2) (word left (axialMount a b (word right pole))) := by
  apply stable_word
  apply mounted_catalogue a b hu
  apply stable_word
  refine ⟨by norm_num [pole,Fin.sum_univ_three],⟨1,rfl⟩,?_⟩
  intro i
  fin_cases i <;> norm_num [pole,squareLevel]

open Finset
open D5.S3.Geometry.UnitQuaternions
open HurwitzComountedClick HurwitzEndpointMoment HurwitzAxisCovariance
open scoped Quaternion

private def rotor : List Address → ℍ[ℝ]
  | [] => 1
  | a::w => rotor w*unit a

private theorem compose_rotor (u v : List Address) : rotor (u++v)=rotor v*rotor u := by
  induction u with
  | nil => simp [rotor]
  | cons a w ih => simp [rotor,ih,mul_assoc]

private theorem reverse_rotor (w : List Address) :
    rotor (w.reverse.map inverseAddress)=star (rotor w) := by
  induction w with
  | nil => simp [rotor]
  | cons a w ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,compose_rotor,
      rotor,one_mul,ih,inv_unit,star_mul]

private theorem word_rotor (w : List Address) (v : Axis) :
    imaginary (word w v)=rotor w*imaginary v*star (rotor w) := by
  induction w generalizing v with
  | nil => simp [word,rotor]
  | cons a w ih => simp [word,ih,rotate_quaternion,rotor,star_mul,mul_assoc]

private theorem gate_rotor (w : List Gate) (q : ℍ[ℝ]) :
    run w q = rotor (w.map Prod.fst)*q*star (rotor (w.map Prod.snd)) := by
  induction w generalizing q with
  | nil => simp [run,rotor]
  | cons g w ih =>
    change run w (unit g.1*q*star (unit g.2))=_
    rw [ih]
    simp [rotor,star_mul,mul_assoc]

/-- The reversal in the right-hand address word follows from the Hopf conjugation. -/
private theorem native_closure (w : List Gate) (c t : ℝ) (hct : c^2+t^2=1) :
    ∃ v : Axis, vectorCatalogue ((c^2-t^2)^2) v ∧
      observe w (axialSpin c t)=imaginary v := by
  let l := w.map Prod.fst
  let r := (w.map Prod.snd).reverse.map inverseAddress
  refine ⟨word l (axialMount (2*c*t) (c^2-t^2) (word r pole)),
    closure l r _ _ (spin_square c t hct),?_⟩
  simp only [observe, gate_rotor, word_rotor, axial_quaternion c t hct,
    l, r, reverse_rotor, star_mul, star_star]
  simp only [mul_assoc]

open Finset
open D5.S3.Geometry.UnitQuaternions
open HurwitzEndpointMoment DirectionalIntensityFrame
open scoped Quaternion

private theorem ray_catalogue {v : HurwitzAxisCovariance.Axis} {r : Ray} {h : ℝ}
    (hv : vectorCatalogue h v) (e : imaginary v=imaginary (coords r)) : catalogue h r := by
  have ve : v=coords r := by
    funext j
    fin_cases j
    · exact congrArg QuaternionAlgebra.imI e
    · exact congrArg QuaternionAlgebra.imJ e
    · exact congrArg QuaternionAlgebra.imK e
  rw [ve] at hv
  refine ⟨?_,hv.2.2 0,hv.2.2 1,hv.2.2 2⟩
  obtain ⟨j,hj⟩ := hv.2.1
  fin_cases j <;> simp [coords] at hj <;> tauto

def wordGain (q : ℍ[ℝ]) (g : ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (ray : Fin n → Ray) (words : Fin n → List Gate),
    (∀ i,0 ≤ w i) ∧ (∑ i,w i)=1 ∧
    (∀ i, observe (words i) q=imaginary (coords (ray i))) ∧ guarantee w ray g

private theorem word_bound (c t : ℝ) (hu : c^2+t^2=1) (hh : (c^2-t^2)^2 ∈ Set.Icc (1/2) 1)
    {g : ℝ} (bd : wordGain (axialSpin c t) g) : g ≤ sharp ((c^2-t^2)^2) := by
  obtain ⟨n,w,r,ws,hw,mass,hread,hg⟩ := bd
  apply catalogue_upper w r hw mass hh _ hg
  intro i
  obtain ⟨v,hv,eq⟩ := native_closure (ws i) c t hu
  exact ray_catalogue hv (eq.symm.trans (hread i))
/-- The gain available from normalized menus of native words, with the actual
directional observation selected as an argument. -/
def measuredWordGain (q : ℍ[ℝ]) (g : ℝ) (read : Observation → ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (r : Fin n → Ray) (words : Fin n → List Gate),
    (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧
    (∀ i,observe (words i) q=imaginary (coords (r i))) ∧ measuredGain w r g read

def registeredGain : ℝ := 32016868278998400/1151936657823500641

/-- Arbitrary-length words cannot exceed the calibrated gain. Two native gates
per setting suffice, and the seventh exposure has zero mass. -/
private def sevenWordLaw (read : Observation → ℝ) : Prop :=
  IsGreatest {g : ℝ | measuredWordGain (PairedHopfSupport.spin : ℍ[ℝ]) g read} registeredGain ∧
  ∃ (r : Fin 7 → Ray) (g₁ g₂ : Fin 7 → Gate),
    (∀ i,observe [g₁ i,g₂ i] (PairedHopfSupport.spin : ℍ[ℝ])=imaginary (coords (r i))) ∧
    measuredGain (exposure (2/3) (1/3)) r registeredGain read ∧
    (∀ i : Fin 7, i≠6 → exposure (2/3) (1/3) i=1/6) ∧ exposure (2/3) (1/3) 6=0

/-- The registered Hopf spin has exact all-word Frobenius gain
32016868278998400/1151936657823500641. Six equally weighted physical settings attain it. -/
private theorem registered_seven_exposure : sevenWordLaw reading := by
  let c : ℝ := 180/181
  let t : ℝ := -19/181
  let a := 2*c*t
  let b := c^2-t^2
  have init : (PairedHopfSupport.spin : ℍ[ℝ]) = axialSpin c t := rfl
  have hct : c^2+t^2=1 := by norm_num [c,t]
  have hab : a^2+b^2=1 := spin_square c t hct
  choose g₁ g₂ ht using native_seven c t hct
  let r := seven a b hab
  have obs (i : Fin 7) : observe [g₁ i,g₂ i] (PairedHopfSupport.spin : ℍ[ℝ])=
      imaginary (coords (r i)) := by rw [init]; exact ht i
  have gain : measuredGain (exposure (2/3) (1/3)) r registeredGain reading := by
    apply seven_guarantee <;> norm_num [a,b,c,t,registeredGain]
  refine ⟨⟨⟨7,_,r,fun i => [g₁ i,g₂ i],exposure_positive (by norm_num) (by norm_num)
    (by norm_num),exposure_unit _ _,obs,gain⟩,?_⟩,r,g₁,g₂,obs,gain,?_,?_⟩
  · intro k hk
    rw [init] at hk
    have hh : b^2 ∈ Set.Icc (1/2) 1 := by norm_num [Set.mem_Icc,b,c,t]
    have bound := word_bound c t hct hh hk
    have val : sharp (b^2)=registeredGain := by norm_num [sharp,b,c,t,registeredGain]
    exact bound.trans val.le
  · intro i ne
    fin_cases i <;> norm_num [exposure] at *
  · norm_num [exposure]

/-- Every word menu uses the physical endpoint of its finite gate sequence. At the
registered spin six two-gate settings of equal positive exposure attain the all-word optimum. -/
def nativeWordLaw (read : Observation → ℝ) : Prop :=
  IsGreatest {g : ℝ | measuredWordGain (PairedHopfSupport.spin : ℍ[ℝ]) g read} registeredGain ∧
  ∃ (r : Fin 6 → Ray) (a b : Fin 6 → Gate),
      (∀ i, observe [a i,b i] (PairedHopfSupport.spin : ℍ[ℝ])=imaginary (coords (r i))) ∧
      measuredGain (fun _ => 1/6) r registeredGain read

/-- The best arbitrary-length gate-word menu is attained by six equally weighted two-gate
settings. Its squared Frobenius gain is 32016868278998400/1151936657823500641. -/
theorem registered_word_exposure : nativeWordLaw reading := by
  have law := registered_seven_exposure
  refine ⟨law.1,?_⟩
  obtain ⟨r,a,b,obs,gain,first,last⟩ := law.2
  refine ⟨fun i => r i.castSucc,fun i => a i.castSucc,fun i => b i.castSucc,
    fun i => obs i.castSucc,?_⟩
  intro H
  have h := gain H
  rw [Fin.sum_univ_castSucc] at h
  have endWeight : exposure (2/3) (1/3) (Fin.last 6)=0 := last
  rw [endWeight,zero_mul,add_zero] at h
  simpa only [fun i : Fin 6 => first i.castSucc (Fin.castSucc_ne_last i)] using h

end D5.S3.Geometry.UnitQuaternions.NativePlaneExposure
