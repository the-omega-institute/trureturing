/- GID: D5/S3/Geometry/UnitQuaternions/FourthAzimuthalTransfer
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/FourthAzimuthalTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact worst-direction energy at a prescribed fourth azimuthal moment is attained with at most eight directions. -/
import Mathlib.Tactic
import D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.FourthAzimuthalTransfer

open Finset
open D5.S3.Geometry.UnitQuaternions.DirectionalIntensityFrame

/-- Multiply the physical squared transfer by the reciprocal of the smaller group weight.
The coordinates are the two transverse root-mean-square lengths with the larger one
weighted by the square root of the mass ratio. -/
def attainable (R g : ℝ) : Prop :=
  ∃ x ∈ Set.Icc 0 R, ∃ y ∈ Set.Icc 0 1,
    g ≤ x * (R - x) + y * (1 - y) ∧ 2 * g ≤ x ^ 2 ∧ 2 * g ≤ y ^ 2

/-- The two square menus are optimally balanced until the smaller group reaches the equator. -/
private theorem optimal_balanced {R : ℝ} (hR : 1 ≤ R) (hcap : R ≤ 3 / 2) :
    IsGreatest {g : ℝ | attainable R g} (2 * (1 + R) ^ 2 / 25) := by
  let c := 2 * (1 + R) / 5
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have h1 : c ≤ 1 := by dsimp [c]; linarith
  have hcR : c ≤ R := by dsimp [c]; linarith
  have hmidR : R ≤ 2 * c := by dsimp [c]; linarith
  have hmid1 : 1 ≤ 2 * c := by dsimp [c]; linarith
  have hsq : c ^ 2 = 2 * (2 * (1 + R) ^ 2 / 25) := by dsimp [c]; ring
  have htrace : c * (R - c) + c * (1 - c) = 2 * (1 + R) ^ 2 / 25 := by
    dsimp [c]; ring
  constructor
  · exact ⟨c, ⟨hc, hcR⟩, c, ⟨hc, h1⟩, htrace.ge, hsq.ge, hsq.ge⟩
  · rintro g ⟨x, hx, y, hy, hax, htan, htan'⟩
    by_contra! hg
    have hcx : c < x := by
      by_contra! h
      have bound := mul_self_le_mul_self hx.1 h
      nlinarith only [bound, htan, hsq, hg]
    have hcy : c < y := by
      by_contra! h
      have bound := mul_self_le_mul_self hy.1 h
      nlinarith only [bound, htan', hsq, hg]
    have ax := mul_nonneg (sub_nonneg.mpr hcx.le) (show 0 ≤ x + c - R by linarith)
    have ay := mul_nonneg (sub_nonneg.mpr hcy.le) (show 0 ≤ y + c - 1 by linarith)
    nlinarith only [ax, ay, htrace, hax, hg]

/-- Past the equatorial transition the smaller angular mass alone fixes the best transfer. -/
private theorem optimal_equatorial {R : ℝ} (hR : 3 / 2 ≤ R) :
    IsGreatest {g : ℝ | attainable R g} (1 / 2) := by
  constructor
  · refine ⟨1, ⟨by norm_num, by linarith⟩, 1, ⟨by norm_num, le_rfl⟩, ?_, ?_, ?_⟩
    · linarith
    · norm_num
    · norm_num
  · rintro g ⟨_, _, y, hy, _, _, h⟩
    have b := mul_self_le_mul_self hy.1 hy.2
    nlinarith only [h, b]

/-- A positive mass split can be compressed to its transverse root-mean-square length.
This preserves its diagonal second moment and increases its allowed axial trace. -/
private theorem compress_group {n : ℕ} (w u : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, u i ∈ Set.Icc 0 1) {q R : ℝ} (hq : 0 < q) (hR : 0 ≤ R)
    (mass : ∑ i, w i = q * R ^ 2) :
    ∃ x ∈ Set.Icc 0 R, (∑ i, w i * (u i) ^ 2) = q * x ^ 2 ∧
      (∑ i, w i * u i) ≤ q * R * x := by
  let s := ∑ i, w i * (u i) ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  let x := Real.sqrt (s / q)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hxs : x ^ 2 = s / q := Real.sq_sqrt (div_nonneg hs hq.le)
  have hxx : s = q * x ^ 2 := by rw [hxs]; field_simp
  have cap : s ≤ q * R ^ 2 := by
    rw [← mass]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hw i)
      (by nlinarith only [mul_nonneg (hu i).1 (sub_nonneg.mpr (hu i).2), (hu i).2])
  have xr : x ≤ R := by
    have hle : x ^ 2 ≤ R ^ 2 := (mul_le_mul_iff_right₀ hq).mp (hxx ▸ cap)
    exact (sq_le_sq₀ hx hR).mp hle
  have cs : (∑ i, w i * u i) ^ 2 ≤ (∑ i, w i) * s := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
      (f := w) (g := fun i => w i * (u i) ^ 2)
    · exact fun i _ => hw i
    · exact fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    · intro i _
      apply le_of_eq
      ring
  have bound : (∑ i, w i * u i) ^ 2 ≤ (q * R * x) ^ 2 := by
    rw [mass,hxx] at cs
    convert cs using 1
    ring
  exact ⟨x,⟨hx,xr⟩,hxx,(sq_le_sq₀ (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (hu i).1) (by positivity)).mp bound⟩

/-- Any split finite menu satisfying the three diagonal response bounds produces
a feasible scaled transfer in the two-latitude optimization. -/
private theorem reduce_split_menu {n : ℕ} (P Q u : Fin n → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i) (hu : ∀ i, u i ∈ Set.Icc 0 1)
    {q R g : ℝ} (hq : 0 < q) (hR : 0 ≤ R)
    (mP : ∑ i, P i = q * R ^ 2) (mQ : ∑ i, Q i = q)
    (ax : g ≤ ∑ i, (P i + Q i) * u i * (1 - u i))
    (tx : 2 * g ≤ ∑ i, P i * (u i) ^ 2) (ty : 2 * g ≤ ∑ i, Q i * (u i) ^ 2) :
    attainable R (g / q) := by
  obtain ⟨x, hx, xs, xm⟩ := compress_group P u hP hu hq hR mP
  obtain ⟨y, hy, ys, ym⟩ := compress_group Q u hQ hu hq (R := 1) (by norm_num)
    (by simpa using mQ)
  have decomp : (∑ i, (P i + Q i) * u i * (1 - u i)) =
      (∑ i, P i * u i) + (∑ i, Q i * u i) -
      (∑ i, P i * (u i) ^ 2) - (∑ i, Q i * (u i) ^ 2) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨x, hx, y, hy, (div_le_iff₀ hq).mpr ?_, ?_, ?_⟩
  · rw [decomp, xs, ys] at ax
    nlinarith only [ax, xm, ym]
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hq).mpr
    nlinarith only [tx, xs]
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hq).mpr
    nlinarith only [ty, ys]

def transverse (r : Ray) := r.b ^ 2 + r.c ^ 2

/-- Angular splitting on a meridian specified in the instrument frame, with arbitrary
label at the axial pole. Away from that pole this is the squared double-angle cosine. -/
def share (r : Ray) (pole : ℝ) :=
  if transverse r = 0 then pole else (r.b ^ 2 - r.c ^ 2) ^ 2 / transverse r ^ 2

private theorem share_laws (r : Ray) (pole : ℝ) (hp : pole ∈ Set.Icc 0 1) :
    share r pole ∈ Set.Icc 0 1 ∧
    share r pole * transverse r ^ 2 = (r.b ^ 2 - r.c ^ 2) ^ 2 ∧
    (1 - share r pole) * transverse r ^ 2 = (2 * r.b * r.c) ^ 2 := by
  have identity : transverse r ^ 2 = (r.b ^ 2 - r.c ^ 2) ^ 2 + (2*r.b*r.c) ^ 2 := by
    dsimp [transverse]; ring
  by_cases h : transverse r = 0
  · rw [h] at identity
    have left : (r.b ^ 2 - r.c ^ 2) ^ 2 = 0 := by
      nlinarith only [identity, sq_nonneg (r.b ^ 2-r.c ^ 2), sq_nonneg (2*r.b*r.c)]
    have right : (2 * r.b * r.c) ^ 2 = 0 := by nlinarith only [identity, left]
    simpa [share, h, left, right] using hp
  · have pos : 0 < transverse r ^ 2 := sq_pos_of_ne_zero h
    have hs : share r pole * transverse r ^ 2 = (r.b ^ 2 - r.c ^ 2) ^ 2 := by
      simp [share,h,ne_of_gt pos]
    refine ⟨⟨?_,?_⟩,hs,?_⟩
    · have hr : share r pole = (r.b ^ 2 - r.c ^ 2) ^ 2 / transverse r ^ 2 := by simp [share,h]
      rw [hr]
      positivity
    · have hr : share r pole = (r.b ^ 2 - r.c ^ 2) ^ 2 / transverse r ^ 2 := by simp [share,h]
      rw [hr,div_le_one pos]
      nlinarith only [identity,sq_nonneg (2*r.b*r.c)]
    · nlinarith only [identity,hs]

/-- With the angular split evaluated on the actual ray, every guaranteed physical gain
satisfies the reduced frontier inequalities. The smaller mass is strictly positive. -/
private theorem physical_reduction {n : ℕ} (w : Fin n → ℝ) (r : Fin n → Ray) (pole : Fin n → ℝ)
    (hp : ∀ i, pole i ∈ Set.Icc 0 1) (hw : ∀ i, 0 ≤ w i)
    {q R g : ℝ} (hq : 0 < q) (hR : 0 ≤ R)
    (major : ∑ i, w i * share (r i) (pole i) = q * R ^ 2)
    (minor : ∑ i, w i * (1-share (r i) (pole i)) = q)
    (bound : guarantee w r g) : attainable R (g/q) := by
  let P (i : Fin n) := w i * share (r i) (pole i)
  let Q (i : Fin n) := w i * (1-share (r i) (pole i))
  let u (i : Fin n) := transverse (r i)
  have sh (i : Fin n) := share_laws (r i) (pole i) (hp i)
  apply reduce_split_menu P Q u
    (fun i => mul_nonneg (hw i) (sh i).1.1)
    (fun i => mul_nonneg (hw i) (sub_nonneg.mpr (sh i).1.2))
    (fun i => ⟨by dsimp [u,transverse]; positivity, by
      dsimp [u,transverse]; nlinarith only [(r i).unit,sq_nonneg (r i).a]⟩) hq hR major minor
  · let ex : Contrast := ⟨1,0,0,0⟩
    let ey : Contrast := ⟨0,1,0,0⟩
    have hx := bound ex
    have hy := bound ey
    norm_num [ex,ey,frob,intensity] at hx hy
    have eq : (∑ i, w i * ((r i).a*(r i).b+(r i).b*(r i).a)^2) +
        (∑ i, w i * ((r i).a*(r i).c+(r i).c*(r i).a)^2) =
        4 * ∑ i, (P i + Q i) * u i * (1-u i) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [P,Q,u,transverse]
      linear_combination 4*w i*((r i).b^2+(r i).c^2)*(r i).unit
    linarith only [hx,hy,eq]
  · let eu : Contrast := ⟨0,0,1,0⟩
    have hu := bound eu
    convert hu using 1
    · norm_num [eu,frob]; ring
    · apply Finset.sum_congr rfl
      intro i _
      dsimp [P,u]
      rw [mul_assoc,(sh i).2.1]
      dsimp [eu,intensity]
      ring
  · let ev : Contrast := ⟨0,0,0,1⟩
    have hv := bound ev
    convert hv using 1
    · norm_num [ev,frob]; ring
    · apply Finset.sum_congr rfl
      intro i _
      dsimp [Q,u]
      rw [mul_assoc,(sh i).2.2]
      dsimp [ev,intensity]
      ring

def turn (r : Ray) : Ray where
  a := r.a
  b := -r.c
  c := r.b
  unit := by nlinarith only [r.unit]

def square (r : Ray) : Fin 4 → Ray := ![r,turn r,turn (turn r),turn (turn (turn r))]

def face (u : ℝ) (hu : u ∈ Set.Icc 0 1) : Ray where
  a := √(1-u)
  b := √u
  c := 0
  unit := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hu.2), Real.sq_sqrt hu.1]
    ring

def diagonal (v : ℝ) (hv : v ∈ Set.Icc 0 1) : Ray where
  a := √(1-v)
  b := √(v/2)
  c := √(v/2)
  unit := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hv.2), Real.sq_sqrt (by linarith [hv.1])]
    ring

/-- In the orbit of four quarter-turns the axis-tangent cross terms cancel. -/
private theorem square_sum (r : Ray) (h : Contrast) :
    (∑ i, (intensity (square r i) h)^2) =
    4 * (2*r.a^2*(r.b^2+r.c^2)*(h.x^2+h.y^2) +
      ((r.b^2-r.c^2)*h.u+2*r.b*r.c*h.v)^2) := by
  simp [Fin.sum_univ_succ,square,turn,intensity]
  ring

def eightRays (u v : ℝ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) : Fin 8 → Ray :=
  Fin.append (square (face u hu)) (square (diagonal v hv))

def eightWeights (p q : ℝ) : Fin 8 → ℝ :=
  Fin.append (fun _ : Fin 4 => p/4) (fun _ : Fin 4 => q/4)

private theorem two_square_energy (p q u v : ℝ) (hu : u ∈ Set.Icc 0 1)
    (hv : v ∈ Set.Icc 0 1) (h : Contrast) :
    (∑ i, eightWeights p q i * (intensity (eightRays u v hu hv i) h)^2) =
    2*(p*u*(1-u)+q*v*(1-v))*(h.x^2+h.y^2) + p*u^2*h.u^2+q*v^2*h.v^2 := by
  rw [Fin.sum_univ_add (a := 4) (b := 4)]
  simp only [eightWeights,eightRays,Fin.append_left,Fin.append_right,← Finset.mul_sum,
    square_sum,face,diagonal]
  rw [Real.sq_sqrt (sub_nonneg.mpr hu.2), Real.sq_sqrt hu.1,
      Real.sq_sqrt (sub_nonneg.mpr hv.2), Real.sq_sqrt (by linarith [hv.1] : 0 ≤ v/2)]
  have hvv := Real.mul_self_sqrt (by linarith [hv.1] : 0 ≤ v/2)
  linear_combination 4*q*h.v^2 * ((Real.sqrt (v/2))^2+v/2) * hvv

private theorem two_square_guarantee (p q u v g : ℝ) (hu : u ∈ Set.Icc 0 1)
    (hv : v ∈ Set.Icc 0 1) (ax : g ≤ p*u*(1-u)+q*v*(1-v))
    (tx : 2*g ≤ p*u^2) (ty : 2*g ≤ q*v^2) :
    guarantee (eightWeights p q) (eightRays u v hu hv) g := by
  intro h
  rw [two_square_energy]
  dsimp [frob]
  have a := mul_nonneg (sub_nonneg.mpr ax) (add_nonneg (sq_nonneg h.x) (sq_nonneg h.y))
  have b := mul_nonneg (sub_nonneg.mpr tx) (sq_nonneg h.u)
  have c := mul_nonneg (sub_nonneg.mpr ty) (sq_nonneg h.v)
  nlinarith only [a,b,c]

def eightPoles : Fin 8 → ℝ :=
  Fin.append (fun _ : Fin 4 => 1) (fun _ : Fin 4 => 0)

private theorem share_turn (r : Ray) (k : ℝ) : share (turn r) k = share r k := by
  simp only [share,turn,transverse,neg_sq]
  rw [add_comm (r.c^2) (r.b^2)]
  have h : (r.c^2-r.b^2)^2=(r.b^2-r.c^2)^2 := by ring
  rw [h]
  rfl

private theorem share_orbit (r : Ray) (k : ℝ) (i : Fin 4) :
    share (square r i) k = share r k := by
  fin_cases i <;> simp [square,share_turn]

private theorem face_share (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    share (face u hu) 1=1 := by
  simp [share,transverse,face,Real.sq_sqrt hu.1]

private theorem diagonal_share (v : ℝ) (hv : v ∈ Set.Icc 0 1) :
    share (diagonal v hv) 0=0 := by
  simp [share,transverse,diagonal]

private theorem split_eight (p q u v : ℝ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    (∑ i, eightWeights p q i * share (eightRays u v hu hv i) (eightPoles i)) = p ∧
    (∑ i, eightWeights p q i * (1-share (eightRays u v hu hv i) (eightPoles i))) = q := by
  constructor <;> rw [Fin.sum_univ_add (a := 4) (b := 4)]
  all_goals simp only [eightWeights,eightRays,eightPoles,Fin.append_left,Fin.append_right,share_orbit,
    face_share,diagonal_share]
  all_goals (norm_num; ring)

def menuGain (q R g : ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (r : Fin n → Ray) (k : Fin n → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∀ i, k i ∈ Set.Icc 0 1) ∧
    (∑ i, w i * share (r i) (k i)) = q*R^2 ∧
    (∑ i, w i * (1-share (r i) (k i))) = q ∧ guarantee w r g

/-- Exact physical attainability on the real fourth-moment section in a calibrated frame. -/
private theorem menuGain_iff {q R g : ℝ} (hq : 0 < q) (hR : 0 < R) :
    menuGain q R g ↔ attainable R (g/q) := by
  constructor
  · rintro ⟨n,w,r,k,hw,hk,maj,minor,bd⟩
    exact physical_reduction w r k hk hw hq hR.le maj minor bd
  · rintro ⟨x,hx,y,hy,ax,tx,ty⟩
    have hx' : x/R ∈ Set.Icc 0 1 := ⟨div_nonneg hx.1 hR.le,(div_le_one hR).mpr hx.2⟩
    let p := q*R^2
    have hs := split_eight p q (x/R) y hx' hy
    refine ⟨8, eightWeights p q, eightRays (x/R) y hx' hy, eightPoles, ?_, ?_,
      hs.1, hs.2, two_square_guarantee p q (x/R) y g hx' hy ?_ ?_ ?_⟩
    · intro i
      refine Fin.addCases (m := 4) (n := 4) (motive := fun j => 0 ≤ eightWeights p q j) ?_ ?_ i
      · intro j
        simp only [eightWeights,Fin.append_left]
        dsimp [p]
        positivity
      · intro j
        simp only [eightWeights,Fin.append_right]
        positivity
    · intro i
      refine Fin.addCases (m := 4) (n := 4) (motive := fun j => eightPoles j ∈ Set.Icc 0 1) ?_ ?_ i
      · intro j; norm_num [eightPoles,Fin.append_left,Set.mem_Icc]
      · intro j
        simp only [eightPoles,Fin.append_right]
        norm_num [Set.mem_Icc]
    · have a := (div_le_iff₀ hq).mp ax
      dsimp [p]
      field_simp [ne_of_gt hR]
      nlinarith only [mul_nonneg (sub_nonneg.mpr a) hR.le,
        mul_nonneg (sub_nonneg.mpr a) (sq_nonneg R), a]
    · have h : 2*g/q ≤ x^2 := by simpa only [mul_div_assoc] using tx
      have a := (div_le_iff₀ hq).mp h
      dsimp [p]
      have eq : q*R^2*(x/R)^2=q*x^2 := by field_simp
      rw [eq]
      linarith
    · have h : 2*g/q ≤ y^2 := by simpa only [mul_div_assoc] using ty
      have a := (div_le_iff₀ hq).mp h
      linarith

def minorMass (R : ℝ) := 1/(1+R^2)
def fourth (R : ℝ) := (R^2-1)/(R^2+1)
def envelope (M : ℝ) := if M ≤ 5/13 then 2*(1+√(1-M^2))/25 else (1-M)/4

private theorem scale_frontier {q R L : ℝ} (hq : 0 < q) (hR : 0 < R)
    (h : IsGreatest {g : ℝ | attainable R g} L) :
    IsGreatest {g : ℝ | menuGain q R g} (q*L) := by
  constructor
  · apply (menuGain_iff hq hR).mpr
    simpa [ne_of_gt hq] using h.1
  · intro g hg
    have b := h.2 ((menuGain_iff hq hR).mp hg)
    have a := (div_le_iff₀ hq).mp b
    linarith only [a]

private theorem sharp_menu {R : ℝ} (hR : 1 ≤ R) :
    IsGreatest {g : ℝ | menuGain (minorMass R) R g} (envelope (fourth R)) := by
  have pos : 0 < R := by linarith
  have norm : 0 < R^2+1 := by positivity
  have qpos : 0 < minorMass R := by dsimp [minorMass]; positivity
  have cross : fourth R ≤ 5/13 ↔ R ≤ 3/2 := by
    rw [fourth,div_le_iff₀ norm]
    constructor
    · intro h
      by_contra! h'
      have a := mul_pos (show 0 < R-3/2 by linarith) (show 0 < R+3/2 by linarith)
      nlinarith only [h,a]
    · intro h
      nlinarith only [mul_nonneg (show 0 ≤ 3/2-R by linarith) (show 0 ≤ 3/2+R by linarith)]
  by_cases small : R ≤ 3/2
  · have a := scale_frontier qpos pos (optimal_balanced hR small)
    have rad : 1-(fourth R)^2=(2*R/(R^2+1))^2 := by
      dsimp [fourth]
      field_simp
      ring
    have root : √(1-(fourth R)^2)=2*R/(R^2+1) := by
      rw [rad,Real.sqrt_sq (by positivity)]
    have val : envelope (fourth R)=minorMass R*(2*(1+R)^2/25) := by
      unfold envelope
      split_ifs with test
      · rw [root]
        dsimp [minorMass]
        field_simp
        ring
      · exact (test (cross.mpr small)).elim
    rwa [val]
  · have a := scale_frontier qpos pos (optimal_equatorial (le_of_not_ge small))
    have val : envelope (fourth R) = minorMass R*(1/2) := by
      unfold envelope
      split_ifs with test
      · exact (small (cross.mp test)).elim
      · dsimp [minorMass,fourth]
        field_simp
        ring
    rwa [val]

/-- Every prescribed magnitude below one is represented by the positive two-mass chart. -/
private theorem ratio_of_moment {M : ℝ} (h0 : 0 ≤ M) (h1 : M < 1) :
    ∃ R : ℝ, 1 ≤ R ∧ fourth R = M := by
  let R := √((1+M)/(1-M))
  have hpos : 0 < 1-M := by linarith
  have hsq : R^2=(1+M)/(1-M) := Real.sq_sqrt (by positivity)
  have lower : 1 ≤ R := by
    have a : 1 ≤ (1+M)/(1-M) := (le_div_iff₀ hpos).mpr (by linarith)
    exact (sq_le_sq₀ (by norm_num : 0 ≤ (1:ℝ)) (Real.sqrt_nonneg _)).mp (by nlinarith)
  refine ⟨R,lower,?_⟩
  dsimp [fourth]
  rw [hsq]
  field_simp
  ring

/-- If all the angular split mass is in one tangent class, the other contrast is blind. -/
private theorem zero_minor_upper {n : ℕ} (w : Fin n → ℝ) (r : Fin n → Ray) (k : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, k i ∈ Set.Icc 0 1)
    (zero : ∑ i, w i * (1-share (r i) (k i)) = 0) {g : ℝ}
    (bound : guarantee w r g) : g ≤ 0 := by
  have h := bound ev
  have facts i := share_laws (r i) (k i) (hk i)
  have nonneg (i : Fin n) : 0 ≤ w i*(1-share (r i) (k i)) :=
    mul_nonneg (hw i) (sub_nonneg.mpr (facts i).1.2)
  have each (i : Fin n) : w i*(1-share (r i) (k i))=0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonneg i)).mp zero i (Finset.mem_univ i)
  have gone (i : Fin n) : w i*(intensity (r i) ev)^2=0 := by
    have base : intensity (r i) ev = 2*(r i).b*(r i).c := by dsimp [intensity,ev]; ring
    rw [base,← (facts i).2.2,← mul_assoc,each,zero_mul]
  simp only [gone,Finset.sum_const_zero] at h
  norm_num [ev,frob] at h
  linarith

private theorem unit_coords (s : ℂ) (hs : ‖s‖=1) : s.re^2+s.im^2=1 := by
  have h := Complex.sq_norm s
  rw [hs] at h
  simpa [Complex.normSq_apply, pow_two] using h.symm

def rotate (s : ℂ) (hs : ‖s‖=1) (r : Ray) : Ray where
  a := r.a
  b := s.re*r.b-s.im*r.c
  c := s.im*r.b+s.re*r.c
  unit := by linear_combination r.unit+(r.b^2+r.c^2)*unit_coords s hs

def pull (s : ℂ) (h : Contrast) : Contrast where
  x := s.re*h.x+s.im*h.y
  y := s.re*h.y-s.im*h.x
  u := (s.re^2-s.im^2)*h.u+2*s.re*s.im*h.v
  v := (s.re^2-s.im^2)*h.v-2*s.re*s.im*h.u

private theorem rotate_guarantee {n : ℕ} (w : Fin n → ℝ) (r : Fin n → Ray) {g : ℝ}
    (b : guarantee w r g) (s : ℂ) (hs : ‖s‖=1) :
    guarantee w (fun i => rotate s hs (r i)) g := by
  intro h
  have f : frob (pull s h)=frob h := by
    dsimp [frob,pull]
    linear_combination 2*((h.x^2+h.y^2)+(s.re^2+s.im^2+1)*(h.u^2+h.v^2))*unit_coords s hs
  have scan (i : Fin n) : intensity (rotate s hs (r i)) h = intensity (r i) (pull s h) := by
    dsimp [intensity,rotate,pull]
    ring
  simpa only [scan,f] using (b (pull s h))

/-- The axial pole carries a chosen fourth-phase label. Away from the pole it is read
from the transverse vector itself. -/
def phase4 (r : Ray) (k : ℂ) : ℂ :=
  if transverse r=0 then k else (⟨r.b,r.c⟩ : ℂ)^4 / (transverse r : ℂ)^2

private theorem phase4_rotation (s : ℂ) (hs : ‖s‖=1) (r : Ray) (k : ℂ) :
    phase4 (rotate s hs r) (s^4*k)=s^4*phase4 r k := by
  have t : transverse (rotate s hs r)=transverse r := by
    dsimp [transverse,rotate]
    linear_combination (r.b^2+r.c^2)*unit_coords s hs
  have z : (⟨(rotate s hs r).b,(rotate s hs r).c⟩ : ℂ)=s*(⟨r.b,r.c⟩ : ℂ) := by
    apply Complex.ext
    · rw [Complex.mul_re]
      rfl
    · rw [Complex.mul_im]
      dsimp [rotate]
      ring
  unfold phase4
  rw [t,z]
  split_ifs <;> ring

/-- A fourth root of the opposite argument places the weighted moment on the
nonnegative real axis, including the zero moment. -/
private theorem align_complex (m : ℂ) : ∃ s : ℂ, ‖s‖=1 ∧ s^4*m=(‖m‖:ℂ) := by
  let s := Complex.exp ((-(m.arg/4):ℝ)*Complex.I)
  refine ⟨s,Complex.norm_exp_ofReal_mul_I _,?_⟩
  have ident : s^4 * Complex.exp ((m.arg:ℂ)*Complex.I)=1 := by
    dsimp [s]
    rw [← Complex.exp_nat_mul,← Complex.exp_add]
    push_cast
    convert Complex.exp_zero using 1
    congr 1
    ring
  calc
    s^4*m = (‖m‖:ℂ)*(s^4*Complex.exp ((m.arg:ℂ)*Complex.I)) := by
      rw [← mul_assoc,mul_comm (‖m‖:ℂ) (s^4),mul_assoc,Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by rw [ident,mul_one]

/-- A pole's azimuth is supplied by the instrument. -/
def moment {n : ℕ} (w : Fin n → ℝ) (r : Fin n → Ray) (k : Fin n → ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * phase4 (r i) (k i)

private theorem moment_rotation {n : ℕ} (w : Fin n → ℝ) (r : Fin n → Ray) (k : Fin n → ℂ)
    (s : ℂ) (hs : ‖s‖ = 1) :
    moment w (fun i => rotate s hs (r i)) (fun i => s^4 * k i) = s^4 * moment w r k := by
  unfold moment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [phase4_rotation]
  ring

private theorem phase4_share (r : Ray) (k : ℂ) :
    (phase4 r k).re = 2 * share r ((1+k.re)/2) - 1 := by
  by_cases h : transverse r = 0
  · simp [phase4, share, h]
    ring
  · simp only [phase4, share, ite_eq_right h, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
    field_simp [h]
    dsimp [transverse]
    ring

private theorem moment_real {n : ℕ} (w : Fin n → ℝ) (r : Fin n → Ray) (k : Fin n → ℂ)
    (total : ∑ i, w i = 1) :
    (moment w r k).re = 2 * (∑ i, w i * share (r i) ((1+(k i).re)/2)) - 1 := by
  unfold moment
  rw [Complex.re_sum, Finset.mul_sum]
  conv_rhs => rhs; rw [← total]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, phase4_share]
  ring

/-- An arbitrary azimuthal fourth moment bounds the guaranteed intensity response.
The phase labels at the poles rotate with the instrument. -/
private theorem arbitrary_frame_upper {n : ℕ} (w : Fin n → ℝ) (r : Fin n → Ray) (k : Fin n → ℂ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (hk : ∀ i, ‖k i‖ ≤ 1)
    {g : ℝ} (bound : guarantee w r g) : g ≤ envelope ‖moment w r k‖ := by
  let M := ‖moment w r k‖
  obtain ⟨s, hs, align⟩ := align_complex (moment w r k)
  let rays i := rotate s hs (r i)
  let labels i := s^4 * k i
  let poles i := (1+(labels i).re)/2
  have hp (i) : poles i ∈ Set.Icc 0 1 := by
    have hn : ‖labels i‖ ≤ 1 := by simpa [labels, norm_mul, norm_pow, hs] using hk i
    obtain ⟨hl,hu⟩ := abs_le.mp ((Complex.abs_re_le_norm (labels i)).trans hn)
    exact ⟨by dsimp [poles]; linarith, by dsimp [poles]; linarith⟩
  have aligned : moment w rays labels = (M : ℂ) := (moment_rotation w r k s hs).trans align
  have major := moment_real w rays labels total
  rw [aligned, Complex.ofReal_re] at major
  change M = 2 * (∑ i, w i * share (rays i) (poles i)) - 1 at major
  have complement : (∑ i, w i * (1-share (rays i) (poles i))) =
      1 - ∑ i, w i * share (rays i) (poles i) := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib,total]
  have minor0 : 0 ≤ ∑ i, w i * (1-share (rays i) (poles i)) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw i) (sub_nonneg.mpr (share_laws (rays i) (poles i) (hp i)).1.2)
  have rot := rotate_guarantee w r bound s hs
  change guarantee w rays g at rot
  change g ≤ envelope M
  by_cases small : M < 1
  · obtain ⟨R, hr, hf⟩ := ratio_of_moment (norm_nonneg _) small
    change fourth R = M at hf
    have p : minorMass R * R^2 = (1 + fourth R)/2 := by
      dsimp [minorMass,fourth]
      field_simp
      ring
    have q : minorMass R = (1-fourth R)/2 := by
      dsimp [minorMass,fourth]
      field_simp
      ring
    rw [← hf]
    apply (sharp_menu hr).2
    refine ⟨n,w,rays,poles,hw,hp,?_,?_,rot⟩
    · rw [p,hf]
      linarith only [major]
    · rw [q,hf]
      linarith only [major,complement]
  · have he : M = 1 := by linarith only [small,major,complement,minor0]
    have blind := zero_minor_upper w rays poles hw hp (by linarith only [major,he,complement]) rot
    rw [he]
    norm_num [envelope]
    exact blind

def eightLabels : Fin 8 → ℂ :=
  Fin.append (fun _ : Fin 4 => 1) (fun _ : Fin 4 => -1)

private theorem turn_phase (r : Ray) (k : ℂ) : phase4 (turn r) k = phase4 r k := by
  have same : transverse (turn r) = transverse r := by dsimp [transverse,turn]; ring
  have rotated : (⟨(turn r).b,(turn r).c⟩ : ℂ) = Complex.I * ⟨r.b,r.c⟩ := by
    apply Complex.ext <;> simp [turn,Complex.mul_re,Complex.mul_im]
  simp only [phase4,same,rotated,mul_pow,Complex.I_pow_four,one_mul]

private theorem square_phase (r : Ray) (k : ℂ) (i : Fin 4) :
    phase4 (square r i) k = phase4 r k := by
  fin_cases i <;> simp [square,turn_phase]

private theorem face_phase (u : ℝ) (hu : u ∈ Set.Icc 0 1) : phase4 (face u hu) 1 = 1 := by
  by_cases hz : transverse (face u hu) = 0
  · simp [phase4,hz]
  · simp only [phase4,ite_eq_right hz]
    apply (div_eq_iff (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz))).mpr
    apply Complex.ext <;>
      simp [face,transverse,pow_succ,Complex.mul_re,Complex.mul_im]
    ring

private theorem diag_phase (v : ℝ) (hv : v ∈ Set.Icc 0 1) :
    phase4 (diagonal v hv) (-1) = -1 := by
  by_cases hz : transverse (diagonal v hv) = 0
  · simp [phase4,hz]
  · simp only [phase4,ite_eq_right hz]
    apply (div_eq_iff (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz))).mpr
    apply Complex.ext <;>
      simp [diagonal,transverse,pow_succ,Complex.mul_re,Complex.mul_im]
    ring

private theorem eight_moment (p q u v : ℝ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    moment (eightWeights p q) (eightRays u v hu hv) eightLabels = ((p-q : ℝ) : ℂ) := by
  unfold moment
  rw [Fin.sum_univ_add (a := 4) (b := 4)]
  simp only [eightWeights,eightRays,eightLabels,Fin.append_left,Fin.append_right,
    square_phase,face_phase,diag_phase]
  norm_num
  ring

/-- The support size is bounded by eight, including zero weights or repeated directions. -/
def realizes (z : ℂ) (g : ℝ) : Prop :=
  ∃ (w : Fin 8 → ℝ) (r : Fin 8 → Ray) (k : Fin 8 → ℂ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, ‖k i‖ = 1) ∧
    moment w r k = z ∧ guarantee w r g

private theorem two_latitudes {q R g : ℝ} (hq : 0 < q) (hr : 0 < R)
    (ok : attainable R (g/q)) :
    ∃ (u v : ℝ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1),
      guarantee (eightWeights (q*R^2) q) (eightRays u v hu hv) g := by
  obtain ⟨x,hx,y,hy,ax,tx,ty⟩ := ok
  have hu : x/R ∈ Set.Icc 0 1 := ⟨div_nonneg hx.1 hr.le, (div_le_one hr).mpr hx.2⟩
  refine ⟨x/R,y,hu,hy,two_square_guarantee _ _ _ _ _ hu hy ?_ ?_ ?_⟩
  · have a := (div_le_iff₀ hq).mp ax
    have eq : q*R^2*(x/R)*(1-x/R) + q*y*(1-y) = (x*(R-x)+y*(1-y))*q := by
      field_simp
    rwa [eq]
  · have a : (2*g)/q ≤ x^2 := by simpa only [mul_div_assoc] using tx
    have eq : q*R^2*(x/R)^2 = x^2*q := by field_simp
    exact eq.symm ▸ (div_le_iff₀ hq).mp a
  · have a : (2*g)/q ≤ y^2 := by simpa only [mul_div_assoc] using ty
    simpa [mul_comm q] using (div_le_iff₀ hq).mp a

private theorem assembly (p q u v : ℝ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (total : p+q=1) {g : ℝ}
    (bd : guarantee (eightWeights p q) (eightRays u v hu hv) g) :
    realizes ((p-q : ℝ) : ℂ) g := by
  refine ⟨_,_,eightLabels,?_,?_,?_,eight_moment p q u v hu hv,bd⟩
  · intro i
    refine Fin.addCases (m := 4) (n := 4) (motive := fun j => 0 ≤ eightWeights p q j) ?_ ?_ i
    · intro j; simp only [eightWeights,Fin.append_left]; positivity
    · intro j; simp only [eightWeights,Fin.append_right]; positivity
  · rw [Fin.sum_univ_add (a := 4) (b := 4)]
    simp only [eightWeights,Fin.append_left,Fin.append_right]
    norm_num
    linarith
  · intro i
    refine Fin.addCases (m := 4) (n := 4) (motive := fun j => ‖eightLabels j‖ = 1) ?_ ?_ i
    · intro j; simp only [eightLabels,Fin.append_left,norm_one]
    · intro j; simp only [eightLabels,Fin.append_right,norm_neg,norm_one]

private theorem real_optimal {M : ℝ} (hm : 0 ≤ M) (hmax : M ≤ 1) :
    realizes (M : ℂ) (envelope M) := by
  rcases eq_or_lt_of_le hmax with he|small
  · subst M
    have h : (1:ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num,le_rfl⟩
    have bd := two_square_guarantee 1 0 1 1 0 h h (by norm_num) (by norm_num) (by norm_num)
    have e : envelope 1 = 0 := by norm_num [envelope]
    rw [e]
    simpa using assembly 1 0 1 1 h h (by norm_num) le_rfl (by norm_num) bd
  · obtain ⟨R,hr,hf⟩ := ratio_of_moment hm small
    have hpos : 0 < R := by linarith
    have hq : 0 < minorMass R := by dsimp [minorMass]; positivity
    have ok := (menuGain_iff hq hpos).mp (sharp_menu hr).1
    obtain ⟨u,v,hu,hv,bd⟩ := two_latitudes hq hpos ok
    have total : minorMass R * R^2 + minorMass R = 1 := by
      dsimp [minorMass]
      field_simp
      ring
    have diff : minorMass R * R^2 - minorMass R = fourth R := by
      dsimp [minorMass,fourth]
      field_simp
      ring
    have sat := assembly _ _ u v hu hv (mul_nonneg hq.le (sq_nonneg _)) hq.le total bd
    rwa [diff,hf] at sat

/-- Every fourth moment in the closed unit disk attains the arbitrary-frame envelope. -/
private theorem prescribed_moment (z : ℂ) (hz : ‖z‖ ≤ 1) : realizes z (envelope ‖z‖) := by
  obtain ⟨w,r,k,hw,ht,hk,hm,bd⟩ := real_optimal (norm_nonneg z) hz
  obtain ⟨s,hs,ha⟩ := align_complex z
  have inv : ‖s⁻¹‖ = 1 := by simp [hs]
  have nz : s ≠ 0 := by intro h; simp [h] at hs
  refine ⟨w,fun i => rotate s⁻¹ inv (r i), fun i => (s⁻¹)^4*k i, hw,ht,?_,?_,
    rotate_guarantee w r bd _ inv⟩
  · intro i; simp [norm_pow,hs,hk]
  · rw [moment_rotation,hm,← ha]
    field_simp

/-- Least squared intensity gain at a prescribed azimuthal fourth moment. Axial rays
carry a label in the closed unit disk. The attaining menus use unit labels. -/
def fourthMomentLaw (read : Observation → ℝ) : Prop :=
  (∀ {n : ℕ} (w : Fin n → ℝ) (r : Fin n → Ray) (k : Fin n → ℂ),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i, ‖k i‖ ≤ 1) →
      ∀ g, measuredGain w r g read → g ≤ envelope ‖moment w r k‖) ∧
  (∀ z : ℂ, ‖z‖ ≤ 1 → ∃ (w : Fin 8 → ℝ) (r : Fin 8 → Ray) (k : Fin 8 → ℂ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, ‖k i‖ = 1) ∧
    moment w r k = z ∧ measuredGain w r (envelope ‖z‖) read)

/-- The fourth-moment envelope is a sharp upper bound over all normalized menus.
Every complex moment in the closed unit disk is realized at the bound with at most eight rays. -/
theorem sharp_fourth_azimuthal_transfer : fourthMomentLaw reading :=
  ⟨fun w r k hw ht hk _ bd => arbitrary_frame_upper w r k hw ht hk bd,
    fun z hz => prescribed_moment z hz⟩

end D5.S3.Geometry.UnitQuaternions.FourthAzimuthalTransfer
