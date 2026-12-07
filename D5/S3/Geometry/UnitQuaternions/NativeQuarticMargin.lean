/- GID: D5/S3/Geometry/UnitQuaternions/NativeQuarticMargin
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/NativeQuarticMargin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The worst-direction fourth harmonic of three native probes has two optimizing families; any two probes share a blind direction. -/
import D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
import D5.S3.Geometry.WrappedGyroscope.SingleCalibrationShell

/-!
The Hamilton coordinate transport, the conjugate-quartic lower bound and the
integral common-kernel construction hold for variable real or integral inputs.
The strict-competitor argument uses integer directions to refute proposed uniform
lower bounds. Coordinates for each finite native address identify it with a color
and a free sign. The fiber counts follow from the general equivalence between an
unordered pair's oriented lifts and its orientation choices times independent
marks. The finite labels specify the measurement and its witness directions.
The actual sharp minimax classification and the common plane construction are
the mathematical conclusions classified under utility none.
-/

noncomputable section
open scoped Quaternion
namespace D5.S3.Geometry.UnitQuaternions.NativeQuarticMargin
open D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
open D5.S3.Geometry.WrappedGyroscope.SingleCalibrationShell (fourthX fourthY)
abbrev Triple (K : Type) := K × K × K

def mass {K : Type} [CommRing K] (n : Triple K) := n.1^2+n.2.1^2+n.2.2^2
private def dot {K : Type} [CommRing K] (a b : Triple K) := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
private def lift (a : Triple ℤ) : Triple ℝ := (a.1,a.2.1,a.2.2)
private def harmonic {K : Type} [CommRing K] (x y : K) :=
  438293520*fourthX x y+979711921*fourthY x y

private def forms : Fin 10 → Triple ℤ × Triple ℤ
  | 0 => ((-4,0,0),(0,0,4))
  | 1 => ((-2,-2,-2),(-2,2,2))
  | 2 => ((-2,-2,2),(2,-2,2))
  | 3 => ((0,-4,0),(0,0,0))
  | 4 => ((-4,0,0),(0,4,0))
  | 5 => ((0,0,-4),(0,0,0))
  | 6 => ((-2,-2,2),(-2,2,-2))
  | 7 => ((-4,0,0),(0,-4,0))
  | 8 => ((-2,-2,-2),(2,-2,-2))
  | _ => ((-4,0,0),(0,0,-4))

private def testDirection : Fin 16 → Triple ℤ
  | 0 => (1,-5,-5)
  | 1 => (1,5,5)
  | 2 => (1,-5,5)
  | 3 => (1,5,-5)
  | 4 => (1,-5,-2)
  | 5 => (1,-2,-5)
  | 6 => (1,-5,2)
  | 7 => (1,2,-5)
  | 8 => (4,-5,0)
  | 9 => (4,0,-5)
  | 10 => (4,0,5)
  | 11 => (4,5,0)
  | 12 => (4,-5,-3)
  | 13 => (4,-5,3)
  | 14 => (4,-3,-5)
  | _ => (4,-3,5)

private def mask : Fin 16 → Nat
  | 0 => 127
  | 1 => 1004
  | 2 => 890
  | 3 => 431
  | 4 => 615
  | 5 => 222
  | 6 => 867
  | 7 => 414
  | 8 => 933
  | 9 => 984
  | 10 => 159
  | 11 => 627
  | 12 => 229
  | 13 => 930
  | 14 => 604
  | _ => 283

private abbrev Color := Bool × Bool

/-- The sign left over after choosing a transverse color is a free bit. -/
private def addressParts : Address ≃ Color × Bool where
  toFun a := (if a.1 then a.2 else (a.2.2,!a.2.1),a.1)
  invFun z := (z.2,if z.2 then z.1 else (!z.1.2,z.1.1))
  left_inv := by rintro ⟨a,b,c⟩; cases a <;> simp
  right_inv := by rintro ⟨⟨b,c⟩,a⟩; cases a <;> simp

private def gateParts : Gate ≃ (Color × Color) × (Bool × Bool) where
  toFun g := (((addressParts g.1).1,(addressParts g.2).1),
    ((addressParts g.1).2,(addressParts g.2).2))
  invFun z := (addressParts.symm (z.1.1,z.2.1),addressParts.symm (z.1.2,z.2.2))
  left_inv := by intro g; simp
  right_inv := by intro z; simp

private def colorClass : Color × Color → Fin 10
  | ((true,true),(true,true)) => 0
  | ((true,true),(true,false)) => 1
  | ((true,true),(false,true)) => 2
  | ((true,true),(false,false)) => 3
  | ((true,false),(true,true)) => 1
  | ((true,false),(true,false)) => 4
  | ((true,false),(false,true)) => 5
  | ((true,false),(false,false)) => 6
  | ((false,true),(true,true)) => 2
  | ((false,true),(true,false)) => 5
  | ((false,true),(false,true)) => 7
  | ((false,true),(false,false)) => 8
  | ((false,false),(true,true)) => 3
  | ((false,false),(true,false)) => 6
  | ((false,false),(false,true)) => 8
  | ((false,false),(false,false)) => 9

private def turnTable : Fin 64 → Fin 4
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | 3 => 3
  | 4 => 1
  | 5 => 2
  | 6 => 0
  | 7 => 3
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 3
  | 12 => 1
  | 13 => 2
  | 14 => 1
  | 15 => 1
  | 16 => 0
  | 17 => 2
  | 18 => 0
  | 19 => 3
  | 20 => 1
  | 21 => 2
  | 22 => 3
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 2
  | 36 => 0
  | 37 => 1
  | 38 => 0
  | 39 => 0
  | 40 => 2
  | 41 => 2
  | 42 => 2
  | 43 => 2
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 0
  | 49 => 1
  | 50 => 3
  | 51 => 2
  | 52 => 0
  | 53 => 1
  | 54 => 3
  | 55 => 2
  | 56 => 3
  | 57 => 1
  | 58 => 3
  | 59 => 2
  | 60 => 0
  | 61 => 1
  | 62 => 2
  | _ => 2
private def bit (b : Bool) : Nat := if b then 0 else 1
private def addrIndex (a : Address) := 4*bit a.1+2*bit a.2.1+bit a.2.2
private def gateIndex (g : Gate) : Fin 64 := ⟨8*addrIndex g.1+addrIndex g.2, by
  obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ := g
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide⟩

/-- Index of the transverse row pair up to a quarter turn, with the ten rows given by the native sign table. -/
def formClass (g : Gate) := colorClass (gateParts g).1
private def model (i : Fin 10) (n : Triple ℝ) : ℝ :=
  |harmonic (dot (lift (forms i).1) n) (dot (lift (forms i).2) n)|
private def modelZ (i : Fin 10) (n : Triple ℤ) : ℤ :=
  |harmonic (dot (forms i).1 n) (dot (forms i).2 n)|

private def permute {K : Type} [Neg K] (t : Fin 4) (x y : K) : K × K :=
  match t with | 0 => (x,y) | 1 => (y,-x) | 2 => (-x,-y) | _ => (-y,x)

private theorem rotate_harmonic (t : Fin 4) (x y : ℝ) :
    harmonic (permute t x y).1 (permute t x y).2 = harmonic x y := by
  fin_cases t <;> simp [permute,harmonic,fourthX,fourthY] <;> ring

/-- Pull a pure probe back by a native bilateral gate, with its conjugate left address. -/
def pullback (g : Gate) (n : Triple ℝ) : ℍ[ℝ] :=
  star (unit g.1) * ⟨0,n.1,n.2.1,n.2.2⟩ * unit g.2

private def integerSign (b : Bool) : ℤ := if b then 1 else -1
private def twice (a : Address) : ℍ[ℤ] := ⟨1,integerSign a.1,integerSign a.2.1,integerSign a.2.2⟩
private def integerRows (g : Gate) : Triple ℤ × Triple ℤ :=
  let pull := fun x y z : ℤ => star (twice g.1) * (⟨0,x,y,z⟩ : ℍ[ℤ]) * twice g.2
  (((pull 1 0 0).imJ,(pull 0 1 0).imJ,(pull 0 0 1).imJ),
   ((pull 1 0 0).imK,(pull 0 1 0).imK,(pull 0 0 1).imK))

private theorem transport_rows (g : Gate) (n : Triple ℝ) :
    (4*(pullback g n).imJ,4*(pullback g n).imK) =
      (dot (lift (integerRows g).1) n,dot (lift (integerRows g).2) n) := by
  have cast (b : Bool) : (integerSign b : ℝ) = sign b := by cases b <;> norm_num [integerSign,sign]
  apply Prod.ext <;> simp [pullback,integerRows,twice,unit,dot,lift,cast] <;> ring

set_option maxRecDepth 10000 in
private theorem read_rows (g : Gate) (n : Triple ℝ) :
    (4*(pullback g n).imJ,4*(pullback g n).imK) =
      permute (turnTable (gateIndex g)) (dot (lift (forms (formClass g)).1) n)
        (dot (lift (forms (formClass g)).2) n) := by
  have checked_rows : ∀ g : Gate, integerRows g =
    permute (turnTable (gateIndex g)) (forms (formClass g)).1 (forms (formClass g)).2 := by decide
  rw [transport_rows,checked_rows]
  generalize forms (formClass g) = ab
  generalize turnTable (gateIndex g) = t
  fin_cases t <;> apply Prod.ext <;> simp [permute,lift,dot] <;> ring

/-- Absolute fourth-harmonic contrast, with the common calibration denominator removed. -/
def score (g : Gate) (n : Triple ℝ) :=
  |harmonic (4*(pullback g n).imJ) (4*(pullback g n).imK)|

private theorem score_model (g : Gate) (n : Triple ℝ) : score g n = model (formClass g) n := by
  have h := congrArg (fun p : ℝ × ℝ => harmonic p.1 p.2) (read_rows g n)
  exact congrArg abs (h.trans (rotate_harmonic _ _ _))

private def contains (i j k a : Fin 10) : Bool := i==a || j==a || k==a
/-- The two unordered extremal triples of transverse form classes. -/
def wins (i j k : Fin 10) : Bool :=
  (contains i j k 0 && contains i j k 3 && contains i j k 9) ||
  (contains i j k 4 && contains i j k 5 && contains i j k 7)
private def max3 {K : Type} [LinearOrder K] (x y z : K) := max x (max y z)
/-- Largest of the three contrast magnitudes at the same mounting direction. -/
def peak (a b c : Gate) (n : Triple ℝ) := max3 (score a n) (score b n) (score c n)
private def lower (n : Triple ℝ) := 28050785280*(mass n)^2
private def hits (t : Fin 16) (i : Fin 10) := (mask t).testBit i.val

private theorem cast_model (i : Fin 10) (v : Triple ℤ) : (modelZ i v:ℝ)=model i (lift v) := by
  simp [modelZ,model,harmonic,fourthX,fourthY,dot,lift]

set_option maxRecDepth 10000 in
private theorem strict_competitor (i j k : Fin 10) (h : wins i j k = false) :
    ∃ n : Triple ℝ, 0<mass n ∧ max3 (model i n) (model j n) (model k n) < lower n := by
  have checked_masks : ∀ (t : Fin 16) (i : Fin 10), hits t i = true →
    modelZ i (testDirection t) < 28050785280*(mass (testDirection t))^2 := by decide

  have covers : ∀ (i j k : Fin 10), wins i j k = false →
      ∃ t : Fin 16, hits t i = true ∧ hits t j = true ∧ hits t k = true := by decide

  have direction_pos : ∀ t : Fin 16, 0 < mass (testDirection t) := by decide
  obtain ⟨t,hi,hj,hk⟩ := covers i j k h
  have hc (l : Fin 10) (hl : hits t l=true) : model l (lift (testDirection t)) < lower (lift (testDirection t)) := by
    rw [← cast_model]
    have he := checked_masks t l hl
    simpa [lower,mass,lift] using (show ((modelZ l (testDirection t):ℤ):ℝ) < (28050785280*(mass (testDirection t))^2:ℤ) by exact_mod_cast he)
  refine ⟨lift (testDirection t),?_, max_lt (hc i hi) (max_lt (hc j hj) (hc k hk))⟩
  simpa [lift,mass] using (show (0:ℝ)<(mass (testDirection t):ℤ) by exact_mod_cast direction_pos t)

private def normal (r : Triple ℤ × Triple ℤ) : Triple ℤ :=
  let (u,v) := r
  (19*u.1+180*v.1,19*u.2.1+180*v.2.1,19*u.2.2+180*v.2.2)
private def cross (u v : Triple ℤ) : Triple ℤ :=
  (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)

private theorem common_kernel (a b : Triple ℤ) :
    ∃ v : Triple ℤ, 0 < mass v ∧ dot a v=0 ∧ dot b v=0 := by
  by_cases hc : 0 < mass (cross a b)
  · refine ⟨cross a b,hc,?_,?_⟩ <;> unfold dot cross <;> ring
  have hz : (cross a b).2.2=0 := by
    unfold mass at hc
    nlinarith [sq_nonneg (cross a b).1,sq_nonneg (cross a b).2.1,
      sq_nonneg (cross a b).2.2]
  change a.1*b.2.1-a.2.1*b.1=0 at hz
  by_cases ha : 0 < a.1^2+a.2.1^2
  · refine ⟨(a.2.1,-a.1,0),?_,?_,?_⟩
    · simp [mass]; nlinarith only [ha]
    · dsimp [dot]; ring
    · dsimp [dot]; linarith only [hz]
  have ha0 : a.1=0 := by nlinarith [sq_nonneg a.1,sq_nonneg a.2.1]
  have ha1 : a.2.1=0 := by nlinarith [sq_nonneg a.1,sq_nonneg a.2.1]
  by_cases hb : 0 < b.1^2+b.2.1^2
  · refine ⟨(b.2.1,-b.1,0),?_,?_,?_⟩
    · simp [mass]; nlinarith only [hb]
    · simp [dot,ha0,ha1]
    · dsimp [dot]; ring
  have hb0 : b.1=0 := by nlinarith [sq_nonneg b.1,sq_nonneg b.2.1]
  exact ⟨(1,0,0),by norm_num [mass],by simp [dot,ha0],by simp [dot,hb0]⟩

private theorem harmonic_zero (x y : ℤ) (h : 19*x+180*y=0) : harmonic x y=0 := by
  unfold harmonic fourthX fourthY
  linear_combination (23068080*x^3-12284564*x^2*y-22028400*x*y^2+2434964*y^3)*h

private theorem common_blind_rows (r s : Triple ℤ × Triple ℤ) :
    ∃ v : Triple ℤ, 0 < mass v ∧
      harmonic (dot r.1 v) (dot r.2 v)=0 ∧ harmonic (dot s.1 v) (dot s.2 v)=0 := by
  obtain ⟨v,hv,hr,hs⟩ := common_kernel (normal r) (normal s)
  have vanish (t : Triple ℤ × Triple ℤ) (ht : dot (normal t) v=0) :
      harmonic (dot t.1 v) (dot t.2 v)=0 := by
    apply harmonic_zero
    dsimp [dot,normal] at *
    linarith only [ht]
  exact ⟨v,hv,vanish r hr,vanish s hs⟩

private theorem conjugates (x y m : ℝ)
    (hp : |438293520*fourthX x y+979711921*fourthY x y|≤m)
    (hn : |438293520*fourthX x y-979711921*fourthY x y|≤m) :
    438293520*(x^2+y^2)^2≤m := by
  have hm := (abs_nonneg _).trans hp
  have p := sq_le_sq' (abs_le.mp hp).1 (abs_le.mp hp).2
  have q := sq_le_sq' (abs_le.mp hn).1 (abs_le.mp hn).2
  apply (sq_le_sq₀ (by positivity) hm).mp
  calc (438293520*(x^2+y^2)^2)^2 =
        438293520^2*((fourthX x y)^2+(fourthY x y)^2) := by unfold fourthX fourthY; ring
       _ ≤ m^2 := by nlinarith only [p,q,sq_nonneg (fourthY x y)]

private theorem split_axis (s t m : ℝ) (hs : 0≤s) (ht : 0≤t)
    (h₁ : 438293520*s^2≤m) (h₂ : 438293520*t^2≤m) : 109573380*(s+t)^2≤m := by
  rcases le_total s t with h|h
  · nlinarith only [h₂,mul_nonneg (sub_nonneg.mpr h) (show 0≤3*t+s by linarith)]
  · nlinarith only [h₁,mul_nonneg (sub_nonneg.mpr h) (show 0≤3*s+t by linarith)]

private theorem member_le (i j k r : Fin 10) (n : Triple ℝ) (h : contains i j k r=true) :
    model r n ≤ max3 (model i n) (model j n) (model k n) := by
  simp [contains] at h
  rcases h with (h|h)|h
  · subst r; apply le_max_left
  · subst r; exact (le_max_left _ _).trans (le_max_right _ _)
  · subst r; exact (le_max_right _ _).trans (le_max_right _ _)

private theorem winning_floor (i j k : Fin 10) (h : wins i j k = true) (n : Triple ℝ) :
    lower n ≤ max3 (model i n) (model j n) (model k n) := by
  rcases n with ⟨x,y,z⟩
  let m := max3 (model i (x,y,z)) (model j (x,y,z)) (model k (x,y,z))
  have hc (r : Fin 10) (hr : contains i j k r=true) : model r (x,y,z)≤m := member_le _ _ _ _ _ hr
  simp only [wins,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨⟨h0,h3⟩,h9⟩ | ⟨⟨h4,h5⟩,h7⟩
  · have ha := hc 0 h0
    have hb := hc 9 h9
    have hz := hc 3 h3
    have hp : |438293520*fourthX x z+979711921*fourthY x z|≤m/256 := by
      have he : model 9 (x,y,z) = 256*|438293520*fourthX x z+979711921*fourthY x z| := by
        simp only [model,forms,dot,lift,harmonic,fourthX,fourthY]
        rw [← abs_of_nonneg (show (0:ℝ)≤256 by norm_num),← abs_mul]
        congr 1; push_cast; ring
      rw [he] at hb
      linarith
    have hn : |438293520*fourthX x z-979711921*fourthY x z|≤m/256 := by
      have he : model 0 (x,y,z) = 256*|438293520*fourthX x z-979711921*fourthY x z| := by
        simp only [model,forms,dot,lift,harmonic,fourthX,fourthY]
        rw [← abs_of_nonneg (show (0:ℝ)≤256 by norm_num),← abs_mul]
        congr 1; push_cast; ring
      rw [he] at ha
      linarith
    have axisVal : model 3 (x,y,z) = 256*438293520*y^4 := by
      simp only [model,forms,dot,lift,harmonic,fourthX,fourthY]
      push_cast
      ring_nf
      rw [abs_of_nonneg (by positivity)]
    rw [axisVal] at hz
    have hs := conjugates x z (m/256) hp hn
    have hax : 438293520*(y^2)^2 ≤ m/256 := by nlinarith only [hz]
    have hpq := split_axis (x^2+z^2) (y^2) (m/256) (by positivity) (by positivity) hs hax
    change 28050785280*(x^2+y^2+z^2)^2 ≤ m
    nlinarith only [hpq]
  · have ha := hc 4 h4
    have hb := hc 7 h7
    have hz := hc 5 h5
    have hp : |438293520*fourthX x y+979711921*fourthY x y|≤m/256 := by
      have he : model 7 (x,y,z) = 256*|438293520*fourthX x y+979711921*fourthY x y| := by
        simp only [model,forms,dot,lift,harmonic,fourthX,fourthY]
        rw [← abs_of_nonneg (show (0:ℝ)≤256 by norm_num),← abs_mul]
        congr 1; push_cast; ring
      rw [he] at hb
      linarith
    have hn : |438293520*fourthX x y-979711921*fourthY x y|≤m/256 := by
      have he : model 4 (x,y,z) = 256*|438293520*fourthX x y-979711921*fourthY x y| := by
        simp only [model,forms,dot,lift,harmonic,fourthX,fourthY]
        rw [← abs_of_nonneg (show (0:ℝ)≤256 by norm_num),← abs_mul]
        congr 1; push_cast; ring
      rw [he] at ha
      linarith
    have axisVal : model 5 (x,y,z) = 256*438293520*z^4 := by
      simp only [model,forms,dot,lift,harmonic,fourthX,fourthY]
      push_cast
      ring_nf
      rw [abs_of_nonneg (by positivity)]
    rw [axisVal] at hz
    have hs := conjugates x y (m/256) hp hn
    have hax : 438293520*(z^2)^2 ≤ m/256 := by nlinarith only [hz]
    have hpq := split_axis (x^2+y^2) (z^2) (m/256) (by positivity) (by positivity) hs hax
    change 28050785280*(x^2+y^2+z^2)^2 ≤ m
    nlinarith only [hpq]

private abbrev Fiber (i : Fin 10) := {g : Gate // formClass g = i}
/-- One address of each required class, in its canonical class order, for either optimal family. -/
abbrev OptimalSchedules :=
  (Fiber 0 × Fiber 3 × Fiber 9) ⊕ (Fiber 4 × Fiber 5 × Fiber 7)

/-- The fiber of any observation of the unordered label pair in a product of
two marked sets has one orientation on the diagonal and two off it. All
independent marks in the fiber survive. -/
private theorem orbit_fiber_card {A B K I : Type} [Fintype A] [Fintype B]
    [Fintype K] [DecidableEq B] [DecidableEq I] (e : A ≃ (B × B) × K)
    (f : B × B → I) (i : I) (b c : B)
    (recognize : ∀ z, f z=i ↔ z=(b,c) ∨ z=(c,b)) :
    Nat.card {x : A // f (e x).1=i} = (if b=c then 1 else 2)*Fintype.card K := by
  let orbit := {z : B × B // z=(b,c) ∨ z=(c,b)}
  let split : {x : A // f (e x).1=i} ≃ orbit × K := {
    toFun := fun x => (⟨(e x.1).1,(recognize _).mp x.2⟩,(e x.1).2)
    invFun := fun z => ⟨e.symm (z.1.1,z.2),by simpa using (recognize _).mpr z.1.2⟩
    left_inv := by intro x; apply Subtype.ext; simp
    right_inv := by rintro ⟨⟨z,h⟩,k⟩; simp }
  rw [Nat.card_eq_fintype_card,Fintype.card_congr split,Fintype.card_prod]
  congr 1
  by_cases h : b=c
  · subst c
    simp [orbit]
  · rw [ite_eq_right_iff.mpr (fun hc => (h hc).elim)]
    exact Fintype.card_subtype_eq_or_eq_of_ne (fun eq => h (congrArg Prod.fst eq))

/-- Exact worst-direction margin, complete attaining class criterion, a sharp upper witness for
each schedule, and the cardinality of the two optimal families of unordered address triples. -/
private theorem raw_margin (a b c : Gate) :
    ((∀ n : Triple ℝ, 28050785280*(mass n)^2 ≤ peak a b c n) ↔
      wins (formClass a) (formClass b) (formClass c)=true) ∧
    (∃ n : Triple ℝ, 0<mass n ∧ peak a b c n ≤ 28050785280*(mass n)^2) ∧
      Fintype.card OptimalSchedules=256 := by
  let i := formClass a
  let j := formClass b
  let k := formClass c
  have read (n : Triple ℝ) : peak a b c n = max3 (model i n) (model j n) (model k n) := by
    simp only [peak,score_model,i,j,k]
  have fibers (i : Fin 10) (b c : Color) (h : ∀ z, colorClass z=i ↔ z=(b,c) ∨ z=(c,b)) :
      Fintype.card (Fiber i) = (if b=c then 1 else 2)*4 := by
    rw [← Nat.card_eq_fintype_card]
    simpa only [Fiber,formClass,Fintype.card_prod,Fintype.card_bool] using orbit_fiber_card gateParts colorClass i b c h
  have count : Fintype.card OptimalSchedules=256 := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
      fibers 0 (true,true) (true,true) (by decide),
      fibers 3 (true,true) (false,false) (by decide),
      fibers 9 (false,false) (false,false) (by decide),
      fibers 4 (true,false) (true,false) (by decide),
      fibers 5 (true,false) (false,true) (by decide),
      fibers 7 (false,true) (false,true) (by decide)]
    decide
  constructor
  · constructor
    · intro hf
      by_contra he
      have he' : wins i j k = false := Bool.eq_false_iff.mpr he
      obtain ⟨n,_,hn⟩ := strict_competitor i j k he'
      exact (not_lt_of_ge (hf n)) ((read n).symm ▸ hn)
    · intro he n
      rw [read]
      exact winning_floor i j k he n
  · refine ⟨?_,count⟩
    cases h : wins i j k with
    | false =>
      obtain ⟨n,hn,hs⟩ := strict_competitor i j k h
      exact ⟨n,hn,(read n).symm ▸ hs.le⟩
    | true =>
      let u : Triple ℤ := (0,1,1)
      have winning_attains : ∀ i j k : Fin 10, wins i j k=true →
        max3 (modelZ i (0,1,1)) (modelZ j (0,1,1)) (modelZ k (0,1,1)) = 112203141120 := by decide
      have hu := winning_attains i j k h
      have du : (modelZ i u : ℝ) ⊔ (modelZ j u:ℝ) ⊔ (modelZ k u:ℝ) = 112203141120 := by
        rw [sup_assoc]
        exact_mod_cast hu
      refine ⟨lift u,by norm_num [u,mass,lift],?_⟩
      rw [read]
      unfold max3
      rw [← cast_model,← cast_model,← cast_model]
      rw [sup_assoc] at du
      calc _ = 112203141120 := du
           _ ≤ _ := by norm_num [u,mass,lift]

private def calibrationScale : ℝ :=
  (175392442826/3574557718839)*(438293520/1073283121)/(4*256*1073283121)

/-- Largest physical fourth-moment contrast in the source calibration, extended
homogeneously from unit directions. -/
def calibrated (a b c : Gate) (n : Triple ℝ) := calibrationScale * peak a b c n

/-- The sharp calibrated worst-direction fourth-moment margin. -/
def margin : ℝ := 535423030043077792576800/1046952471862851297731608003

/-- Characterization of all optimal three-gate schedules, with an upper witness for every
schedule and the exact number of unordered optimizers. -/
theorem triple_margin (a b c : Gate) :
    ((∀ n : Triple ℝ, margin*(mass n)^2 ≤ calibrated a b c n) ↔
      wins (formClass a) (formClass b) (formClass c)=true) ∧
    (∃ n : Triple ℝ, 0<mass n ∧ calibrated a b c n ≤ margin*(mass n)^2) ∧
      Fintype.card OptimalSchedules=256 := by
  have scale_value : calibrationScale*28050785280=margin := by
    norm_num [calibrationScale,margin]
  have pos : 0 < calibrationScale := by norm_num [calibrationScale]
  obtain ⟨h,⟨n,hn,hu⟩,hc⟩ := raw_margin a b c
  simp only [calibrated,← scale_value,mul_assoc,mul_le_mul_iff_right₀ pos]
  exact ⟨h,⟨n,hn,hu⟩,hc⟩

/-- Every pair of actual native gates shares a nonzero integral blind direction. -/
theorem pair_blind (a b : Gate) : ∃ v : Triple ℤ, 0 < mass v ∧
    score a (v.1,v.2.1,v.2.2) = 0 ∧ score b (v.1,v.2.1,v.2.2) = 0 := by
  obtain ⟨v,hn,ha,hb⟩ := common_blind_rows (forms (formClass a)) (forms (formClass b))
  refine ⟨v,hn,?_,?_⟩
  · change score a (lift v)=0
    rw [score_model,← cast_model]
    simp [modelZ,ha]
  · change score b (lift v)=0
    rw [score_model,← cast_model]
    simp [modelZ,hb]

end D5.S3.Geometry.UnitQuaternions.NativeQuarticMargin
