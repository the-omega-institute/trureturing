/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/HorosphereMeridian
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/HorosphereMeridian
   mirror-E: none(waiver:unbounded-symbolic-meridian-proof)
   anchors: []
   utility: none
   digest: Derive exact screen lengths and arbitrary marked rectangle seam meridian translation from the actual Lorentz form. -/
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.HoroballPacking
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.HorosphereMeridian
open IdealAxialHolonomy HoroballPacking

def atLevel (p : V) (b : ℝ) : Prop := futureUnit p ∧ p.2.1=b

def screenSq (p q : V) : ℝ :=
  (p.2.2.1-q.2.2.1)^2+(p.2.2.2-q.2.2.2)^2

noncomputable def screenLength (p q : V) : ℝ := Real.sqrt (screenSq p q)

theorem atLevel_unitPoint (b x y : ℝ) (hb : 0 < b) :
    atLevel (unitPoint b x y) b := ⟨unitPoint_futureUnit _ _ _ hb,rfl⟩

/-- The squared Euclidean screen metric is induced from actual Lorentz
chord differences on a fixed horosphere, rather than assumed as seam data. -/
theorem screenSq_eq_lorentz (p q : V) (b : ℝ)
    (hp : atLevel p b) (hq : atLevel q b) :
    screenSq p q = -lorentz p q-2 := by
  obtain ⟨⟨_, hp⟩,hb⟩ := hp
  obtain ⟨⟨_, hq⟩,hc⟩ := hq
  unfold lorentz at hp hq ⊢
  unfold screenSq
  rw [hb] at hp ⊢
  rw [hc] at hq ⊢
  linear_combination hp/2+hq/2

/-- Fixing the actual ideal ray fixes every existing horosphere level. -/
theorem level_preserved (F : V → V)
    (hF : ∀ p q, lorentz (F p) (F q)=lorentz p q)
    (hfix : F ePlus=ePlus) (p : V) (b : ℝ) (hp : atLevel p b) :
    atLevel (F p) b := by
  have hh := hF p ePlus
  rw [hfix] at hh
  simp [lorentz,ePlus] at hh
  exact ⟨⟨hh ▸ hp.1.1, (hF p p).trans hp.1.2⟩,hh.trans hp.2⟩

theorem screen_isometry (F : V → V)
    (hF : ∀ p q, lorentz (F p) (F q)=lorentz p q)
    (hfix : F ePlus=ePlus) (p q : V) (b : ℝ)
    (hp : atLevel p b) (hq : atLevel q b) :
    screenSq (F p) (F q)=screenSq p q := by
  rw [screenSq_eq_lorentz (F p) (F q) b (level_preserved F hF hfix p b hp)
      (level_preserved F hF hfix q b hq),hF,screenSq_eq_lorentz p q b hp hq]

/-- The three marked anchors of a rectangle determine its entire developed
seam on the horosphere. Only actual Lorentz isometry and marked anchor images
are premises; no conclusion about arbitrary points is stored in the seam. -/
structure RectSeam (b : ℝ) where
  map : V → V
  width : ℝ
  width_pos : 0 < width
  sign : ℝ
  sign_choice : sign=1 ∨ sign= -1
  isometry : ∀ p q, lorentz (map p) (map q)=lorentz p q
  fixes : map ePlus=ePlus
  anchorO : map (unitPoint b 0 0)=unitPoint b width 0
  anchorX : map (unitPoint b 1 0)=unitPoint b (width+1) 0
  anchorY : map (unitPoint b 0 1)=unitPoint b width sign

theorem rect_screen (b : ℝ) (hb : 0 < b) (S : RectSeam b)
    (p : V) (hp : atLevel p b) :
    atLevel (S.map p) b ∧
      (S.map p).2.2.1=p.2.2.1+S.width ∧
      (S.map p).2.2.2=S.sign*p.2.2.2 := by
  have hO := screen_isometry S.map S.isometry S.fixes p (unitPoint b 0 0) b
    hp (atLevel_unitPoint b 0 0 hb)
  have hX := screen_isometry S.map S.isometry S.fixes p (unitPoint b 1 0) b
    hp (atLevel_unitPoint b 1 0 hb)
  have hY := screen_isometry S.map S.isometry S.fixes p (unitPoint b 0 1) b
    hp (atLevel_unitPoint b 0 1 hb)
  rw [S.anchorO] at hO
  rw [S.anchorX] at hX
  rw [S.anchorY] at hY
  simp only [screenSq,unitPoint,sub_zero] at hO hX hY
  refine ⟨level_preserved S.map S.isometry S.fixes p b hp,?_,?_⟩
  · nlinarith only [hO,hX]
  · rcases S.sign_choice with h|h <;> rw [h] at hY ⊢ <;>
      nlinarith only [hO,hY]

/-- Develop an arbitrary finite list of marked rectangular seams. -/
def follow {b : ℝ} (ss : List (RectSeam b)) (p : V) : V :=
  ss.foldl (fun q S => S.map q) p

def totalWidth {b : ℝ} (ss : List (RectSeam b)) : ℝ :=
  (ss.map RectSeam.width).sum

def totalSign {b : ℝ} (ss : List (RectSeam b)) : ℝ :=
  (ss.map RectSeam.sign).prod

theorem follow_screen (b : ℝ) (hb : 0 < b) (ss : List (RectSeam b))
    (p : V) (hp : atLevel p b) :
    atLevel (follow ss p) b ∧
      (follow ss p).2.2.1=p.2.2.1+totalWidth ss ∧
      (follow ss p).2.2.2=totalSign ss*p.2.2.2 := by
  induction ss generalizing p with
  | nil => simp [follow,totalWidth,totalSign,hp]
  | cons S ss ih =>
    obtain ⟨hlevel,hx,hy⟩ := rect_screen b hb S p hp
    obtain ⟨hL,hX,hY⟩ := ih (S.map p) hlevel
    refine ⟨hL,?_,?_⟩
    · change (follow ss (S.map p)).2.2.1=p.2.2.1+totalWidth (S::ss)
      rw [hX,hx]
      simp [totalWidth]
      ring
    · change (follow ss (S.map p)).2.2.2=totalSign (S::ss)*p.2.2.2
      rw [hY,hy]
      simp [totalSign]
      ring

theorem totalWidth_nonneg {b : ℝ} (ss : List (RectSeam b)) :
    0 ≤ totalWidth ss := by
  induction ss with
  | nil => simp [totalWidth]
  | cons S ss ih =>
    simpa [totalWidth] using add_nonneg S.width_pos.le ih

theorem totalWidth_pos {b : ℝ} (ss : List (RectSeam b)) (hne : ss ≠ []) :
    0 < totalWidth ss := by
  cases ss with
  | nil => contradiction
  | cons S ss =>
    simpa [totalWidth] using add_pos_of_pos_of_nonneg S.width_pos (totalWidth_nonneg ss)

/-- Repeat the actual complete return map, retaining a full marked period
instead of treating a proper divisor of the orbit as a period. -/
theorem repeat_return (b : ℝ) (hb : 0 < b) (ss : List (RectSeam b))
    (hs : totalSign ss=1) (n : ℕ) (p : V) (hp : atLevel p b) :
    atLevel ((follow ss)^[n] p) b ∧
      ((follow ss)^[n] p).2.2.1=p.2.2.1+(n:ℝ)*totalWidth ss ∧
      ((follow ss)^[n] p).2.2.2=p.2.2.2 := by
  induction n with
  | zero => simp [hp]
  | succ n ih =>
    obtain ⟨hlevel,hx,hy⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨hL,hX,hY⟩ := follow_screen b hb ss _ hlevel
    refine ⟨hL,?_,?_⟩
    · rw [hX,hx,Nat.cast_succ]
      ring
    · rw [hY,hy,hs,one_mul]

theorem screenLength_nonneg (p q : V) : 0 ≤ screenLength p q := Real.sqrt_nonneg _

theorem screenLength_horizontal (p q : V) :
    |p.2.2.1-q.2.2.1| ≤ screenLength p q := by
  unfold screenLength
  rw [←Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  unfold screenSq
  nlinarith only [sq_nonneg (p.2.2.2-q.2.2.2)]

/-- Length of a finite polygonal path ending at a specified point. -/
noncomputable def polygonLength (p q : V) : List V → ℝ
  | [] => screenLength p q
  | r::rs => screenLength p r+polygonLength r q rs

/-- Every horospherical polygonal path has length at least its net
horizontal displacement. The bound is independent of transverse detours. -/
theorem polygonLength_horizontal (p q : V) (rs : List V) :
    |p.2.2.1-q.2.2.1| ≤ polygonLength p q rs := by
  induction rs generalizing p with
  | nil => exact screenLength_horizontal p q
  | cons r rs ih =>
    change |p.2.2.1-q.2.2.1| ≤ screenLength p r+polygonLength r q rs
    calc
      |p.2.2.1-q.2.2.1| =
          |(p.2.2.1-r.2.2.1)+(r.2.2.1-q.2.2.1)| := by
            congr 1; ring
      _ ≤ |p.2.2.1-r.2.2.1|+|r.2.2.1-q.2.2.1| := abs_add_le _ _
      _ ≤ _ := add_le_add (screenLength_horizontal p r) (ih r)

/-- Every positive multiple of a complete orientation-preserving rectangle
return has exact shortest polygonal length n times its total width, with
equality realized by the straight screen segment. This proves the primitive
positive return is the shortest nontrivial positive generator of this cyclic
development. It does not assert that an arbitrary topological loop belongs to it. -/
theorem primitive_return_min_length (b : ℝ) (hb : 0 < b)
    (ss : List (RectSeam b)) (hs : totalSign ss=1)
    (n : ℕ) (p : V) (hp : atLevel p b) :
    (∀ rs : List V, (n:ℝ)*totalWidth ss ≤ polygonLength p ((follow ss)^[n] p) rs) ∧
    screenLength p ((follow ss)^[n] p)=(n:ℝ)*totalWidth ss := by
  obtain ⟨_,hx,hy⟩ := repeat_return b hb ss hs n p hp
  have hn : 0 ≤ (n:ℝ)*totalWidth ss := mul_nonneg (Nat.cast_nonneg _) (totalWidth_nonneg ss)
  have hd : p.2.2.1-((follow ss)^[n] p).2.2.1= -((n:ℝ)*totalWidth ss) := by rw [hx]; ring
  constructor
  · intro rs
    have h := polygonLength_horizontal p ((follow ss)^[n] p) rs
    rw [hd,abs_neg,abs_of_nonneg hn] at h
    exact h
  · unfold screenLength screenSq
    rw [hd,hy,sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero,neg_sq,
      Real.sqrt_sq hn]

/-- For equal unit-width rectangles, the primitive return length is exactly
their count, and every positive return multiple is at least the count. -/
theorem unit_width_meridian (b : ℝ) (hb : 0 < b)
    (ss : List (RectSeam b)) (hs : totalSign ss=1)
    (hw : ∀ S ∈ ss, S.width=1) (p : V) (hp : atLevel p b)
    (n : ℕ) (hn : 0 < n) :
    (∀ rs : List V, (ss.length:ℝ) ≤ polygonLength p ((follow ss)^[n] p) rs) ∧
      screenLength p (follow ss p)=(ss.length:ℝ) := by
  have hW : totalWidth ss=(ss.length:ℝ) := by
    clear hs
    induction ss with
    | nil => simp [totalWidth]
    | cons S ss ih =>
      have hS := hw S (by simp)
      have htail : ∀ R ∈ ss, R.width=1 := by
        intro R hR; exact hw R (by simp [hR])
      have h := ih htail
      simp [totalWidth,hS] at h ⊢
      linarith
  obtain ⟨hN,_⟩ := primitive_return_min_length b hb ss hs n p hp
  obtain ⟨_,h1⟩ := primitive_return_min_length b hb ss hs 1 p hp
  rw [hW] at hN h1
  refine ⟨fun rs => ?_,by simpa using h1⟩
  have hcast : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc
    (ss.length:ℝ) = 1*(ss.length:ℝ) := by ring
    _ ≤ (n:ℝ)*(ss.length:ℝ) := mul_le_mul_of_nonneg_right hcast (Nat.cast_nonneg _)
    _ ≤ _ := hN rs


/-- Explicit parabolic Lorentz isometry with screen translation m*b and
optional transverse reversal. This is a genuine witness of the marked seam
interface, not an assumed carrier. -/
def parabolic (m s : ℝ) (p : V) : V :=
  (p.1+2*m*p.2.2.1+m^2*p.2.1,p.2.1,p.2.2.1+m*p.2.1,s*p.2.2.2)

theorem parabolic_isometry (m s : ℝ) (hs : s=1 ∨ s= -1) (p q : V) :
    lorentz (parabolic m s p) (parabolic m s q)=lorentz p q := by
  rcases hs with (rfl|rfl) <;> simp only [parabolic,lorentz] <;> ring

theorem parabolic_fixes (m s : ℝ) : parabolic m s ePlus=ePlus := by
  simp [parabolic,ePlus]

theorem parabolic_unitPoint (b m s x y : ℝ) (hb : 0 < b)
    (hs : s=1 ∨ s= -1) :
    parabolic m s (unitPoint b x y)=unitPoint b (x+m*b) (s*y) := by
  rcases hs with (rfl|rfl) <;> simp only [parabolic,unitPoint,Prod.mk.injEq] <;>
    constructor <;> first | (field_simp [hb.ne']; ring) | simp

/-- Valid marked rectangle seam for any width and either transverse sign. -/
noncomputable def rectangle (b w s : ℝ) (hb : 0 < b) (hw : 0 < w)
    (hs : s=1 ∨ s= -1) : RectSeam b where
  map := parabolic (w/b) s
  width := w
  width_pos := hw
  sign := s
  sign_choice := hs
  isometry := parabolic_isometry _ _ hs
  fixes := parabolic_fixes _ _
  anchorO := by rw [parabolic_unitPoint b (w/b) s 0 0 hb hs]; simp [hb.ne']
  anchorX := by rw [parabolic_unitPoint b (w/b) s 1 0 hb hs]; simp [hb.ne',add_comm]
  anchorY := by rw [parabolic_unitPoint b (w/b) s 0 1 hb hs]; simp [hb.ne']

/-- At cusp height two, a B∞ rectangle of Euclidean horizontal width two
has actual screen length one. Its map develops by the true translation X↦X+2. -/
theorem bongle_rectangle_development (s : ℝ) (hs : s=1 ∨ s= -1) (x y : ℝ) :
    (rectangle (1/2) 1 s (by norm_num) (by norm_num) hs).map
      (upperPoint 2 x y)=upperPoint 2 (x+2) (s*y) := by
  change parabolic (1/(1/2)) s (unitPoint ((2:ℝ)⁻¹) (x/2) (y/2)) =
    unitPoint ((2:ℝ)⁻¹) ((x+2)/2) (s*y/2)
  rw [parabolic_unitPoint _ _ _ _ _ (by norm_num) hs]
  congr 1 <;> ring

/-- Actual positive geometric unit-width seam used along a developed orbit. -/
noncomputable def positiveBongleSeam : RectSeam (1/2) :=
  rectangle (1/2) 1 1 (by norm_num) (by norm_num) (Or.inl rfl)

/-- Literal crossing incidence: an innie supplies two central occurrences
and one exterior; an outie supplies one central and two exterior. -/
noncomputable def centralOrbit : List Bool → List (RectSeam (1/2))
  | [] => []
  | a::as => positiveBongleSeam ::
    (if a then [positiveBongleSeam] else []) ++ centralOrbit as

noncomputable def exteriorOrbit : List Bool → List (RectSeam (1/2))
  | [] => []
  | a::as => positiveBongleSeam ::
    (if a then [] else [positiveBongleSeam]) ++ exteriorOrbit as

def innies : List Bool → ℕ
  | [] => 0
  | a::as => (if a then 1 else 0)+innies as

theorem innies_le (word : List Bool) : innies word ≤ word.length := by
  induction word with
  | nil => simp [innies]
  | cons a word ih => cases a <;> simp [innies] <;> omega

theorem bongle_orbit_lengths (word : List Bool) :
    (centralOrbit word).length=word.length+innies word ∧
    (exteriorOrbit word).length+innies word=2*word.length := by
  induction word with
  | nil => simp [centralOrbit,exteriorOrbit,innies]
  | cons a word ih =>
    obtain ⟨hC,hE⟩ := ih
    cases a <;> simp [centralOrbit,exteriorOrbit,innies] <;> omega

theorem bongle_orbit_marked (word : List Bool) :
    (∀ S ∈ centralOrbit word, S.width=1 ∧ S.sign=1) ∧
    (∀ S ∈ exteriorOrbit word, S.width=1 ∧ S.sign=1) := by
  induction word with
  | nil => simp [centralOrbit,exteriorOrbit]
  | cons a word ih =>
    obtain ⟨hC,hE⟩ := ih
    cases a <;> simp [centralOrbit,exteriorOrbit,positiveBongleSeam,rectangle] <;> exact ⟨hC,hE⟩

theorem totalSign_one_of_marked {b : ℝ} (ss : List (RectSeam b))
    (hs : ∀ S ∈ ss, S.sign=1) : totalSign ss=1 := by
  induction ss with
  | nil => simp [totalSign]
  | cons S ss ih =>
    have hS := hs S (by simp)
    have htail : ∀ R ∈ ss, R.sign=1 := by intro R hR; exact hs R (by simp [hR])
    have h := ih htail
    simp [totalSign,hS] at h ⊢
    exact h

/-- The two developed primitive B∞ meridians have the literal lengths
n+k and 2n-k. Every positive period return along either developed orbit
has length at least n, irrespective of the word order. Global identification
of these developed periods with the two topological drilled meridians is the
separate cell-gluing theorem in the written Bongle argument. -/
theorem bongle_meridian_lengths (word : List Bool) (p : V) (hp : atLevel p (1/2))
    (j : ℕ) (hj : 0 < j) :
    screenLength p (follow (centralOrbit word) p)=(word.length:ℝ)+innies word ∧
    screenLength p (follow (exteriorOrbit word) p)+innies word=2*(word.length:ℝ) ∧
    (∀ rs : List V, (word.length:ℝ) ≤ polygonLength p
      ((follow (centralOrbit word))^[j] p) rs) ∧
    (∀ rs : List V, (word.length:ℝ) ≤ polygonLength p
      ((follow (exteriorOrbit word))^[j] p) rs) := by
  obtain ⟨hC,hE⟩ := bongle_orbit_marked word
  obtain ⟨hCL,hEL⟩ := bongle_orbit_lengths word
  obtain ⟨hCM,hC1⟩ := unit_width_meridian (1/2) (by norm_num) (centralOrbit word)
    (totalSign_one_of_marked _ fun S hS => (hC S hS).2)
    (fun S hS => (hC S hS).1) p hp j hj
  obtain ⟨hEM,hE1⟩ := unit_width_meridian (1/2) (by norm_num) (exteriorOrbit word)
    (totalSign_one_of_marked _ fun S hS => (hE S hS).2)
    (fun S hS => (hE S hS).1) p hp j hj
  have hce : word.length ≤ (centralOrbit word).length := by omega
  have hee : word.length ≤ (exteriorOrbit word).length := by
    have h := innies_le word; omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [hC1,hCL,Nat.cast_add]
  · rw [hE1]; exact_mod_cast hEL
  · intro rs; exact (show (word.length:ℝ) ≤ (centralOrbit word).length by exact_mod_cast hce).trans (hCM rs)
  · intro rs; exact (show (word.length:ℝ) ≤ (exteriorOrbit word).length by exact_mod_cast hee).trans (hEM rs)



/-- On a positive unit horosphere, the two screen coordinates uniquely
determine the entire Lorentz point. -/
theorem atLevel_reconstruct (p : V) (b : ℝ) (hb : 0 < b) (hp : atLevel p b) :
    p=unitPoint b p.2.2.1 p.2.2.2 := by
  have h := hp.1.2
  unfold lorentz at h
  rw [hp.2] at h
  obtain ⟨a,c,x,y⟩ := p
  apply Prod.ext
  · change a=(1+x^2+y^2)/b
    apply (eq_div_iff hb.ne').mpr
    nlinarith only [h]
  · change (c,x,y)=(b,x,y)
    have hc : c=b := hp.2
    rw [hc]

/-- The full integer cyclic development is realized by actual Lorentz
isometries, not by an abstract periodic-distance substitution. -/
noncomputable def integerReturn {b : ℝ} (ss : List (RectSeam b)) (k : ℤ) (p : V) : V :=
    parabolic ((k:ℝ)*totalWidth ss/b) 1 p

theorem integerReturn_add {b : ℝ} (ss : List (RectSeam b)) (j k : ℤ) (p : V) :
    integerReturn ss (j+k) p=integerReturn ss j (integerReturn ss k p) := by
  apply Prod.ext
  · simp only [integerReturn,parabolic,Int.cast_add]; ring
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · simp only [integerReturn,parabolic,Int.cast_add]; ring
      · simp [integerReturn,parabolic]

theorem integerReturn_screen (b : ℝ) (hb : 0 < b) (ss : List (RectSeam b))
    (k : ℤ) (p : V) (hp : atLevel p b) :
    atLevel (integerReturn ss k p) b ∧
      (integerReturn ss k p).2.2.1=p.2.2.1+(k:ℝ)*totalWidth ss ∧
      (integerReturn ss k p).2.2.2=p.2.2.2 := by
  refine ⟨level_preserved _ (parabolic_isometry _ _ (Or.inl rfl))
    (parabolic_fixes _ _) p b hp,?_,?_⟩
  · simp [integerReturn,parabolic,hp.2,hb.ne']
  · simp [integerReturn,parabolic]

theorem integerReturn_agrees_nat (b : ℝ) (hb : 0 < b) (ss : List (RectSeam b))
    (hs : totalSign ss=1) (n : ℕ) (p : V) (hp : atLevel p b) :
    integerReturn ss (n:ℤ) p=(follow ss)^[n] p := by
  obtain ⟨h1,hx,hy⟩ := integerReturn_screen b hb ss (n:ℤ) p hp
  obtain ⟨h2,hX,hY⟩ := repeat_return b hb ss hs n p hp
  rw [atLevel_reconstruct _ b hb h1,atLevel_reconstruct _ b hb h2,hx,hy,hX,hY]
  norm_num

/-- For the actual cyclic development every nontrivial integer return has
minimum path length at least one meridian width, regardless of orientation.
Both +1 and −1 attain the primitive width. -/
theorem integerReturn_min_length (b : ℝ) (hb : 0 < b) (ss : List (RectSeam b))
    (k : ℤ) (p : V) (hp : atLevel p b) :
    (∀ rs : List V, |(k:ℝ)| * totalWidth ss ≤ polygonLength p (integerReturn ss k p) rs) ∧
    screenLength p (integerReturn ss k p)=|(k:ℝ)| * totalWidth ss := by
  obtain ⟨_,hx,hy⟩ := integerReturn_screen b hb ss k p hp
  have hw := totalWidth_nonneg ss
  have hd : p.2.2.1-(integerReturn ss k p).2.2.1= -((k:ℝ)*totalWidth ss) := by rw [hx]; ring
  constructor
  · intro rs
    have h := polygonLength_horizontal p (integerReturn ss k p) rs
    rw [hd,abs_neg,abs_mul,abs_of_nonneg hw] at h
    exact h
  · unfold screenLength screenSq
    rw [hd,hy,sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero,neg_sq,
      Real.sqrt_sq_eq_abs,abs_mul,abs_of_nonneg hw]

theorem nonzero_integerReturn_lower (b : ℝ) (hb : 0 < b) (ss : List (RectSeam b))
    (k : ℤ) (hk : k≠0) (p : V) (hp : atLevel p b) :
    ∀ rs : List V, totalWidth ss ≤ polygonLength p (integerReturn ss k p) rs := by
  have hk' : 1 ≤ |(k:ℝ)| := by
    have hi : (1:ℤ) ≤ |k| := by
      rcases le_total 0 k with h|h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    exact_mod_cast hi
  intro rs
  calc
    totalWidth ss = 1*totalWidth ss := by ring
    _ ≤ |(k:ℝ)| * totalWidth ss := mul_le_mul_of_nonneg_right hk' (totalWidth_nonneg ss)
    _ ≤ _ := (integerReturn_min_length b hb ss k p hp).1 rs

#print axioms integerReturn_agrees_nat
#print axioms integerReturn_add
#print axioms integerReturn_min_length
#print axioms nonzero_integerReturn_lower

/-- Minimum of the two primitive developed meridian lengths. -/
noncomputable def shortestMeridian (word : List Bool) (p : V) : ℝ :=
  min (screenLength p (follow (centralOrbit word) p))
      (screenLength p (follow (exteriorOrbit word) p))

theorem shortestMeridian_ge (word : List Bool) (p : V) (hp : atLevel p (1/2)) :
    (word.length:ℝ) ≤ shortestMeridian word p := by
  obtain ⟨hC,hE,_,_⟩ := bongle_meridian_lengths word p hp 1 (by decide)
  have hK : (innies word:ℝ) ≤ word.length := by exact_mod_cast innies_le word
  unfold shortestMeridian
  exact le_min (by linarith [Nat.cast_nonneg (α := ℝ) (innies word)]) (by linarith)


theorem shortestMeridian_filling_eligible (word : List Bool) (p : V)
    (hp : atLevel p (1/2)) (c : ℝ) (hn : 2*c < (word.length:ℝ)) :
    2*c < shortestMeridian word p :=
  hn.trans_le (shortestMeridian_ge word p hp)

/-- Exact Bernoulli bound for the 3/2 exponent in the filling estimate;
proven algebraically by the factorization (u−1)²(2u+1). -/
theorem threeHalves_lower (z : ℝ) :
    1-(3/2)*z ≤ (1-z)*Real.sqrt (1-z) := by
  by_cases h : z ≤ 1
  · let u := Real.sqrt (1-z)
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hsq : u^2=1-z := Real.sq_sqrt (sub_nonneg.mpr h)
    have hnonneg := mul_nonneg (sq_nonneg (u-1)) (show 0 ≤ 2*u+1 by linarith)
    change 1-(3/2)*z ≤ (1-z)*u
    rw [← hsq]
    nlinarith only [hsq,hnonneg]
  · have hn : 1-z ≤ 0 := by linarith
    rw [Real.sqrt_eq_zero_of_nonpos hn,mul_zero]
    linarith

/-- Given the geometric Dehn-filling lower bound with the actual minimum
developed meridian length, the precise O(1/n) absolute deficit follows.
The geometric inequality itself is the external Futer–Kalfagianni–Purcell
input, not an asserted native volume theorem. The scale c is π in that input. -/
theorem bongle_filling_deficit (word : List Bool) (p : V) (hp : atLevel p (1/2))
    (c v Vfilled : ℝ) (hc : 0 < c) (hv : 0 ≤ v)
    (hn : 2*c < (word.length:ℝ))
    (hfill : 5*(word.length:ℝ)*v *
      ((1-(2*c/shortestMeridian word p)^2) *
        Real.sqrt (1-(2*c/shortestMeridian word p)^2)) ≤ Vfilled) :
    5*(word.length:ℝ)*v-Vfilled ≤ 30*c^2*v/(word.length:ℝ) := by
  let N : ℝ := word.length
  let d := shortestMeridian word p
  have hd : N ≤ d := shortestMeridian_ge word p hp
  have hN : 0 < N := by dsimp [N]; linarith
  have hd0 : 0 < d := hN.trans_le hd
  have hratio : 2*c/d ≤ 2*c/N := by
    apply (div_le_div_iff₀ hd0 hN).mpr
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hratio0 : 0 ≤ 2*c/d := by positivity
  have hsq : (2*c/d)^2 ≤ (2*c/N)^2 := (sq_le_sq₀ hratio0 (by positivity)).2 hratio
  have hB := threeHalves_lower ((2*c/d)^2)
  have hfactor : 0 ≤ 5*N*v := by positivity
  have hlow := mul_le_mul_of_nonneg_left hB hfactor
  have hle : 5*N*v*(1-(3/2)*(2*c/N)^2) ≤ 5*N*v*(1-(3/2)*(2*c/d)^2) := by
    apply mul_le_mul_of_nonneg_left _ hfactor
    linarith
  have htotal : 5*N*v*(1-(3/2)*(2*c/N)^2) ≤ Vfilled :=
    hle.trans (hlow.trans hfill)
  have halg : 5*N*v-5*N*v*(1-(3/2)*(2*c/N)^2)=30*c^2*v/N := by
    field_simp [hN.ne']
    ring
  change 5*N*v-Vfilled ≤ _
  change _ ≤ 30*c^2*v/N
  rw [← halg]
  linarith only [htotal]


/-- Uniform normalized error bound for every innie/outie word. Given the
external filling lower and ideal volume upper inequality, the native exact
meridian supplies the inverse-square rate. -/
theorem bongle_normalized_deficit (word : List Bool) (p : V) (hp : atLevel p (1/2))
    (c v Vfilled : ℝ) (hc : 0 < c) (hv : 0 ≤ v)
    (hn : 2*c < (word.length:ℝ))
    (hupper : Vfilled ≤ 5*(word.length:ℝ)*v)
    (hfill : 5*(word.length:ℝ)*v *
      ((1-(2*c/shortestMeridian word p)^2) *
        Real.sqrt (1-(2*c/shortestMeridian word p)^2)) ≤ Vfilled) :
    |5*v-Vfilled/(word.length:ℝ)| ≤ 30*c^2*v/(word.length:ℝ)^2 := by
  let N : ℝ := word.length
  have hN : 0 < N := by dsimp [N]; linarith
  have h := bongle_filling_deficit word p hp c v Vfilled hc hv hn hfill
  change 5*N*v-Vfilled ≤ 30*c^2*v/N at h
  have hupper' : Vfilled/N ≤ 5*v := (div_le_iff₀ hN).mpr (by
    simpa [N,mul_comm,mul_left_comm,mul_assoc] using hupper)
  change |5*v-Vfilled/N| ≤ 30*c^2*v/N^2
  rw [abs_of_nonneg (sub_nonneg.mpr hupper')]
  have he : 5*v-Vfilled/N=(5*N*v-Vfilled)/N := by
    field_simp [hN.ne']
  rw [he]
  calc
    (5*N*v-Vfilled)/N ≤ (30*c^2*v/N)/N := div_le_div_of_nonneg_right h hN.le
    _ = _ := by simp only [div_div,pow_two]

#print axioms shortestMeridian_filling_eligible
#print axioms bongle_normalized_deficit

#print axioms shortestMeridian_ge
#print axioms threeHalves_lower
#print axioms bongle_filling_deficit

#print axioms bongle_rectangle_development
#print axioms bongle_meridian_lengths

#print axioms screenSq_eq_lorentz
#print axioms rect_screen
#print axioms follow_screen
#print axioms repeat_return
#print axioms polygonLength_horizontal
#print axioms primitive_return_min_length
#print axioms unit_width_meridian
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.HorosphereMeridian
