import Std

namespace NativeFourAxis

variable {R : Type} [Lean.Grind.CommRing R]

def det (a b c d e f g h i : R) : R :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def orbit (x y z : R) : R := det x y z z x y y z x

theorem reverse (x y z : R) :
    det x y z y z x z x y = -orbit x y z := by
  unfold orbit det
  grind

theorem cubic (x y z : R) :
    orbit x y z = x^3 + y^3 + z^3 - 3*x*y*z := by
  unfold orbit det
  grind

theorem decode (x y z bias : R) :
    let a := orbit x y z + bias
    let b := orbit x (-y) (-z) + bias
    let c := orbit (-x) y (-z) + bias
    let d := orbit (-x) (-y) z + bias
    a+b-c-d = 4*x^3 ∧ a-b+c-d = 4*y^3 ∧ a-b-c+d = 4*z^3 := by
  simp only [cubic]
  grind

-- Clear the two factors of 1/2 in conjugation by (1+i+j+k)/2.
theorem conjugate_octant (x y z : R) :
    let a := -x-y-z
    let b := x+z-y
    let c := y+x-z
    let d := z+y-x
    a+b+c+d = 0 ∧ -a+b-c+d = 4*z ∧
      -a+b+c-d = 4*x ∧ -a-b+c+d = 4*y := by
  dsimp
  grind

theorem inner_gap (t a b : R) :
    2*((1+t^2+a^2+b^2)-(1+t*(a+b)+a*b)) =
      (t-a)^2+(t-b)^2+(a-b)^2 := by
  grind

theorem antipodal (x y z : R) :
    orbit x y z + orbit x (-y) (-z) + 6*x*y*z = 2*x^3 := by
  simp only [cubic]
  grind

open Std Lean.Grind
variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def fits (x y z bias err a b c d : R) : Prop :=
  let near := fun p r => -err ≤ r - (p + bias) ∧ r - (p + bias) ≤ err
  near (orbit x y z) a ∧ near (orbit x (-y) (-z)) b ∧
    near (orbit (-x) y (-z)) c ∧ near (orbit (-x) (-y) z) d

theorem contrast {x y z bias err a b c d : R}
    (h : fits x y z bias err a b c d) :
    4*x^3 - 4*err ≤ a+b-c-d ∧ a+b-c-d ≤ 4*x^3 + 4*err := by
  have h₀ := (decode x y z bias).1
  unfold fits at h
  grind

-- Negating all four observations turns reversed traversal into forward
-- traversal with negated bias and errors of unchanged magnitude.
theorem sharp_threshold (x y z err : R) (hx : 0 ≤ x^3) :
    (∃ y' z' p q a b c d : R, y'^2 + z'^2 = y^2 + z^2 ∧
      fits x y z p err a b c d ∧
      fits x y' z' q err (-a) (-b) (-c) (-d)) ↔ x^3 ≤ err := by
  constructor
  · rintro ⟨y', z', p, q, a, b, c, d, _, hf, hr⟩
    have f := (contrast hf).1
    have r := (contrast hr).1
    grind
  · intro he
    refine ⟨-y, -z, 3*x*y*z, 3*x*y*z, y^3+z^3, -y^3-z^3,
      y^3-z^3, -y^3+z^3, ?_, ?_, ?_⟩
    · grind
    · simp only [fits, cubic]
      grind
    · simp only [fits, cubic]
      grind

def spanWithin (a b c d width : R) : Prop :=
  ∃ l : R, (l ≤ a ∧ a ≤ l + width) ∧ (l ≤ b ∧ b ≤ l + width) ∧
    (l ≤ c ∧ c ≤ l + width) ∧ (l ≤ d ∧ d ≤ l + width)

theorem fixed_input (x y z err : R) :
    (∃ p q a b c d : R, fits x y z p err a b c d ∧
      fits x y z q err (-a) (-b) (-c) (-d)) ↔
    spanWithin (orbit x y z) (orbit x (-y) (-z))
      (orbit (-x) y (-z)) (orbit (-x) (-y) z) (2*err) := by
  classical
  constructor
  · rintro ⟨p, q, a, b, c, d, hf, hr⟩
    unfold fits at hf hr
    let A := orbit x y z
    let B := orbit x (-y) (-z)
    let C := orbit (-x) y (-z)
    let D := orbit (-x) (-y) z
    refine ⟨(if A ≤ B ∧ A ≤ C ∧ A ≤ D then A else
      if B ≤ C ∧ B ≤ D then B else if C ≤ D then C else D), ?_⟩
    dsimp [A, B, C, D]
    grind
  · rintro ⟨l, h⟩
    have h0 : fits x y z (-l-err) err 0 0 0 0 := by
      unfold fits
      grind
    have hz : -(0 : R) = 0 := by grind
    exact ⟨-l-err, -l-err, 0, 0, 0, 0, h0, by simpa only [hz] using h0⟩

variable {I : Type}

def compatible (a b : I → R) (e : R) : Prop :=
  ∃ p q : R, ∃ w : I → R, ∀ i,
    (-e ≤ w i - (a i + p) ∧ w i - (a i + p) ≤ e) ∧
    (-e ≤ w i - (b i + q) ∧ w i - (b i + q) ≤ e)

def inWindow (f : I → R) (width : R) : Prop :=
  ∃ l, ∀ i, l ≤ f i ∧ f i ≤ l + width

theorem common_reading (a b : I → R) (e : R) (he : 0 ≤ e) :
    compatible a b e ↔ inWindow (fun i => a i - b i) (4*e) := by
  classical
  constructor
  · rintro ⟨p,q,w,h⟩
    refine ⟨q-p-2*e, fun i => ?_⟩
    have hi := h i
    grind
  · rintro ⟨l,h⟩
    refine ⟨0,l+2*e,fun i => if a i ≤ b i+l+2*e then a i+e else b i+l+3*e, ?_⟩
    intro i
    have hi := h i
    grind

def volumes (x y z : R) : Fin 4 → R
  | 0 => orbit x y z
  | 1 => orbit x (-y) (-z)
  | 2 => orbit (-x) y (-z)
  | _ => orbit (-x) (-y) z

theorem joint_noise {U : Type} (arc : U → Fin 3 → R)
    (x y z : U → R) (u : U) (allowed : U → Prop)
    (δ ε : R) (hd : 0 ≤ δ) (he : 0 ≤ ε) :
    (∃ w, allowed w ∧ compatible (arc u) (arc w) δ ∧
      compatible (volumes (x u) (y u) (z u))
        (fun j => -volumes (x w) (y w) (z w) j) ε) ↔
    (∃ w, allowed w ∧
      inWindow (fun i => arc u i - arc w i) (4*δ) ∧
      inWindow (fun j => volumes (x u) (y u) (z u) j +
        volumes (x w) (y w) (z w) j) (4*ε)) := by
  have hs : ∀ a b : R, a - -b = a + b := by intro a b; grind
  simp only [common_reading _ _ δ hd, common_reading _ _ ε he, hs]

theorem opposite_cubes (a b : R) (h : a^3 + b^3 = 0) : b = -a := by
  apply Classical.byContradiction
  intro hn
  have hp := OrderedRing.sq_pos (a := a+b) (by grind)
  have hq := OrderedRing.sq_nonneg (a := a-b)
  have hr : 0 < (a+b)^2 + 3*(a-b)^2 := by grind
  have ht := OrderedRing.mul_pos hp hr
  have eq : (a+b)^2*((a+b)^2 + 3*(a-b)^2) = 4*(a+b)*(a^3+b^3) := by grind
  rw [eq, h] at ht
  grind

theorem critical_direction (x y z r s : R) (hx : 0 ≤ x^3) :
    inWindow (fun i => volumes x y z i + volumes x r s i) (4*x^3) ↔
      r = -y ∧ s = -z := by
  constructor
  · rintro ⟨l,h⟩
    have a := h 0
    have b := h 1
    have c := h 2
    have d := h 3
    simp only [volumes, cubic] at a b c d
    exact ⟨opposite_cubes _ _ (by grind), opposite_cubes _ _ (by grind)⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨-2*x^3-6*x*y*z, fun i => ?_⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> simp only [volumes, cubic] <;> grind

theorem critical_joint (arc : R → R → Fin 3 → R)
    (x y z δ : R) (hx : 0 ≤ x^3) (hd : 0 ≤ δ) :
    (∃ r s, r^2+s^2 = y^2+z^2 ∧
      compatible (arc y z) (arc r s) δ ∧
      compatible (volumes x y z) (fun i => -volumes x r s i) (x^3)) ↔
    inWindow (fun i => arc y z i - arc (-y) (-z) i) (4*δ) := by
  have hs : ∀ a b : R, a - -b = a + b := by intro a b; grind
  simp only [common_reading _ _ δ hd, common_reading _ _ (x^3) hx,
    hs, critical_direction x y z _ _ hx]
  constructor
  · rintro ⟨r,s,_,ha,rfl,rfl⟩
    exact ha
  · intro ha
    exact ⟨-y,-z,by grind,ha,rfl,rfl⟩

theorem cube_sum_bound (a b h : R)
    (lo : -2*h ≤ a^3+b^3) (hi : a^3+b^3 ≤ 2*h) :
    -8*h ≤ (a+b)^3 ∧ (a+b)^3 ≤ 8*h := by
  have hq := OrderedRing.sq_nonneg (a := a-b)
  have eq : 4*(a^3+b^3) = (a+b)^3 + 3*((a+b)*(a-b)^2) := by grind
  by_cases hp : 0 ≤ a+b
  · have ht := OrderedRing.mul_nonneg hp hq
    have hu := OrderedRing.mul_nonneg hp (OrderedRing.sq_nonneg (a := a+b))
    grind
  · have hn : 0 ≤ -(a+b) := by grind
    have ht := OrderedRing.mul_nonneg hn hq
    have hu := OrderedRing.mul_nonneg hn (OrderedRing.sq_nonneg (a := a+b))
    grind

theorem near_antipode (x y z r s h : R)
    (hw : inWindow (fun i => volumes x y z i + volumes x r s i) (4*(x^3+h))) :
    (-8*h ≤ (y+r)^3 ∧ (y+r)^3 ≤ 8*h) ∧
    (-8*h ≤ (z+s)^3 ∧ (z+s)^3 ≤ 8*h) := by
  obtain ⟨l, hwin⟩ := hw
  have a := hwin 0
  have b := hwin 1
  have c := hwin 2
  have d := hwin 3
  simp only [volumes, cubic] at a b c d
  constructor <;> apply cube_sum_bound <;> grind

theorem near_antipode_sharp (x y z : R) (hx : 0 ≤ x^3) (hy : 0 ≤ y^3) :
    y^2+(-z)^2 = y^2+z^2 ∧
    compatible (volumes x y z) (fun i => -volumes x y (-z) i) (x^3+y^3) ∧
    (y+y)^3 = 8*y^3 := by
  refine ⟨by grind, ?_, by grind⟩
  rw [common_reading _ _ _ (by grind)]
  refine ⟨-2*(x^3+y^3), fun i => ?_⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> simp only [volumes, cubic] <;> grind

theorem square_cap (a b : R) (lo : -b ≤ a) (hi : a ≤ b) : a^2 ≤ b^2 := by
  have hp := OrderedRing.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ b+a by grind)
  grind

theorem cube_cap (a b : R) (hi : a^3 ≤ b^3) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have hp : 0 < a-b := by grind
  have hp2 := OrderedRing.sq_pos (a := a-b) (by grind)
  have hq := OrderedRing.sq_nonneg (a := a+b)
  have ht := OrderedRing.mul_pos hp (show 0 < (a-b)^2+3*(a+b)^2 by grind)
  grind

theorem chord_cap (a b : Fin 3 → R) (δ : R) (hd : 0 ≤ δ)
    (ha : compatible a b δ) :
    ((a 1-b 1)-(a 0-b 0))^2 + ((a 2-b 2)-(a 0-b 0))^2 ≤ 32*δ^2 := by
  obtain ⟨l,h⟩ := (common_reading a b δ hd).mp ha
  have h0 := h 0
  have cap (i : Fin 3) : ((a i-b i)-(a 0-b 0))^2 ≤ (4*δ)^2 := by
    have hi := h i
    apply square_cap <;> grind
  have h1 := cap 1
  have h2 := cap 2
  grind

theorem joint_radius (a b : Fin 3 → R) (x y z r s δ k : R)
    (hd : 0 ≤ δ) (he : 0 ≤ x^3+k^3) (hc : y^2+z^2 = r^2+s^2)
    (hl : 100*((y-r)^2+(z-s)^2) ≤
      9*(((a 1-b 1)-(a 0-b 0))^2 + ((a 2-b 2)-(a 0-b 0))^2))
    (ha : compatible a b δ)
    (hv : compatible (volumes x y z) (fun i => -volumes x r s i) (x^3+k^3)) :
    25*(y^2+z^2) ≤ 18*δ^2+50*k^2 := by
  have hw := (common_reading _ _ _ he).mp hv
  have hs : ∀ u v : R, u - -v = u + v := by intro u v; grind
  simp only [hs] at hw
  obtain ⟨hy,hz⟩ := near_antipode x y z r s (k^3) hw
  have bound (u : R) (h : -8*k^3 ≤ u^3 ∧ u^3 ≤ 8*k^3) : u^2 ≤ (2*k)^2 := by
    apply square_cap <;> apply cube_cap <;> grind
  have h1 := bound _ hy
  have h2 := bound _ hz
  have h3 := chord_cap a b δ hd ha
  grind

theorem transverse_lower (u v : R) :
    39*(u^2+v^2) ≤ 4*((-3*u+v)^2+(u+5*v)^2) := by
  have h1 := OrderedRing.sq_nonneg (a := u+8*v)
  have h2 := OrderedRing.sq_nonneg (a := v)
  grind

theorem contrast_lower (u v c A B : R) (hc : 3*c^2 = 4)
    (hr : 25*((A-c*(-3*u+v))^2+(B-c*(u+5*v))^2) ≤ u^2+v^2) :
    100*(u^2+v^2) ≤ 9*(A^2+B^2) := by
  have hm := transverse_lower u v
  have he : 3*((c*(-3*u+v))^2+(c*(u+5*v))^2) =
      4*((-3*u+v)^2+(u+5*v)^2) := by
    have eq := congrArg (fun t => t*((-3*u+v)^2+(u+5*v)^2)) hc
    grind
  have h1 := OrderedRing.sq_nonneg (a := A+16*(A-c*(-3*u+v)))
  have h2 := OrderedRing.sq_nonneg (a := B+16*(B-c*(u+5*v)))
  have h3 := OrderedRing.sq_nonneg (a := u)
  have h4 := OrderedRing.sq_nonneg (a := v)
  grind

theorem joint_from_remainder (a b : Fin 3 → R) (x y z r s δ k u v c : R)
    (hd : 0 ≤ δ) (he : 0 ≤ x^3+k^3) (hc : y^2+z^2 = r^2+s^2)
    (hn : (y-r)^2+(z-s)^2 ≤ u^2+v^2) (hs : 3*c^2 = 4)
    (hr : 1024^2 * (((a 1-b 1)-(a 0-b 0)-c*(-3*u+v))^2 +
      ((a 2-b 2)-(a 0-b 0)-c*(u+5*v))^2) ≤ 2*140^2*(u^2+v^2))
    (ha : compatible a b δ)
    (hv : compatible (volumes x y z) (fun i => -volumes x r s i) (x^3+k^3)) :
    25*(y^2+z^2) ≤ 18*δ^2+50*k^2 := by
  apply joint_radius a b x y z r s δ k hd he hc _ ha hv
  have hu := OrderedRing.sq_nonneg (a := u)
  have hv' := OrderedRing.sq_nonneg (a := v)
  have ht := contrast_lower u v c ((a 1-b 1)-(a 0-b 0))
    ((a 2-b 2)-(a 0-b 0)) hs (by grind)
  grind

def seven (f : Fin 7 → R) : R :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

theorem seven_bound (f : Fin 7 → R) (D : R)
    (h : ∀ i, -10*D ≤ 1024*f i ∧ 1024*f i ≤ 10*D) :
    -70*D ≤ 1024*seven f ∧ 1024*seven f ≤ 70*D := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  unfold seven
  grind

theorem outer_contrast (a b L : Fin 3 → R) (e : Fin 3 → Fin 7 → R)
    (inner D : R) (i : Fin 3)
    (hp : ∀ j, a j-b j = inner + L j + seven (e j))
    (he : ∀ j k, -10*D ≤ 1024*e j k ∧ 1024*e j k ≤ 10*D) :
    1024^2*((a i-b i)-(a 0-b 0)-(L i-L 0))^2 ≤ 140^2*D^2 := by
  have h1 := seven_bound _ D (he i)
  have h0 := seven_bound _ D (he 0)
  have hi := hp i
  have hz := hp 0
  have h := square_cap (1024*((a i-b i)-(a 0-b 0)-(L i-L 0))) (140*D)
    (by grind) (by grind)
  grind

theorem joint_from_edges (a b L : Fin 3 → R) (e : Fin 3 → Fin 7 → R)
    (x y z r s δ k u v c D inner : R)
    (hd : 0 ≤ δ) (he : 0 ≤ x^3+k^3) (hc : y^2+z^2 = r^2+s^2)
    (hn : (y-r)^2+(z-s)^2 ≤ u^2+v^2) (hs : 3*c^2 = 4)
    (hD : D^2 = u^2+v^2)
    (hp : ∀ j, a j-b j = inner + L j + seven (e j))
    (h0 : L 0 = c*(u-2*v)) (h1 : L 1 = c*(-2*u-v)) (h2 : L 2 = c*(2*u+3*v))
    (hb : ∀ j i, -10*D ≤ 1024*e j i ∧ 1024*e j i ≤ 10*D)
    (ha : compatible a b δ)
    (hv : compatible (volumes x y z) (fun i => -volumes x r s i) (x^3+k^3)) :
    25*(y^2+z^2) ≤ 18*δ^2+50*k^2 := by
  apply joint_from_remainder a b x y z r s δ k u v c hd he hc hn hs _ ha hv
  have ht := outer_contrast a b L e inner D 1 hp hb
  have hw := outer_contrast a b L e inner D 2 hp hb
  have hl : L 1-L 0 = c*(-3*u+v) := by grind
  have hm : L 2-L 0 = c*(u+5*v) := by grind
  rw [hl, hD] at ht
  rw [hm, hD] at hw
  grind

theorem product_bounds (a b A B : R) (ha : -A ≤ a ∧ a ≤ A)
    (hb : -B ≤ b ∧ b ≤ B) : -(A*B) ≤ a*b ∧ a*b ≤ A*B := by
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ A+a by grind) (show 0 ≤ B+b by grind)
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ A-a by grind) (show 0 ≤ B-b by grind)
  have h3 := OrderedRing.mul_nonneg (show 0 ≤ A+a by grind) (show 0 ≤ B-b by grind)
  have h4 := OrderedRing.mul_nonneg (show 0 ≤ A-a by grind) (show 0 ≤ B+b by grind)
  grind

theorem edge_secant (g L m c D : R)
    (hl : -(2*D) ≤ L ∧ L ≤ 2*D)
    (hg : -(3*D) ≤ 1024*(g-L) ∧ 1024*(g-L) ≤ 3*D)
    (hm : -2 ≤ m ∧ m ≤ 2)
    (hs : -2 ≤ 1024*(m-c) ∧ 1024*(m-c) ≤ 2) :
    -10*D ≤ 1024*(m*g-c*L) ∧ 1024*(m*g-c*L) ≤ 10*D := by
  have h1 := product_bounds _ _ _ _ hm hg
  have h2 := product_bounds _ _ _ _ hs hl
  grind

theorem common_denominator (g L Q t D : R)
    (ht : 0 ≤ t) (ht' : 1024^2*t ≤ 1)
    (hl : -(2*D) ≤ L ∧ L ≤ 2*D)
    (hq : -(2*D) ≤ 1024*Q ∧ 1024*Q ≤ 2*D)
    (hg : (1+t)*g = L+Q) :
    -(3*D) ≤ 1024*(g-L) ∧ 1024*(g-L) ≤ 3*D := by
  have h1 := product_bounds (2*1024*t) L 1 (2*D) (by grind) hl
  have up : 1024*(g-L) ≤ 3*D := by
    apply Classical.byContradiction
    intro hn
    have hp := OrderedRing.mul_nonneg ht (show 0 ≤ g-L by grind)
    grind
  have lo : -(3*D) ≤ 1024*(g-L) := by
    apply Classical.byContradiction
    intro hn
    have hp := OrderedRing.mul_nonneg ht (show 0 ≤ L-g by grind)
    grind
  exact ⟨lo,up⟩

theorem edge_from_quadratic (g L Q t m c D : R)
    (ht : 0 ≤ t) (ht' : 1024^2*t ≤ 1)
    (hl : -(2*D) ≤ L ∧ L ≤ 2*D)
    (hq : -(2*D) ≤ 1024*Q ∧ 1024*Q ≤ 2*D)
    (hg : (1+t)*g = L+Q)
    (hm : -2 ≤ m ∧ m ≤ 2)
    (hs : -2 ≤ 1024*(m-c) ∧ 1024*(m-c) ≤ 2) :
    -10*D ≤ 1024*(m*g-c*L) ∧ 1024*(m*g-c*L) ≤ 10*D :=
  edge_secant g L m c D hl (common_denominator g L Q t D ht ht' hl hq hg) hm hs

theorem slope_square (z m : R) (hl : 255 ≤ 512*z) (hu : 512*z ≤ 257)
    (hm : m^2*(1-z^2) = 1) :
    1 ≤ m^2 ∧ 5*m^2 ≤ 7 ∧
    -17 ≤ 2048*(4*z^2-1) ∧ 2048*(4*z^2-1) ≤ 17 := by
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ 512*z-255 by grind)
    (show 0 ≤ 512*z+255 by grind)
  have h2 := square_cap (512*z) 257 (by grind) hu
  have h3 := OrderedRing.sq_nonneg (a := m*z)
  have h4 := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := m))
    (show 0 ≤ 2-7*z^2 by grind)
  grind

theorem negative_unit (a : R) (hn : a ≤ 0) (ha : 1 ≤ a^2) : a ≤ -1 := by
  apply Classical.byContradiction
  intro h
  have hp := OrderedRing.mul_pos (show 0 < 1+a by grind) (show 0 < 1-a by grind)
  grind

theorem slope_control (z m c : R) (hl : 255 ≤ 512*z) (hu : 512*z ≤ 257)
    (hm : m^2*(1-z^2) = 1) (hc : 3*c^2 = 4) (mn : m ≤ 0) (cn : c ≤ 0) :
    (-2 ≤ m ∧ m ≤ 2) ∧ (-2 ≤ 1024*(m-c) ∧ 1024*(m-c) ≤ 2) := by
  obtain ⟨h1,h2,h3,h4⟩ := slope_square z m hl hu hm
  have ha := negative_unit m mn h1
  have hb := negative_unit c cn (by grind)
  have hp := product_bounds (2048*(4*z^2-1)) (5*m^2) 17 7
    ⟨h3,h4⟩ ⟨by grind,h2⟩
  have hs : 0 ≤ -m-c-2 := by grind
  constructor
  · have hh := OrderedRing.sq_nonneg (a := m+2)
    grind
  constructor
  · apply Classical.byContradiction
    intro hn
    have ht := OrderedRing.mul_nonneg hs (show 0 ≤ c-m by grind)
    grind
  · apply Classical.byContradiction
    intro hn
    have ht := OrderedRing.mul_nonneg hs (show 0 ≤ m-c by grind)
    grind

theorem edge_from_mean_value (g L Q t m c D z : R)
    (ht : 0 ≤ t) (ht' : 1024^2*t ≤ 1)
    (hl : -(2*D) ≤ L ∧ L ≤ 2*D)
    (hq : -(2*D) ≤ 1024*Q ∧ 1024*Q ≤ 2*D)
    (hg : (1+t)*g = L+Q)
    (hz : 255 ≤ 512*z ∧ 512*z ≤ 257)
    (hm : m^2*(1-z^2) = 1) (hc : 3*c^2 = 4) (mn : m ≤ 0) (cn : c ≤ 0) :
    -10*D ≤ 1024*(m*g-c*L) ∧ 1024*(m*g-c*L) ≤ 10*D := by
  obtain ⟨hm', hs⟩ := slope_control z m c hz.1 hz.2 hm hc mn cn
  exact edge_from_quadratic g L Q t m c D ht ht' hl hq hg hm' hs

#print axioms edge_from_mean_value
#print axioms negative_unit
#print axioms slope_control
#print axioms slope_square
#print axioms edge_from_quadratic
#print axioms common_denominator
#print axioms product_bounds
#print axioms edge_secant
#print axioms joint_from_edges
#print axioms seven_bound
#print axioms outer_contrast
#print axioms joint_from_remainder
#print axioms transverse_lower
#print axioms contrast_lower
#print axioms joint_radius
#print axioms square_cap
#print axioms cube_cap
#print axioms chord_cap
#print axioms near_antipode_sharp
#print axioms near_antipode
#print axioms cube_sum_bound
#print axioms critical_joint
#print axioms opposite_cubes
#print axioms critical_direction
#print axioms joint_noise
#print axioms common_reading
#print axioms fixed_input
#print axioms sharp_threshold
#print axioms contrast
#print axioms conjugate_octant
#print axioms inner_gap
#print axioms antipodal
#print axioms reverse
#print axioms cubic
#print axioms decode
end NativeFourAxis
