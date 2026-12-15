import Mathlib.Tactic
namespace NativeSlotLocalGap
noncomputable section
def X := (1+3*Real.sqrt 5)/22
def Y := (7-Real.sqrt 5)/22
def T := (18+Real.sqrt 5)/22
def N (x y z : ℝ) := 1+x^2+y^2+z^2
def U (x y z : ℝ) := 1+x^2-y^2-z^2
def V (x y z : ℝ) := 1+x*y+x*z+y*z
def W (x y z : ℝ) := (1+(x-y)^2+2*(x+y)-z^2)/2

theorem base : U X Y 0 = T*N X Y 0 ∧ V X Y 0 = T*N X Y 0 ∧ W X Y 0 = T*N X Y 0 := by
  unfold U V W N X Y T
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have f := congrArg (fun x => x*Real.sqrt 5) e
  change Real.sqrt 5 ^ 2 * Real.sqrt 5 = 5 * Real.sqrt 5 at f
  constructor
  · linarith
  constructor <;> linarith

theorem prod (u a d : ℝ) (h : |u| ≤ 1/100) (p : |a| ≤ d) :
    -(d/100) ≤ u*a ∧ u*a ≤ d/100 := by
  have e := mul_le_mul h p (abs_nonneg a) (by norm_num)
  rw [← abs_mul] at e
  apply abs_le.mp
  linarith

set_option maxHeartbeats 3000000
theorem localGap (a b c d : ℝ) (p : 0 < d) (q : d ≤ 1/1000)
    (ha : |a| ≤ d) (hb : |b| ≤ d) (hc : |c| ≤ d)
    (m : d = |a| ∨ d = |b| ∨ d = |c|) :
    let x := X+a
    let y := Y+b
    let r := T*N x y c
    r < U x y c ∨ r < V x y c ∨ r < V x y (-c) ∨ r < W x y c := by
  intro x y r
  by_contra! h
  obtain ⟨h1,h2,h3,h4⟩ := h
  have root := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have l : 2236/1000 ≤ Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have u : Real.sqrt 5 ≤ 2237/1000 := by nlinarith [Real.sqrt_nonneg 5]
  have ax := abs_le.mp ha
  have by' := abs_le.mp hb
  have cz := abs_le.mp hc
  have near (v z : ℝ) (hv : |v| ≤ d) (hz : |z| ≤ 1/100) :=
    prod z v d hz hv
  have ta := near a (T*(2*X+a)-645/1000) ha (by
    unfold X T
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left ax.2 (Real.sqrt_nonneg 5),
      mul_le_mul_of_nonneg_left ax.1 (Real.sqrt_nonneg 5),
      mul_le_mul_of_nonneg_right u p.le])
  have tb := near b (T*(2*Y+b)-398/1000) hb (by
    unfold Y T
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left by'.2 (Real.sqrt_nonneg 5),
      mul_le_mul_of_nonneg_left by'.1 (Real.sqrt_nonneg 5),
      mul_le_mul_of_nonneg_right u p.le])
  have tc := near c (T*c) hc (by
    unfold T
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left cz.2 (Real.sqrt_nonneg 5),
      mul_le_mul_of_nonneg_left cz.1 (Real.sqrt_nonneg 5),
      mul_le_mul_of_nonneg_right u p.le])
  have nr : r ≤ T*N X Y 0 + 645/1000*a + 398/1000*b + 3*d/100 := by
    unfold r x y N
    linarith only [ta.2,tb.2,tc.2]
  have g0 := near a (2*X+a-701/1000) ha (by
    unfold X; rw [abs_le]; constructor <;> linarith only [ax,by',cz,l,u,q])
  have g1 := near b (2*Y+b-433/1000) hb (by
    unfold Y; rw [abs_le]; constructor <;> linarith only [ax,by',cz,l,u,q])
  have g2 := near c (c) hc (by
    rw [abs_le]; constructor <;> linarith only [ax,by',cz,l,u,q])
  have g3 := near a (Y+b-217/1000) ha (by
    unfold Y; rw [abs_le]; constructor <;> linarith only [ax,by',cz,l,u,q])
  have g4 := near b (X-350/1000) hb (by
    unfold X; rw [abs_le]; constructor <;> linarith only [ax,by',cz,l,u,q])
  have g5 := near c (X+Y+a+b-567/1000) hc (by
    unfold X Y; rw [abs_le]; constructor <;> linarith only [ax,by',cz,l,u,q])
  have g6 := near a (1+X-Y+(a-b)/2-1134/1000) ha (by
    unfold X Y; rw [abs_le]; constructor <;> linarith only [ax,by',cz,l,u,q])
  have g7 := near b (1-X+Y-(a-b)/2-866/1000) hb (by
    unfold X Y; rw [abs_le]; constructor <;> linarith only [ax,by',cz,l,u,q])
  have bu := base.1
  have bv := base.2.1
  have bw := base.2.2
  unfold x y U at h1
  unfold U at bu
  unfold x y V at h2 h3
  unfold V at bv
  unfold x y W at h4
  unfold W at bw
  have i : 56*a-831*b ≤ 60*d := by linarith only [h1,bu,nr,g0,g1,g2]
  have j : -428*a-48*b+567*c ≤ 60*d := by linarith only [h2,bv,nr,g3,g4,g5]
  have k : -428*a-48*b-567*c ≤ 60*d := by linarith only [h3,bv,nr,g3,g4,g5]
  have o : 489*a+468*b ≤ 60*d := by linarith only [h4,bw,nr,g6,g7,g2]
  rcases m with m|m|m <;> (rcases (abs_eq p.le).mp m.symm with s|s <;> linarith only [s,i,j,k,o,p])
structure H where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def mul (x y : H) : H :=
  ⟨x.a*y.a-x.b*y.b-x.c*y.c-x.d*y.d,
   x.a*y.b+x.b*y.a+x.c*y.d-x.d*y.c,
   x.a*y.c-x.b*y.d+x.c*y.a+x.d*y.b,
   x.a*y.d+x.b*y.c-x.c*y.b+x.d*y.a⟩
def dot (x y : H) := x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d
def sg (n : ℕ) : ℝ := if n%2 = 0 then 1 else -1
def rot (n : ℕ) : H := ⟨1,sg n,sg (n/2),sg (n/4)⟩
def conjH (q : H) : H := ⟨q.a,-q.b,-q.c,-q.d⟩
def out (x y z : ℝ) (i : Fin 64) :=
  mul (mul (rot (i.val/8)) ⟨1,x,y,z⟩) (conjH (rot (i.val%8)))
def score (x y z : ℝ) (i j : Fin 64) :=
  |dot (out x y z i) (out x y z j)|/(16*N x y z)

theorem length (x y z : ℝ) (i : Fin 64) :
    dot (out x y z i) (out x y z i) = 16*N x y z := by
  have m (s t : H) : dot (mul s t) (mul s t) = dot s s * dot t t := by
    unfold dot mul
    ring
  have sq (n : ℕ) : sg n * sg n = 1 := by unfold sg; split <;> norm_num
  unfold out
  rw [m,m]
  simp [dot,rot,conjH,sq,N]
  ring

theorem strict (a b c d : ℝ) (p : 0 < d) (q : d ≤ 1/1000)
    (ha : |a| ≤ d) (hb : |b| ≤ d) (hc : |c| ≤ d)
    (m : d = |a| ∨ d = |b| ∨ d = |c|) :
    ∃ i j : Fin 64, i ≠ j ∧ T < score (X+a) (Y+b) c i j := by
  have aux (x y z : ℝ) (i j : Fin 64) (v : ℝ)
      (e : dot (out x y z i) (out x y z j) = 16*v) (h : T*N x y z < v) :
      T < score x y z i j := by
    unfold score
    rw [e,lt_div_iff₀ (by unfold N; positivity)]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  rcases localGap a b c d p q ha hb hc m with h|h|h|h
  · refine ⟨0,27,by decide,aux _ _ _ _ _ _ ?_ h⟩
    norm_num [dot,out,mul,rot,sg,conjH,U]
    ring
  · refine ⟨0,63,by decide,aux _ _ _ _ _ _ ?_ h⟩
    norm_num [dot,out,mul,rot,sg,conjH,V]
    ring
  · refine ⟨0,18,by decide,aux _ _ _ _ _ _ ?_ h⟩
    norm_num [dot,out,mul,rot,sg,conjH,V]
    ring
  · refine ⟨1,32,by decide,aux _ _ _ _ _ _ ?_ h⟩
    norm_num [dot,out,mul,rot,sg,conjH,W]
    ring
#print axioms length
#print axioms strict
end
end NativeSlotLocalGap
