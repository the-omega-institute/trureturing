import NativeSlotLocalGap
namespace NativeSlotBoxes
open NativeSlotLocalGap
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def leaf (x y z h : ℕ) : Bool :=
  let D := 65536
  let a := x+h
  let b := y+h
  let c := z+h
  let r := 91983*(D^2+a^2+b^2+c^2)
  decide (a < y ∨ b < z ∨ 415*D < x*1000 ∨ D < x+y+z ∨
    (3495*D ≤ x*10000 ∧ a*10000 ≤ 3512*D ∧ 2157*D ≤ y*10000 ∧
      b*10000 ≤ 2174*D ∧ c*1000 ≤ D) ∨
    r+100000*(b^2+c^2) < 100000*(D^2+x^2) ∨
    r < 100000*(D^2+x*y+x*z+y*z) ∨
    2*r+100000*(2*a*b+c^2) < 100000*(D^2+x^2+y^2+2*D*(x+y)))

def both (a h : ℕ) (f : ℕ → Bool) := f a && f (a+h)
def check : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,x,y,z => leaf x y z 1
  | n+1,x,y,z => leaf x y z (2^(n+1)) ||
      both x (2^n) fun i => both y (2^n) fun j => both z (2^n) fun k => check n i j k

theorem certificate : check 15 0 0 0 = true := by decide +kernel


def inside (x : ℝ) (a h : ℕ) := (a:ℝ) ≤ 65536*x ∧ 65536*x ≤ (a:ℝ)+h

theorem splitBox (x : ℝ) (a h : ℕ) (f : ℕ → Bool)
    (i : inside x a (h*2)) (c : both a h f = true) :
    ∃ b, inside x b h ∧ f b = true := by
  simp only [both,Bool.and_eq_true] at c
  unfold inside at *
  push_cast at i
  rcases le_total (65536*x) ((a:ℝ)+h) with l|l
  · exact ⟨a,⟨i.1,l⟩,c.1⟩
  exact ⟨a+h,by push_cast; constructor <;> linarith [i.2],c.2⟩

theorem cover (x y z : ℝ) (n a b c : ℕ)
    (i : inside x a (2^n)) (j : inside y b (2^n)) (k : inside z c (2^n))
    (v : check n a b c = true) :
    ∃ A B C h, inside x A h ∧ inside y B h ∧ inside z C h ∧ leaf A B C h = true := by
  induction n generalizing a b c with
  | zero => exact ⟨a,b,c,1,i,j,k,v⟩
  | succ n ih =>
    rw [check,Bool.or_eq_true] at v
    rcases v with e|e
    · exact ⟨a,b,c,_,i,j,k,e⟩
    rw [pow_succ] at i j k
    obtain ⟨A,u,g⟩ := splitBox _ _ _ _ i e
    obtain ⟨B,w,r⟩ := splitBox _ _ _ _ j g
    obtain ⟨C,t,s⟩ := splitBox _ _ _ _ k r
    exact ih A B C u w t s

def criterion (x y z h : ℝ) : Prop :=
  let D : ℝ := 65536
  let a := x+h
  let b := y+h
  let c := z+h
  let r := 91983*(D^2+a^2+b^2+c^2)
  (a < y ∨ b < z ∨ 415*D < x*1000 ∨ D < x+y+z ∨
    (3495*D ≤ x*10000 ∧ a*10000 ≤ 3512*D ∧ 2157*D ≤ y*10000 ∧
      b*10000 ≤ 2174*D ∧ c*1000 ≤ D) ∨
    r+100000*(b^2+c^2) < 100000*(D^2+x^2) ∨
    r < 100000*(D^2+x*y+x*z+y*z) ∨
    2*r+100000*(2*a*b+c^2) < 100000*(D^2+x^2+y^2+2*D*(x+y)))

theorem castLeaf (a b c h : ℕ) (v : leaf a b c h = true) : criterion a b c h := by
  simp only [leaf,decide_eq_true_eq] at v
  unfold criterion
  dsimp only
  exact_mod_cast v


theorem narrow (x y z : ℝ) (oz : 0 ≤ z) (zy : z ≤ y) (yx : y ≤ x)
    (mx : x ≤ 415/1000) (sum : x+y+z ≤ 1)
    (u : U x y z ≤ T*N x y z) (v : V x y z ≤ T*N x y z)
    (w : W x y z ≤ T*N x y z) :
    |x-X| ≤ 1/1000 ∧ |y-Y| ≤ 1/1000 ∧ |z| ≤ 1/1000 := by
  have i (s : ℝ) (l : 0 ≤ s) (r : s ≤ x) : inside s 0 (2^15) := by
    norm_num [inside]
    constructor <;> linarith
  obtain ⟨a,b,c,h,ha,hb,hc,e⟩ := cover x y z 15 0 0 0
    (i x (by linarith) le_rfl) (i y (by linarith) yx) (i z oz (zy.trans yx)) certificate
  have f := castLeaf a b c h e
  unfold inside at ha hb hc
  have root := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have l : 223606/100000 ≤ Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have r : Real.sqrt 5 ≤ 223607/100000 := by nlinarith [Real.sqrt_nonneg 5]
  have t : T*N x y z ≤ 91983/100000*N x y z :=
    mul_le_mul_of_nonneg_right (by unfold T; linarith) (by unfold N; positivity)
  have g (m : ℕ) (s : ℝ) (p : (m:ℝ) ≤ 65536*s ∧ 65536*s ≤ (m:ℝ)+h) :
      (m:ℝ)^2 ≤ (65536*s)^2 ∧ (65536*s)^2 ≤ ((m:ℝ)+h)^2 :=
    ⟨pow_le_pow_left₀ (by positivity) p.1 2,
     pow_le_pow_left₀ ((Nat.cast_nonneg m).trans p.1) p.2 2⟩
  have ga := g a x ha
  have gb := g b y hb
  have gc := g c z hc
  have j := u.trans t
  have k := v.trans t
  have o := w.trans t
  unfold U N at j
  unfold V N at k
  unfold W N at o
  unfold criterion at f
  dsimp only at f
  rcases f with e|e|e|e|e|e|e|e
  · linarith
  · linarith
  · linarith
  · linarith
  · unfold X Y
    rw [abs_le,abs_le,abs_le]
    obtain ⟨e1,e2,e3,e4,e5⟩ := e
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      linarith only [e1,e2,e3,e4,e5,ha,hb,hc,l,r,oz]
  · linarith only [j,e,ga,gb,gc]
  · have ab := mul_le_mul ha.1 hb.1 (Nat.cast_nonneg b) ((Nat.cast_nonneg a).trans ha.1)
    have ac := mul_le_mul ha.1 hc.1 (Nat.cast_nonneg c) ((Nat.cast_nonneg a).trans ha.1)
    have bc := mul_le_mul hb.1 hc.1 (Nat.cast_nonneg c) ((Nat.cast_nonneg b).trans hb.1)
    linarith only [k,e,ga,gb,gc,ab,ac,bc]
  · have ab := mul_le_mul ha.2 hb.2 ((Nat.cast_nonneg b).trans hb.1) (by positivity)
    linarith only [o,e,ga,gb,gc,ab,ha,hb]


theorem reduced (x y z : ℝ) (oz : 0 ≤ z) (zy : z ≤ y) (yx : y ≤ x)
    (mx : x ≤ 415/1000) (sum : x+y+z ≤ 1)
    (h : ∀ i j, i ≠ j → score x y z i j ≤ T) :
    x = X ∧ y = Y ∧ z = 0 := by
  have aux (i j : Fin 64) (ne : i ≠ j) (v : ℝ)
      (e : dot (out x y z i) (out x y z j) = 16*v) : v ≤ T*N x y z := by
    have r := h i j ne
    unfold score at r
    rw [e,div_le_iff₀ (by unfold N; positivity)] at r
    linarith [le_abs_self (16*v)]
  have u : U x y z ≤ T*N x y z := by
    apply aux 0 27 (by decide)
    norm_num [dot,out,mul,rot,sg,conjH,U]
    ring
  have v : V x y z ≤ T*N x y z := by
    apply aux 0 63 (by decide)
    norm_num [dot,out,mul,rot,sg,conjH,V]
    ring
  have w : W x y z ≤ T*N x y z := by
    apply aux 1 32 (by decide)
    norm_num [dot,out,mul,rot,sg,conjH,W]
    ring
  obtain ⟨a,b,c⟩ := narrow x y z oz zy yx mx sum u v w
  let d := max |x-X| (max |y-Y| |z|)
  have dx : |x-X| ≤ d := le_max_left _ _
  have dy : |y-Y| ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
  have dz : |z| ≤ d := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases p : 0 < d
  · have m : d = |x-X| ∨ d = |y-Y| ∨ d = |z| := by
      unfold d
      rcases max_choice |x-X| (max |y-Y| |z|) with e|e
      · exact Or.inl e
      rw [e]
      exact Or.inr (max_choice _ _)
    obtain ⟨i,j,ne,t⟩ := NativeSlotLocalGap.strict _ _ _ d p (max_le a (max_le b c)) dx dy dz m
    rw [add_sub_cancel,add_sub_cancel] at t
    exact ((h i j ne).not_gt t).elim
  push Not at p
  rw [abs_le] at dx dy dz
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms reduced
#print axioms certificate
end NativeSlotBoxes
