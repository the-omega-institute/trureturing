import NativeSlotHeightCheck
import NativeSlotSymmetry
namespace NativeSlotHeightMin
open NativeSlotSymmetry NativeSlotLocalGap
noncomputable section
set_option maxHeartbeats 4000000
structure Rules (P : ℤ → ℤ → ℤ → ℤ → Prop) : Prop where
  ab : ∀ {a b c d}, P a b c d → P b a c d
  bc : ∀ {a b c d}, P a b c d → P a c b d
  cd : ∀ {a b c d}, P a b c d → P a b d c
  flip : ∀ {a b c d}, P a b c d → P a b c (-d)

variable {P : ℤ → ℤ → ℤ → ℤ → Prop}

theorem positive (R : Rules P) {a b c d} (h : P a b c d) :
    P |a| |b| |c| |d| := by
  have f {w x y z} (u : P w x y z) : P w x y |z| := by
    rcases le_total 0 z with l|l
    · rwa [abs_of_nonneg l]
    rw [abs_of_nonpos l]
    exact R.flip u
  have g {w x y z} (u : P w x y z) : P |w| x y z :=
    R.ab (R.bc (R.cd (f (R.cd (R.bc (R.ab u))))))
  exact g (R.ab (g (R.ab (R.cd (f (R.cd (f h)))))))

theorem sorted (R : Rules P) {a b c d : ℤ} (h : P a b c d)
    (n : 0 < a^2+b^2+c^2+d^2) :
    ∃ w x y z, P w x y z ∧ 0 < w ∧ x ≤ w ∧ y ≤ x ∧ z ≤ y ∧ 0 ≤ z := by
  have f {w x y z} (u : P w x y z) : P (max w x) (min w x) y z := by
    rcases le_total w x with l|l
    · rw [max_eq_right l,min_eq_left l]; exact R.ab u
    rwa [max_eq_left l,min_eq_right l]
  have g {w x y z} (u : P w x y z) : P w (max x y) (min x y) z := by
    rcases le_total x y with l|l
    · rw [max_eq_right l,min_eq_left l]; exact R.bc u
    rwa [max_eq_left l,min_eq_right l]
  have k {w x y z} (u : P w x y z) : P w x (max y z) (min y z) := by
    rcases le_total y z with l|l
    · rw [max_eq_right l,min_eq_left l]; exact R.cd u
    rwa [max_eq_left l,min_eq_right l]
  have pos : 0 < max (max (max |a| |b|) |c|) |d| := by
    by_contra! bad
    simp only [max_le_iff,abs_nonpos_iff] at bad
    obtain ⟨⟨⟨r,s⟩,t⟩,v⟩ := bad
    simp [r,s,t,v] at n
  refine ⟨_,_,_,_,f (g (f (k (g (f (positive R h)))))),?_,?_,?_,?_,?_⟩
  all_goals have ha := abs_nonneg a; have hb := abs_nonneg b; have hc := abs_nonneg c; have hd := abs_nonneg d
  all_goals grind


def fits (x : H) := ∀ i j, i ≠ j →
    25*|dot (gate i x) (gate j x)| ≤ 23*(16*dot x x)

theorem preserve (k : Fin 5) (x : H) (h : fits x) : fits (tr k x) := by
  intro i j ne
  have neq : perm k i ≠ perm k j := by
    intro e
    apply ne
    simpa only [inv] using congrArg (perm k) e
  have p : 0 < factor k := by unfold factor; split <;> norm_num
  rw [commute,commute,sim,sim,abs_mul,abs_of_pos p]
  linarith [mul_le_mul_of_nonneg_left (h _ _ neq) p.le]

def valid (a b c d : ℤ) :=
  fits ⟨a,b,c,d⟩ ∧ a*a+b*b+c*c+d*d < 2105

theorem rules : Rules valid := by
  constructor
  · intro a b c d h
    constructor
    · exact preserve 0 ⟨a,b,c,d⟩ h.1
    linarith [h.2]
  · intro a b c d h
    constructor
    · exact preserve 1 ⟨a,b,c,d⟩ h.1
    linarith [h.2]
  · intro a b c d h
    constructor
    · exact preserve 2 ⟨a,b,c,d⟩ h.1
    linarith [h.2]
  · intro a b c d h
    constructor
    · rw [Int.cast_neg]; exact preserve 3 ⟨a,b,c,d⟩ h.1
    linarith [h.2]
theorem noSmall (a b c d : ℕ) (p : 0 < a) (q : b ≤ a) (r : c ≤ b) (s : d ≤ c)
    (l : a*a+b*b+c*c+d*d < 2105) (h : fits ⟨a,b,c,d⟩) : False := by
  have f := NativeSlotHeightCheck.exclude a b c d p q r s l
  simp only [NativeSlotHeightCheck.fails,decide_eq_true_eq] at f
  let bad (a b c d : ℝ) :=
    let r := 46*(a*a+b*b+c*c+d*d)
    r + 25*(2*b*c+d*d) < 25*(a*a+2*a*b+2*a*c+b*b+c*c) ∨
      r < 50*(a*a+b*c+b*d+c*d) ∨
      r < 50*(a*b+a*c+b*c+d*d) ∨
      r < 100*(a*b+c*d) ∨
      r + 50*(c*c+d*d) < 50*(a*a+b*b)
  have e : bad a b c d := by unfold bad; dsimp only; exact_mod_cast f
  suffices ∀ x y z t : ℝ, bad x y z t → fits ⟨x,y,z,t⟩ → False from this _ _ _ _ e h
  intro a b c d u v
  have aux (i j : Fin 64) (ne : i ≠ j) (w : ℝ)
      (g : dot (gate i ⟨a,b,c,d⟩) (gate j ⟨a,b,c,d⟩) = 8*w) :
      25*w ≤ 46*(a*a+b*b+c*c+d*d) := by
    have y := v i j ne
    rw [g] at y
    change 25*|8*w| ≤ 23*(16*(a*a+b*b+c*c+d*d)) at y
    linarith [le_abs_self (8*w)]
  unfold bad at u
  dsimp only at u
  rcases u with u|u|u|u|u
  · have j := aux 1 32 (by decide) (a*a+2*a*b+2*a*c+b*b+c*c-(2*b*c+d*d)) (by
      norm_num [gate,mul,rot,sg,conjH,dot]
      ring)
    linarith only [j,u]
  · have j := aux 0 63 (by decide) (2*(a*a+b*c+b*d+c*d)) (by
      norm_num [gate,mul,rot,sg,conjH,dot]
      ring)
    linarith only [j,u]
  · have j := aux 0 12 (by decide) (2*(a*b+a*c+b*c+d*d)) (by
      norm_num [gate,mul,rot,sg,conjH,dot]
      ring)
    linarith only [j,u]
  · have j := aux 0 46 (by decide) (4*(a*b+c*d)) (by
      norm_num [gate,mul,rot,sg,conjH,dot]
      ring)
    linarith only [j,u]
  · have j := aux 0 27 (by decide) (2*(a*a+b*b-c*c-d*d)) (by
      norm_num [gate,mul,rot,sg,conjH,dot]
      ring)
    linarith only [j,u]

theorem minimum (a b c d : ℤ) (p : 0 < a*a+b*b+c*c+d*d)
    (h : fits ⟨a,b,c,d⟩) : 2105 ≤ a*a+b*b+c*c+d*d := by
  by_contra! l
  obtain ⟨w,x,y,z,v,u,t,r,s,q⟩ := sorted rules (a := a) (b := b) (c := c) (d := d)
    ⟨h,l⟩ (by simpa [pow_two] using p)
  obtain ⟨f,g⟩ := v
  have ew := Int.toNat_of_nonneg u.le
  have ex := Int.toNat_of_nonneg (q.trans (s.trans r))
  have ey := Int.toNat_of_nonneg (q.trans s)
  have ez := Int.toNat_of_nonneg q
  apply noSmall w.toNat x.toNat y.toNat z.toNat (by omega) (by omega) (by omega) (by omega)
  · zify
    simpa only [ew,ex,ey,ez] using g
  · have cast (a : ℤ) (h : 0 ≤ a) : (a.toNat : ℝ) = (a : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    rw [cast w u.le,cast x (q.trans (s.trans r)),cast y (q.trans s),cast z q]
    exact f


theorem attained : fits (liftQ NativeSlotRotorProbe.probe) ∧
    dot (liftQ NativeSlotRotorProbe.probe) (liftQ NativeSlotRotorProbe.probe) = 2105 := by
  have l : dot (liftQ NativeSlotRotorProbe.probe) (liftQ NativeSlotRotorProbe.probe) = 2105 := by
    norm_num [dot,liftQ,NativeSlotRotorProbe.probe]
  refine ⟨?_,l⟩
  intro i j ne
  have e (x y : NativeSlotRotorProbe.Q) :
      dot (liftQ x) (liftQ y) = (NativeSlotRotorProbe.dot x y : ℝ) := by simp [dot,liftQ,NativeSlotRotorProbe.dot]
  rw [← liftGate,← liftGate,e,l]
  have b := NativeSlotRotorProbe.bound i j ne
  unfold NativeSlotRotorProbe.score at b
  have f : |NativeSlotRotorProbe.dot (NativeSlotRotorProbe.out i) (NativeSlotRotorProbe.out j)| ≤ (30984:ℤ) := by
    rw [abs_le]; constructor <;> omega
  have g : |(NativeSlotRotorProbe.dot (gateZ i NativeSlotRotorProbe.probe) (gateZ j NativeSlotRotorProbe.probe) : ℝ)| ≤ 30984 := by
    exact_mod_cast f
  linarith

#print axioms attained
#print axioms minimum
end
end NativeSlotHeightMin
