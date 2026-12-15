import NativeSlotBoxes
import NativeSlotChamber
import NativeSlotRotorProbe
namespace NativeSlotSymmetry
open NativeSlotLocalGap NativeSlotChamber
open NativeSlotRotorProbe (Q rotor)
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def perm (k : Fin 5) : Fin 64 → Fin 64 :=
  match k with
  | 0 => ![34,42,2,10,50,58,18,26,35,43,3,11,51,59,19,27,38,46,6,14,54,62,22,30,39,47,7,15,55,63,23,31,32,40,0,8,48,56,16,24,33,41,1,9,49,57,17,25,36,44,4,12,52,60,20,28,37,45,5,13,53,61,21,29]
  | 1 => ![63,47,55,39,31,15,23,7,61,45,53,37,29,13,21,5,62,46,54,38,30,14,22,6,60,44,52,36,28,12,20,4,59,43,51,35,27,11,19,3,57,41,49,33,25,9,17,1,58,42,50,34,26,10,18,2,56,40,48,32,24,8,16,0]
  | 2 => ![63,55,31,23,47,39,15,7,62,54,30,22,46,38,14,6,59,51,27,19,43,35,11,3,58,50,26,18,42,34,10,2,61,53,29,21,45,37,13,5,60,52,28,20,44,36,12,4,57,49,25,17,41,33,9,1,56,48,24,16,40,32,8,0]
  | 3 => ![27,19,11,3,59,51,43,35,26,18,10,2,58,50,42,34,25,17,9,1,57,49,41,33,24,16,8,0,56,48,40,32,31,23,15,7,63,55,47,39,30,22,14,6,62,54,46,38,29,21,13,5,61,53,45,37,28,20,12,4,60,52,44,36]
  | 4 => ![13,12,15,14,9,8,11,10,5,4,7,6,1,0,3,2,45,44,47,46,41,40,43,42,37,36,39,38,33,32,35,34,29,28,31,30,25,24,27,26,21,20,23,22,17,16,19,18,61,60,63,62,57,56,59,58,53,52,55,54,49,48,51,50]

def trZ (k : Fin 5) (x : Q) : Q :=
  match k with
  | 0 => ⟨x.b,x.a,x.c,x.d⟩
  | 1 => ⟨x.a,x.c,x.b,x.d⟩
  | 2 => ⟨x.a,x.b,x.d,x.c⟩
  | 3 => ⟨x.a,x.b,x.c,-x.d⟩
  | 4 => ⟨x.a+x.b,x.a-x.b,x.c+x.d,x.c-x.d⟩

def tr (k : Fin 5) (x : H) : H :=
  match k with
  | 0 => ⟨x.b,x.a,x.c,x.d⟩
  | 1 => ⟨x.a,x.c,x.b,x.d⟩
  | 2 => ⟨x.a,x.b,x.d,x.c⟩
  | 3 => ⟨x.a,x.b,x.c,-x.d⟩
  | 4 => ⟨x.a+x.b,x.a-x.b,x.c+x.d,x.c-x.d⟩

def gateZ (i : Fin 64) (x : Q) :=
  NativeSlotRotorProbe.mul (NativeSlotRotorProbe.mul (rotor (i.val/8)) x)
    (NativeSlotRotorProbe.star (rotor (i.val%8)))

def gate (i : Fin 64) (x : H) :=
  mul (mul (rot (i.val/8)) x) (conjH (rot (i.val%8)))

def liftQ (x : Q) : H := ⟨x.a,x.b,x.c,x.d⟩
def basis (l : Fin 4) : Q := ![⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩] l

deriving instance DecidableEq for Q
theorem table : ∀ k i l, gateZ i (trZ k (basis l)) =
    trZ k (gateZ (perm k i) (basis l)) := by decide +kernel
theorem inv : ∀ k i, perm k (perm k i) = i := by decide +kernel

theorem liftGate (i : Fin 64) (x : Q) : liftQ (gateZ i x) = gate i (liftQ x) := by
  have s (n : ℕ) : (NativeSlotRotorProbe.sign n : ℝ) = sg n := by
    unfold NativeSlotRotorProbe.sign sg; split <;> norm_num
  simp [liftQ,gateZ,gate,NativeSlotRotorProbe.mul,NativeSlotRotorProbe.star,rotor,
    s,rot,conjH,mul]

theorem liftTr (k : Fin 5) (x : Q) : liftQ (trZ k x) = tr k (liftQ x) := by
  fin_cases k <;> simp [trZ,tr,liftQ]

def comb (x a b c d : H) : H :=
  ⟨x.a*a.a+x.b*b.a+x.c*c.a+x.d*d.a,
   x.a*a.b+x.b*b.b+x.c*c.b+x.d*d.b,
   x.a*a.c+x.b*b.c+x.c*c.c+x.d*d.c,
   x.a*a.d+x.b*b.d+x.c*c.d+x.d*d.d⟩

theorem gateLin (i : Fin 64) (x a b c d : H) :
    gate i (comb x a b c d) = comb x (gate i a) (gate i b) (gate i c) (gate i d) := by
  unfold gate mul comb
  congr 1 <;> ring

theorem trLin (k : Fin 5) (x a b c d : H) :
    tr k (comb x a b c d) = comb x (tr k a) (tr k b) (tr k c) (tr k d) := by
  fin_cases k <;> simp [comb,tr] <;> ring_nf
  all_goals simp

theorem commute (k : Fin 5) (i : Fin 64) (x : H) :
    gate i (tr k x) = tr k (gate (perm k i) x) := by
  have h (l : Fin 4) := congrArg liftQ (table k i l)
  have g (l : Fin 4) : gate i (tr k (liftQ (basis l))) =
      tr k (gate (perm k i) (liftQ (basis l))) := by
    simpa only [liftGate,liftTr] using h l
  have e : x = comb x (liftQ (basis 0)) (liftQ (basis 1)) (liftQ (basis 2)) (liftQ (basis 3)) := by
    simp [basis,comb,liftQ]
  rw [e,trLin,gateLin,gateLin,trLin,g,g,g,g]

def factor (k : Fin 5) : ℝ := if k = 4 then 2 else 1

theorem sim (k : Fin 5) (x y : H) : dot (tr k x) (tr k y) = factor k * dot x y := by
  fin_cases k <;> norm_num [dot,tr,factor] <;> ring

def good (x : H) := ∀ i j, i ≠ j →
    |dot (gate i x) (gate j x)| < T * (16 * dot x x)

theorem preserve (k : Fin 5) (x : H) (h : good x) : good (tr k x) := by
  intro i j ne
  have neq : perm k i ≠ perm k j := by
    intro e
    apply ne
    simpa only [inv] using congrArg (perm k) e
  have p : 0 < factor k := by unfold factor; split <;> norm_num
  rw [commute,commute,sim,sim,abs_mul,abs_of_pos p]
  linarith [mul_lt_mul_of_pos_left (h _ _ neq) p]

theorem rules : Rules (fun a b c d => good ⟨a,b,c,d⟩) := by
  constructor
  · intro a b c d h; exact preserve 0 ⟨a,b,c,d⟩ h
  · intro a b c d h; exact preserve 1 ⟨a,b,c,d⟩ h
  · intro a b c d h; exact preserve 2 ⟨a,b,c,d⟩ h
  · intro a b c d h; exact preserve 3 ⟨a,b,c,d⟩ h
  · intro a b c d h; exact preserve 4 ⟨a,b,c,d⟩ h


def dil (s : ℝ) (x : H) : H := ⟨s*x.a,s*x.b,s*x.c,s*x.d⟩

theorem dilGate (s : ℝ) (i : Fin 64) (x : H) :
    gate i (dil s x) = dil s (gate i x) := by
  unfold gate mul dil
  congr 1 <;> ring

theorem scaleGood (s : ℝ) (p : 0 < s) (x : H) (h : good x) : good (dil s x) := by
  have d (a b : H) : dot (dil s a) (dil s b) = s^2*dot a b := by
    unfold dot dil
    ring
  intro i j ne
  rw [dilGate,dilGate,d,d,abs_mul,abs_of_pos (by positivity : 0 < s^2)]
  linarith [mul_lt_mul_of_pos_left (h i j ne) (by positivity : 0 < s^2)]


theorem noBetter (x y z : ℝ) (ok : 0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x ≤ 415/1000 ∧ x+y+z ≤ 1)
    (h : good ⟨1,x,y,z⟩) : False := by
  have t (i j : Fin 64) (ne : i ≠ j) : score x y z i j < T := by
    unfold score
    rw [div_lt_iff₀ (by unfold N; positivity)]
    have e := h i j ne
    have d : dot ⟨1,x,y,z⟩ ⟨1,x,y,z⟩ = N x y z := by unfold dot N; ring
    rw [d] at e
    exact e
  obtain ⟨l,m,n,o,p⟩ := ok
  obtain ⟨r,s,u⟩ := NativeSlotBoxes.reduced x y z l m n o p (fun i j ne => (t i j ne).le)
  have f := t 0 27 (by decide)
  rw [r,s,u] at f
  unfold score at f
  rw [div_lt_iff₀ (by unfold N; positivity)] at f
  have e (a b c : ℝ) : dot (out a b c 0) (out a b c 27) = 16*U a b c := by
    norm_num [out,rot,sg,mul,conjH,dot,U]
    ring
  rw [e,base.1] at f
  linarith [le_abs_self (16*(T*N X Y 0))]

theorem globalBound (x : H) (p : 0 < dot x x) :
    ∃ i j : Fin 64, i ≠ j ∧ T ≤ |dot (gate i x) (gate j x)|/(16*dot x x) := by
  by_contra! bad
  have h : good x := fun i j ne => (div_lt_iff₀ (by positivity : 0 < 16*dot x x)).mp (bad i j ne)
  obtain ⟨a,b,c,d,g,o⟩ := chamber rules (a := x.a) (b := x.b) (c := x.c) (d := x.d)
    h (by unfold dot at p; linarith)
  have v := scaleGood (1/a) (one_div_pos.mpr o.1) ⟨a,b,c,d⟩ g
  apply noBetter _ _ _ (normalize o)
  simpa only [dil,one_div,inv_mul_cancel₀ o.1.ne',inv_mul_eq_div] using v

theorem gateNorm (i : Fin 64) (x : H) :
    dot (gate i x) (gate i x) = 16 * dot x x := by
  have m (s t : H) : dot (mul s t) (mul s t) = dot s s * dot t t := by
    unfold dot mul
    ring
  have sq (n : ℕ) : sg n * sg n = 1 := by unfold sg; split <;> norm_num
  unfold gate
  rw [m,m]
  simp [dot,rot,conjH,sq]
  ring

#print axioms gateNorm
#print axioms globalBound
#print axioms rules
end
end NativeSlotSymmetry
