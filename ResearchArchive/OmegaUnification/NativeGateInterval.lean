import NativeGateBounds
import Mathlib.Tactic.IntervalCases
namespace NativeGateInterval
open NativeGateWord NativeGateClasses NativeGateBounds NativeHopfStability Quaternion Real
local notation "Q" => Quaternion ℝ
noncomputable section

def idx (w : Word) := count w % 3

theorem perm (f : ℕ → ℝ) (i j k : ℕ) (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    f i + f j + f k = f 0 + f 1 + f 2 := by
  interval_cases i <;> interval_cases j <;> interval_cases k <;> first | omega | ring

theorem realize (i j : ℕ) (hi : i < 3) (hj : j < 3) (ne : i ≠ j)
    (x y d : ℝ) (l : max x y / 4 ≤ d) (r : d ≤ min 1 ((x+y)/4)) :
    ∃ q : Q, normSq q = 1 ∧ drift 1 q = d ∧ coord i q = d-x/4 ∧ coord j q = d-y/4 := by
  obtain ⟨a,b⟩ := le_min_iff.mp r
  have hx : 0 ≤ d-x/4 := by linarith [le_max_left x y]
  have hy : 0 ≤ d-y/4 := by linarith [le_max_right x y]
  let f (m : ℕ) := if m = i then d-x/4 else if m = j then d-y/4 else (x+y)/4-d
  have nn (m : ℕ) : 0 ≤ f m := by unfold f; split_ifs <;> linarith
  let k := 3-i-j
  have ki : i ≠ k := by unfold k; omega
  have kj : j ≠ k := by unfold k; omega
  have h := perm f i j k hi hj (by unfold k; omega) ne ki kj
  have fi : f i = d-x/4 := by simp [f]
  have fj : f j = d-y/4 := by simp [f,Ne.symm ne]
  have fk : f k = (x+y)/4-d := by simp [f,Ne.symm ki,Ne.symm kj]
  rw [fi,fj,fk] at h
  let q : Q := ⟨√(1-d),√(f 0),√(f 2),√(f 1)⟩
  have co (m : ℕ) (hm : m < 3) : coord m q = f m := by
    interval_cases m <;> norm_num [coord,q,sq_sqrt (nn _)]
  refine ⟨q,?_,?_,(co i hi).trans fi,(co j hj).trans fj⟩
  · simp only [q,normSq_def',sq_sqrt (sub_nonneg.mpr a),sq_sqrt (nn _)]
    linarith
  · simp [drift,q,sq_sqrt (sub_nonneg.mpr a)]

def feasible (v w : Word) (x y d : ℝ) :=
  ∃ p q : Q, normSq p = 1 ∧ normSq q = 1 ∧ readout v p q = x ∧
    readout w p q = y ∧ drift p q = d

theorem interval (v w : Word) (ne : idx v ≠ idx w) (x y d : ℝ) :
    feasible v w x y d ↔ max x y / 4 ≤ d ∧ d ≤ min 1 ((x+y)/4) := by
  constructor
  · rintro ⟨p,q,hp,hq,rfl,rfl,rfl⟩
    rw [formula _ _ _ hp hq,formula _ _ _ hp hq]
    have h : normSq (star p*q) = 1 := by rw [map_mul,normSq_star,hp,hq,mul_one]
    rw [normSq_def'] at h
    have t := sumBound (star p*q) (idx v) (idx w) (by unfold idx; omega)
      (by unfold idx; omega) ne
    unfold idx at t
    have nn (m : ℕ) : 0 ≤ coord m (star p*q) := by unfold coord; split_ifs <;> positivity
    unfold drift
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4),max_le_iff,le_min_iff]
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · linarith [nn (count v % 3)]
    · linarith [nn (count w % 3)]
    · linarith [sq_nonneg (star p*q).re]
    · linarith
  · rintro ⟨l,r⟩
    obtain ⟨q,hq,hd,a,b⟩ := realize _ _ (by unfold idx; omega) (by unfold idx; omega) ne x y d l r
    refine ⟨1,q,map_one _,hq,?_,?_,hd⟩
    all_goals rw [formula _ _ _ (map_one _) hq,star_one,one_mul,hd]
    · unfold idx at a; linarith
    · unfold idx at b; linarith

theorem recover (v w t : Word) (a : idx v ≠ idx w) (b : idx v ≠ idx t)
    (c : idx w ≠ idx t) (p q : Q) (hp : normSq p = 1) (hq : normSq q = 1) :
    readout v p q + readout w p q + readout t p q = 8 * drift p q := by
  have h : normSq (star p*q) = 1 := by rw [map_mul,normSq_star,hp,hq,mul_one]
  rw [normSq_def'] at h
  have e := perm (fun m => coord m (star p*q)) _ _ _
    (by unfold idx; omega) (by unfold idx; omega) (by unfold idx; omega) a b c
  change coord (idx v) _ + coord (idx w) _ + coord (idx t) _ =
    (star p*q).imI^2 + (star p*q).imK^2 + (star p*q).imJ^2 at e
  unfold idx at e
  rw [formula _ _ _ hp hq,formula _ _ _ hp hq,formula _ _ _ hp hq,drift]
  linarith

def determines (v w t : Word) :=
  ∀ p q r s : Q, normSq p = 1 → normSq q = 1 → normSq r = 1 → normSq s = 1 →
    readout v p q = readout v r s → readout w p q = readout w r s →
    readout t p q = readout t r s → drift p q = drift r s

theorem criterion (v w t : Word) (a : idx v ≠ idx w) :
    determines v w t ↔ idx v ≠ idx t ∧ idx w ≠ idx t := by
  constructor
  · intro f
    obtain ⟨p,q,hp,hq,x,y,d⟩ := (interval v w a 2 2 (1/2)).mpr (by norm_num)
    obtain ⟨r,s,hr,hs,X,Y,D⟩ := (interval v w a 2 2 1).mpr (by norm_num)
    have ex := x.trans X.symm
    have ey := y.trans Y.symm
    have ne : readout t p q ≠ readout t r s := by
      intro eq
      have := f p q r s hp hq hr hs ex ey eq
      linarith
    have aux (u : Word) (e : readout u p q = readout u r s) : idx u ≠ idx t := by
      intro he
      unfold idx at he
      apply ne
      rw [formula _ _ _ hp hq,formula _ _ _ hr hs,he] at e
      rw [formula _ _ _ hp hq,formula _ _ _ hr hs]
      exact e
    exact ⟨aux v ex,aux w ey⟩
  · rintro ⟨b,c⟩ p q r s hp hq hr hs x y z
    have h := recover v w t a b c p q hp hq
    rw [x,y,z,recover v w t a b c r s hr hs] at h
    linarith

#print axioms recover
#print axioms criterion
#print axioms interval
end
end NativeGateInterval
