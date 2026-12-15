import NativeHopfTime
namespace NativeHopfPlane
open Quaternion NativeHopfStability NativeHopfFrame
local notation "Q" => Quaternion ℝ
noncomputable section

def full (p q : Q) :=
  loss p q (axis 1 0) = 4*drift p q ∧ loss p q (axis 0 1) = 4*drift p q

def plane (z : Q) := z.imI = 0 ∧ z.imJ = 0

theorem pair {p q : Q} (hp : normSq p = 1) (hq : normSq q = 1) :
    full p q ↔ plane (star p*q) := by
  rw [full,loss_eq hp hq (by norm_num [dot,axis]),loss_eq hp hq (by norm_num [dot,axis])]
  simp only [dot,axis,mul_one,mul_zero,zero_add,add_zero,plane]
  constructor
  · rintro ⟨a,b⟩
    constructor <;> nlinarith
  · rintro ⟨a,b⟩
    rw [a,b]
    simp

theorem closure {p q : Q} (a : plane p) (b : plane q) : plane (star p*q) := by
  simp [plane,a.1,a.2,b.1,b.2]

theorem family {ι : Type} (p : ι → Q) (h : ∀ i, normSq (p i) = 1) (o : ι) :
    (∀ i j, full (p i) (p j)) ↔ ∀ i, plane (star (p o)*p i) := by
  constructor
  · exact fun f i => (pair (h o) (h i)).mp (f o i)
  intro a i j
  apply (pair (h i) (h j)).mpr
  have b := closure (a i) (a j)
  have e : p o * star (p o) = 1 := by rw [self_mul_star,h o,coe_one]
  rwa [star_mul,star_star,mul_assoc,← mul_assoc (p o),e,one_mul] at b

theorem oneAxis {p q : Q} (hp : normSq p = 1) (hq : normSq q = 1) :
    loss p q (axis 1 0) = 4*drift p q ↔ (star p*q).imI = 0 := by
  rw [loss_eq hp hq (by norm_num [dot,axis])]
  simp only [dot,axis,mul_one,mul_zero,add_zero]
  constructor
  · intro h
    nlinarith
  · intro h
    rw [h]
    simp

theorem extend {ι : Type} (p : ι → Q) (h : ∀ i, normSq (p i) = 1) (o : ι)
    (a : ∀ i j, loss (p i) (p j) (axis 1 0) = 4*drift (p i) (p j)) :
    ∃ b c : ℝ, b^2+c^2 = 1 ∧ ∀ i j,
      loss (p i) (p j) ⟨0,0,b,c⟩ = 4*drift (p i) (p j) := by
  let z := fun i => star (p o)*p i
  have hi (i : ι) : (z i).imI = 0 := (oneAxis (h o) (h i)).mp (a o i)
  have e (i j : ι) : star (z i)*z j = star (p i)*p j := by
    have t : p o * star (p o) = 1 := by rw [self_mul_star,h o,coe_one]
    unfold z
    rw [star_mul,star_star,mul_assoc,← mul_assoc (p o),t,one_mul]
  have det (i j : ι) : (z i).imJ*(z j).imK = (z i).imK*(z j).imJ := by
    have t := (oneAxis (h i) (h j)).mp (a i j)
    rw [← e] at t
    simp [hi] at t
    linarith
  suffices u : ∃ b c : ℝ, b^2+c^2 = 1 ∧ ∀ i, (z i).imJ*b + (z i).imK*c = 0 by
    obtain ⟨b,c,hbc,v⟩ := u
    refine ⟨b,c,hbc,fun i j => ?_⟩
    rw [loss_eq (h i) (h j) (by simp [dot]; nlinarith),← e]
    have d : dot (star (z i)*z j) ⟨0,0,b,c⟩ = 0 := by
      simp [dot,hi]
      linarith only [congrArg (fun t : ℝ => (z i).re*t) (v j),
        congrArg (fun t : ℝ => (z j).re*t) (v i)]
    simp [d]
  by_cases t : ∀ i, (z i).imJ = 0
  · exact ⟨1,0,by norm_num,fun i => by simp [t]⟩
  obtain ⟨i,ni⟩ := not_forall.mp t
  let r := Real.sqrt ((z i).imJ^2+(z i).imK^2)
  have rp : 0 < r := by unfold r; positivity
  refine ⟨(z i).imK/r,-(z i).imJ/r,?_,fun j => ?_⟩
  · rw [div_pow,div_pow,← add_div,neg_sq,add_comm]
    have sr : r^2 = (z i).imJ^2+(z i).imK^2 := Real.sq_sqrt (by positivity)
    rw [← sr,div_self (by positivity)]
  · field_simp
    linarith [det j i]

#print axioms extend
#print axioms pair
#print axioms family
end
end NativeHopfPlane
