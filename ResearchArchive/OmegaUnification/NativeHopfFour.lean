import NativeHopfRigidity
namespace NativeHopfFour
open Quaternion NativeHopfRigidity
local notation "Q" => Quaternion ℝ
noncomputable section
def I : Q := ⟨0,1,0,0⟩
def J : Q := ⟨0,0,1,0⟩
def T : Q := ⟨1/2,1/2,1/2,1/2⟩
def gate (a b x : Q) := a*x*star b
def agrees (a b x : Q) := H (gate a b x) I = H x I

variable {a b c d : Q}
theorem comp (x y z : Q) : H (x*y) z = H x (H y z) := by
  simp only [H,star_mul,mul_assoc]

theorem four (ha : normSq a = 1) (hb : normSq b = 1)
    (h : agrees a b 1) (k : agrees a b I)
    (u : agrees a b T) (v : agrees a b (T*T)) :
    (a = 1 ∨ a = -1) ∧ b*I = I*b := by
  have one : normSq (1:Q) = 1 := map_one _
  have hi : normSq I = 1 := by norm_num [I,normSq_def]
  have ii : H I I = I := by ext <;> norm_num [H,I]
  have ij : H T I = J := by ext <;> norm_num [H,T,I,J]
  have ik : H (T*T) I = I*J := by rw [comp,ij]; ext <;> norm_num [H,T,I,J]
  have ai : star I = -I := by ext <;> norm_num [I]
  have ne : I*J ≠ J*I := by
    intro e
    have f := congrArg (fun q : Q => q.imK) e
    norm_num [I,J] at f
  let w := H (star b) I
  change H (a*1*star b) I = H 1 I at h
  rw [mul_one,comp] at h
  change H a w = H 1 I at h
  have hiw : H a w = I := by simpa [H] using h
  have aux (x : Q) (hx : agrees a b x) : H a (H x w) = H x I := by
    unfold agrees gate at hx
    rwa [comp,comp] at hx
  have inv : star a*a = 1 := by rw [star_mul_self,ha,coe_one]
  have fix := aux I k
  rw [ii] at fix
  replace fix := fix.trans hiw.symm
  have l := congrArg (H (star a)) fix
  rw [← comp,← comp (star a) a,inv] at l
  have iw : H I w = H 1 w := by simpa [H] using l
  have co : I*w = w*I := by simpa using (single one hi).mp iw.symm
  have nw : normSq w = 1 := by simp [w,H,map_mul,normSq_star,hb,hi]
  have sw : star w = -w := by simp [w,H,star_mul,ai,mul_assoc]
  have sqw : w*w = -1 := by
    have e := star_mul_self w
    rw [sw,neg_mul,nw,coe_one] at e
    exact neg_eq_iff_eq_neg.mp e
  have s : (I*w)^2 = 1 := by
    have i2 : I*I = -1 := by ext <;> norm_num [I]
    rw [sq,mul_assoc,← mul_assoc w I w,← co,mul_assoc I w w,sqw,← mul_assoc,i2,neg_mul_neg,one_mul]
  have eq : w = I := by
    rcases sq_eq_one_iff.mp s with e|e
    · have neg : w = -I := by
        apply mul_left_cancel₀ (show I ≠ 0 from fun z => by rw [z,map_zero] at hi; exact zero_ne_one hi)
        rw [e,mul_neg]
        ext <;> norm_num [I]
      have p := aux T u
      have q := aux (T*T) v
      rw [neg] at hiw p q
      have ni : H a I = -I := by simpa [H,neg_eq_iff_eq_neg] using hiw
      have nj : H a J = -J := by
        rw [← ij]
        simpa [H,neg_eq_iff_eq_neg] using p
      have nk : H a (I*J) = -(I*J) := by
        rw [← ik]
        simpa [H,neg_eq_iff_eq_neg] using q
      have prod : H a (I*J) = H a I * H a J := by
        unfold H
        simp only [mul_assoc]
        rw [← mul_assoc (star a) a,inv,one_mul]
      rw [prod,ni,nj,neg_mul_neg] at nk
      have f := congrArg (fun z : Q => z.imK) nk
      norm_num [I,J] at f
    · have f := congrArg (fun z : Q => star I*z) e
      rw [← mul_assoc,star_mul_self,hi,coe_one,one_mul,ai] at f
      simpa using f
  have p := aux T u
  rw [eq,ij] at p
  rw [eq] at hiw
  constructor
  · apply (pair one ha ai ne).mp
    simp [H] at hiw p ⊢
    exact ⟨hiw.symm,p.symm⟩
  · have e : H b I = H 1 I := by
      rw [show H (1:Q) I = I by simp [H]]
      calc
        H b I = H b w := by rw [eq]
        _ = I := by unfold w; rw [← comp,self_mul_star,hb,coe_one]; simp [H]
    simpa using (single one hb).mp e.symm

theorem compose (a b c d x : Q) :
    gate c d (gate a b x) = gate (c*a) (d*b) x := by
  simp only [gate,star_mul,mul_assoc]

theorem undo (ha : normSq a = 1) (hb : normSq b = 1) (x : Q) :
    gate a b (gate (star a) (star b) x) = x := by
  rw [compose,self_mul_star,self_mul_star,ha,hb,coe_one]
  simp [gate]

def same (a b c d q : Q) := H (gate c d q) I = H (gate a b q) I

theorem calibrated (ha : normSq a = 1) (hb : normSq b = 1)
    (hc : normSq c = 1) (hd : normSq d = 1) :
    let f := fun x => same a b c d (gate (star a) (star b) x)
    (f 1 ∧ f I ∧ f T ∧ f (T*T)) ↔ ∀ q, same a b c d q := by
  intro f
  refine ⟨?_,fun h => ⟨h _,h _,h _,h _⟩⟩
  rintro ⟨p,r,s,t⟩
  have step (x : Q) (h : f x) : agrees (c*star a) (d*star b) x := by
    unfold f same at h
    rwa [undo ha hb,compose] at h
  have l : normSq (c*star a) = 1 := by rw [map_mul,normSq_star,ha,hc,mul_one]
  have m : normSq (d*star b) = 1 := by rw [map_mul,normSq_star,hb,hd,mul_one]
  obtain ⟨e,k⟩ := four l m (step _ p) (step _ r) (step _ s) (step _ t)
  have z : H (star (d*star b)) I = I := by
    unfold H
    rw [star_star,mul_assoc,← k,← mul_assoc,star_mul_self,m,coe_one,one_mul]
  intro q
  have rev : gate (star a) (star b) (gate a b q) = q := by
    rw [compose,star_mul_self,star_mul_self,ha,hb,coe_one]
    simp [gate]
  unfold same
  conv => lhs; rw [← rev,compose]
  unfold gate
  rw [comp,z]
  rcases e with g|g <;> simp [g,H]

set_option maxHeartbeats 1000000 in
theorem uncalibrated :
    normSq T = 1 ∧ normSq (star T) = 1 ∧
    same T (star T) 1 T 1 ∧ same T (star T) 1 T I ∧
    same T (star T) 1 T T ∧ same T (star T) 1 T (T*T) ∧
    ¬ same T (star T) 1 T J := by
  refine ⟨by norm_num [T,normSq_def],by rw [normSq_star]; norm_num [T,normSq_def],
    ?_,?_,?_,?_,?_⟩
  · unfold same; ext <;> norm_num [gate,H,T,I]
  · unfold same; ext <;> norm_num [gate,H,T,I]
  · unfold same; ext <;> norm_num [gate,H,T,I]
  · unfold same; ext <;> norm_num [gate,H,T,I]
  · intro h
    have g := congrArg (fun x : Q => x.imK) (show H (gate 1 T J) I =
      H (gate T (star T) J) I from h)
    norm_num [gate,H,T,I,J] at g

theorem oneTwo (a b c d e f : Q)
    (ha : normSq a = 1) (hb : normSq b = 1)
    (hc : normSq c = 1) (hd : normSq d = 1)
    (he : normSq e = 1) (hf : normSq f = 1) :
    (∀ q, H (gate e f (gate c d q)) I = H (gate a b q) I) ↔
    (e*c = a ∨ e*c = -a) ∧ (f*d*star b)*I = I*(f*d*star b) := by
  have l : normSq (e*c*star a) = 1 := by simp [map_mul,normSq_star,he,hc,ha]
  have m : normSq (f*d*star b) = 1 := by simp [map_mul,normSq_star,hf,hd,hb]
  constructor
  · intro h
    have step (x : Q) : agrees (e*c*star a) (f*d*star b) x := by
      have p := h (gate (star a) (star b) x)
      rwa [undo ha hb,compose,compose] at p
    obtain ⟨r,k⟩ := four l m (step _) (step _) (step _) (step _)
    refine ⟨?_,k⟩
    have g : e*c*star a*a = e*c := by rw [mul_assoc,star_mul_self,ha,coe_one,mul_one]
    rcases r with t|t <;> rw [t] at g
    · left; simpa using g.symm
    · right; simpa using g.symm
  · rintro ⟨r,k⟩ q
    have z : H (star b) I = H (star (f*d)) I := by
      apply (single (by rwa [normSq_star]) (by rw [normSq_star,map_mul,hf,hd,mul_one])).mpr
      rw [star_star]
      have y := congrArg star k
      have ai : star I = -I := by ext <;> norm_num [I]
      simpa [star_mul,ai] using y.symm
    rw [compose,gate,gate,comp,comp (a*q) _ I,← z]
    rcases r with t|t <;> simp [t,H]

#print axioms oneTwo
#print axioms compose
#print axioms calibrated
#print axioms uncalibrated
#print axioms four
end
end NativeHopfFour
