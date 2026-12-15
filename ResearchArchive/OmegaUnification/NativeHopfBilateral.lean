import NativeHopfLift
namespace NativeHopfBilateral
open Quaternion NativeHopfRigidity NativeHopfStability NativeHopfGlobal NativeHopfSign
open NativeHopfMatrix NativeHopfLift
local notation "Q" => Quaternion ℝ
noncomputable section
abbrev Short := Label × (Bool × Bool)
def act (a b x : Q) := a*x*star b

theorem upper : ∃ dec : Data → Data → Short → Q → Q, ∀ a b : Q,
    normSq a = 1 → normSq b = 1 → ∃ k, dec (five a) (five b) k = act a b := by
  obtain ⟨f,h⟩ := sufficient
  refine ⟨fun u v k => act (f u k.1) (f v (k.2,true)),?_⟩
  intro a b ha hb
  by_cases e : (label b).2 = true
  · refine ⟨(label a,(label b).1),?_⟩
    change act (f _ _) (f _ ((label b).1,true)) = _
    rw [← e,Prod.mk.eta,h a ha,h b hb]
  · have t : (label (-b)).2 = true := by
      by_contra bad
      apply separates b hb
      apply Prod.ext
      · simp [label,bits,bit,first,NativeHopfCofactor.height,H]
      · exact (Bool.eq_false_iff.mpr e).trans (Bool.eq_false_iff.mpr bad).symm
    have same (q : Q) : five q = five (-q) := by
      simp [five,NativeHopfCofactor.cross,H]
    refine ⟨(label (-a),(label (-b)).1),?_⟩
    change act (f _ _) (f _ ((label (-b)).1,true)) = _
    rw [← t,Prod.mk.eta,same a,same b,h _ (by simpa using ha),h _ (by simpa using hb)]
    funext x
    simp [act]

theorem axes (b : Label) : normSq (eight b) = 1 ∧
    five (eight b) = (0,0,0,0,0) ∧ label (eight b) = b := by
  rcases b with ⟨⟨x,y⟩,z⟩
  cases x <;> cases y <;> cases z <;>
    norm_num [eight,witness,normSq_def',five,label,bits,bit,pivot,first,
      NativeHopfCofactor.height,NativeHopfCofactor.cross,H,axis]

theorem right (a b : Q) (ha : normSq a = 1) (x : Q) :
    star (act a b 1) * act a b x = H b x := by
  simp only [act,mul_one,star_mul,star_star,H]
  rw [← mul_assoc,← mul_assoc,mul_assoc b (star a) a,
    star_mul_self,ha,coe_one,mul_one]

theorem lower {A : Type} (enc : Q → Q → A) (dec : Data → Data → A → Q → Q)
    (ok : ∀ a b : Q, normSq a = 1 → normSq b = 1 →
      dec (five a) (five b) (enc a b) = act a b) :
    Function.Injective (fun k : Short => enc (eight k.1) (eight (k.2,true))) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  change enc (eight i) (eight (j,true)) = enc (eight k) (eight (l,true)) at e
  have r (m : Label) (n : Bool × Bool) := ok _ _ (axes m).1 (axes (n,true)).1
  have t := r i j
  have u := r k l
  rw [(axes i).2.1,(axes (j,true)).2.1,e] at t
  rw [(axes k).2.1,(axes (l,true)).2.1] at u
  have eq := t.symm.trans u
  have g (x : Q) : H (eight (j,true)) x = H (eight (l,true)) x := by
    rw [← right _ _ (axes i).1,eq,right _ _ (axes k).1]
  have jl : j = l := by
    have a := congrArg Prod.fst (axes (j,true)).2.2
    have b := congrArg Prod.fst (axes (l,true)).2.2
    change bits (eight (j,true)) = j at a
    change bits (eight (l,true)) = l at b
    rw [← a,← b]
    unfold bits first bit NativeHopfCofactor.height
    simp only [g]
  subst l
  have cancel (m : Label) : act (eight m) (eight (j,true)) 1 * eight (j,true) = eight m := by
    rw [act,mul_one,mul_assoc,star_mul_self,(axes (j,true)).1,coe_one,mul_one]
  have ik : eight i = eight k := by rw [← cancel i,eq,cancel k]
  exact Prod.ext (by simpa only [(axes i).2.2,(axes k).2.2] using congrArg label ik) rfl

theorem orderedLower {A : Type} (enc : Q → Q → A) (dec : Data → Data → A → Q × Q)
    (ok : ∀ a b : Q, normSq a = 1 → normSq b = 1 →
      dec (five a) (five b) (enc a b) = (a,b)) :
    Function.Injective (fun k : Label × Label => enc (eight k.1) (eight k.2)) := by
  apply Function.LeftInverse.injective (g := fun a =>
    let p := dec (0,0,0,0,0) (0,0,0,0,0) a
    (label p.1,label p.2))
  rintro ⟨i,j⟩
  have h := ok _ _ (axes i).1 (axes j).1
  rw [(axes i).2.1,(axes j).2.1] at h
  simp only [h,(axes i).2.2,(axes j).2.2]

theorem orderedUpper : ∃ dec : Data → Data → Label × Label → Q × Q,
    ∀ a b : Q, normSq a = 1 → normSq b = 1 →
      dec (five a) (five b) (label a,label b) = (a,b) := by
  obtain ⟨f,h⟩ := sufficient
  exact ⟨fun u v k => (f u k.1,f v k.2),fun a b ha hb => Prod.ext (h a ha) (h b hb)⟩

#print axioms orderedLower
#print axioms orderedUpper
#print axioms lower
#print axioms upper
end
end NativeHopfBilateral
