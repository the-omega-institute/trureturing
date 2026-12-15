import NativeHopfFrame
import Mathlib.Analysis.Quaternion
namespace NativeHopfPeak
open Quaternion NativeHopfRigidity NativeHopfStability NativeHopfFrame
local notation "Q" => Quaternion ℝ
noncomputable section
variable {v w : Q}

def peak (v w p q : Q) := max (loss p q v) (loss p q w)

theorem chord (v w p q : Q) :
    dist (H p v,H p w) (H q v,H q w) ^ 2 = peak v w p q := by
  have e (u : Q) : dist (H p u) (H q u)^2 = loss p q u := by
    rw [dist_comm,dist_eq_norm,loss,normSq_eq_norm_mul_self,sq]
  rw [Prod.dist_eq,peak,← e,← e]
  change max (dist (H p v) (H q v)) (dist (H p w) (H q w)) ^ 2 = _
  rcases le_total (dist (H p v) (H q v)) (dist (H p w) (H q w)) with h|h
  · rw [max_eq_right h,max_eq_right (pow_le_pow_left₀ dist_nonneg h 2)]
  · rw [max_eq_left h,max_eq_left (pow_le_pow_left₀ dist_nonneg h 2)]

theorem attain (hv : dot v v = 1) (hw : dot w w = 1) (hd : 0 ≤ dot v w)
    (a b : ℝ) (hab : a^2+b^2 = 1) :
    ∃ q : Q, normSq q = 1 ∧ q.re = a ∧
      peak v w 1 q = 2*(1-dot v w)*b^2 := by
  let t := b / Real.sqrt (2*(1+dot v w))
  have ht : t^2*(2*(1+dot v w)) = b^2 := by
    unfold t
    rw [div_pow,Real.sq_sqrt (by linarith),div_mul_cancel₀ _ (by linarith)]
  let q : Q := ⟨a,t*(v.imI+w.imI),t*(v.imJ+w.imJ),t*(v.imK+w.imK)⟩
  have hq : normSq q = 1 := by
    calc
      _ = a^2+t^2*(dot v v+dot w w+2*dot v w) := by simp [normSq_def',q,dot]; ring
      _ = 1 := by rw [hv,hw]; linarith
  have e : dot q v = t*(dot v v+dot v w) := by simp [q,dot]; ring
  have f : dot q w = t*(dot w w+dot v w) := by simp [q,dot]; ring
  refine ⟨q,hq,rfl,?_⟩
  have ho : normSq (1 : Q) = 1 := map_one _
  rw [peak,loss_eq ho hq hv,loss_eq ho hq hw,drift,star_one,one_mul,e,f,hv,hw,max_self]
  change 4*(1-a^2-_) = _
  linarith only [hab,congrArg (fun x => x*(1+dot v w)) ht]

theorem minimum (hv : dot v v = 1) (hw : dot w w = 1)
    (a b : ℝ) (hab : a^2+b^2 = 1) :
    IsLeast {x : ℝ | ∃ p q : Q, normSq p = 1 ∧ normSq q = 1 ∧
      (star p*q).re = a ∧ x = peak v w p q} (2*(1-|dot v w|)*b^2) := by
  constructor
  · have ex : ∃ q : Q, normSq q = 1 ∧ q.re = a ∧
        peak v w 1 q = 2*(1-|dot v w|)*b^2 := by
      rcases le_total 0 (dot v w) with h|h
      · rw [abs_of_nonneg h]
        exact attain hv hw h a b hab
      · have hn : dot (-w) (-w) = 1 := by simpa [dot] using hw
        have e : dot v (-w) = -dot v w := by simp [dot]; ring
        have f (q : Q) : loss 1 q (-w) = loss 1 q w := by
          unfold loss H
          rw [mul_neg,neg_mul,mul_neg,neg_mul,← neg_sub',normSq_neg]
        rw [abs_of_nonpos h]
        simpa only [peak,f,e] using attain hv hn (by rw [e]; exact neg_nonneg.mpr h) a b hab
    obtain ⟨q,hq,r,t⟩ := ex
    exact ⟨1,q,map_one _,hq,by simpa using r,t.symm⟩
  · rintro x ⟨p,q,hp,hq,e,rfl⟩
    have l := (NativeHopfFrame.sharp hv hw _).mpr le_rfl p q hp hq
    rw [drift,e,show 1-a^2 = b^2 by linarith] at l
    unfold peak
    linarith [le_max_left (loss p q v) (loss p q w),le_max_right (loss p q v) (loss p q w)]


theorem optimal (hv : dot v v = 1) (hw : dot w w = 1)
    (a b : ℝ) (hab : a^2+b^2 = 1) (hb : b ≠ 0) :
    (∀ p q : Q, normSq p = 1 → normSq q = 1 → (star p*q).re = a →
      2*b^2 ≤ peak v w p q) ↔ dot v w = 0 := by
  have m := minimum hv hw a b hab
  constructor
  · intro h
    obtain ⟨p,q,hp,hq,e,f⟩ := m.1
    have l := h p q hp hq e
    rw [← f] at l
    by_contra ne
    linarith [mul_pos (abs_pos.mpr ne) (sq_pos_of_ne_zero hb)]
  · intro z p q hp hq e
    have l := m.2 (show peak v w p q ∈ _ from ⟨p,q,hp,hq,e,rfl⟩)
    simpa [z] using l

#print axioms optimal
#print axioms chord
#print axioms minimum
end
end NativeHopfPeak
