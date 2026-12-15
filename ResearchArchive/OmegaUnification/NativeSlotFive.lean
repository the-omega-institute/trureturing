import NativeSlotFrame
namespace NativeSlotFive
open NativeSlotLocalGap NativeSlotFrame
noncomputable section
set_option maxHeartbeats 4000000

def aff (a b c d : ℝ) (j : Fin 8) :=
  a+b*sg j.val+c*sg (j.val/2)+d*sg (j.val/4)

theorem five (s : Finset (Fin 8)) (h : 5 ≤ s.card) (a b c d : ℝ)
    (z : ∀ j ∈ s, aff a b c d j = 0) : ∀ j, aff a b c d j = 0 := by
  have pair (f : Fin 8 → Fin 4) := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show (Finset.univ : Finset (Fin 4)).card < s.card by simp; omega)
    (f := f) (fun _ _ => Finset.mem_univ _)
  have b0 : b = 0 := by
    let f : Fin 8 → Fin 4 := ![0,0,1,1,2,2,3,3]
    have r : ∀ i j : Fin 8, i ≠ j → f i = f j → i.val/1%2 ≠ j.val/1%2 ∧ i.val/2%2 = j.val/2%2 ∧ i.val/4%2 = j.val/4%2 := by decide
    obtain ⟨i,hi,j,hj,n,e⟩ := pair f
    obtain ⟨x,y,w⟩ := r i j n e
    simp only [Nat.div_one] at x
    have l := z i hi
    have u := z j hj
    simp only [aff,sg,y,w] at l u
    split_ifs at l u <;> first | omega | linarith
  have c0 : c = 0 := by
    let f : Fin 8 → Fin 4 := ![0,1,0,1,2,3,2,3]
    have r : ∀ i j : Fin 8, i ≠ j → f i = f j → i.val/1%2 = j.val/1%2 ∧ i.val/2%2 ≠ j.val/2%2 ∧ i.val/4%2 = j.val/4%2 := by decide
    obtain ⟨i,hi,j,hj,n,e⟩ := pair f
    obtain ⟨x,y,w⟩ := r i j n e
    simp only [Nat.div_one] at x
    have l := z i hi
    have u := z j hj
    simp only [aff,sg,x,w] at l u
    split_ifs at l u <;> first | omega | linarith
  have d0 : d = 0 := by
    let f : Fin 8 → Fin 4 := ![0,1,2,3,0,1,2,3]
    have r : ∀ i j : Fin 8, i ≠ j → f i = f j → i.val/1%2 = j.val/1%2 ∧ i.val/2%2 = j.val/2%2 ∧ i.val/4%2 ≠ j.val/4%2 := by decide
    obtain ⟨i,hi,j,hj,n,e⟩ := pair f
    obtain ⟨x,y,w⟩ := r i j n e
    simp only [Nat.div_one] at x
    have l := z i hi
    have u := z j hj
    simp only [aff,sg,x,y] at l u
    split_ifs at l u <;> first | omega | linarith
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  intro j
  simpa [aff,b0,c0,d0] using z k hk

theorem expand (x y : H) (j : Fin 8) :
    dot y (mul x (conjH (rot j.val))) =
    aff (dot y x) (y.a*x.b-y.b*x.a-y.c*x.d+y.d*x.c)
      (y.a*x.c+y.b*x.d-y.c*x.a-y.d*x.b)
      (y.a*x.d-y.b*x.c+y.c*x.b-y.d*x.a) j := by
  unfold dot mul conjH rot aff
  dsimp
  ring

theorem unique (x y z : H) (i : Fin 8) (p : 0 < dot x x)
    (s : Finset (Fin 8)) (h : 5 ≤ s.card)
    (eq : ∀ j ∈ s, NativeSlotFrame.read x y i j = NativeSlotFrame.read x z i j) : y = z := by
  let w : H := ⟨y.a-z.a,y.b-z.b,y.c-z.c,y.d-z.d⟩
  have zero (j) (hj : j ∈ s) : NativeSlotFrame.read x w i j = 0 := by
    have e := eq j hj
    simp only [NativeSlotFrame.read,dot,w] at e ⊢
    linear_combination e
  have all : ∀ j, NativeSlotFrame.read x w i j = 0 := by
    simp only [NativeSlotFrame.read,action,expand] at zero ⊢
    exact five s h _ _ _ _ zero
  have t := row x w w i
  simp only [all,zero_mul,Finset.sum_const_zero] at t
  have u := (mul_eq_zero.mp t.symm).resolve_left (by positivity)
  unfold dot at u
  have a : w.a = 0 := by nlinarith [sq_nonneg w.b,sq_nonneg w.c,sq_nonneg w.d]
  have b : w.b = 0 := by nlinarith [sq_nonneg w.a,sq_nonneg w.c,sq_nonneg w.d]
  have c : w.c = 0 := by nlinarith [sq_nonneg w.a,sq_nonneg w.b,sq_nonneg w.d]
  have d : w.d = 0 := by nlinarith [sq_nonneg w.a,sq_nonneg w.b,sq_nonneg w.c]
  simp only [w,sub_eq_zero] at a b c d
  cases y; cases z; congr

theorem fourFail :
    ∃ x y z : H, 0 < dot x x ∧ y ≠ z ∧
      ∀ j ∈ ({0,2,4,6} : Finset (Fin 8)),
        NativeSlotFrame.read x y 0 j = NativeSlotFrame.read x z 0 j := by
  refine ⟨⟨1,-1,-1,-1⟩,⟨1,1,0,0⟩,⟨0,0,0,0⟩,by norm_num [dot],by simp,?_⟩
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl <;> norm_num [NativeSlotFrame.read,action,mul,rot,sg,dot,conjH]

#print axioms unique
#print axioms fourFail
end
end NativeSlotFive
