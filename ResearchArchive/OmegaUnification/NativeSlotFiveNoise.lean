import NativeSlotFive
namespace NativeSlotFiveNoise
open NativeSlotLocalGap NativeSlotFrame NativeSlotFive
noncomputable section
set_option maxHeartbeats 6000000

theorem bound (s : Finset (Fin 8)) (h : 5 ≤ s.card) (a b c d ε : ℝ)
    (z : ∀ j ∈ s, |aff a b c d j| ≤ ε) : |a| ≤ ε ∧ |b| ≤ ε ∧ |c| ≤ ε ∧ |d| ≤ ε := by
  have pair (f : Fin 8 → Fin 4) := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show (Finset.univ : Finset (Fin 4)).card < s.card by simp; omega)
    (f := f) (fun _ _ => Finset.mem_univ _)
  have b0 : |b| ≤ ε := by
    rw [abs_le]
    let f : Fin 8 → Fin 4 := ![0,0,1,1,2,2,3,3]
    have r : ∀ i j : Fin 8, i ≠ j → f i = f j → i.val/1%2 ≠ j.val/1%2 ∧ i.val/2%2 = j.val/2%2 ∧ i.val/4%2 = j.val/4%2 := by decide
    obtain ⟨i,hi,j,hj,n,e⟩ := pair f
    obtain ⟨x,y,w⟩ := r i j n e
    simp only [Nat.div_one] at x
    have l := abs_le.mp (z i hi)
    have u := abs_le.mp (z j hj)
    simp only [aff,sg,y,w] at l u
    split_ifs at l u <;> first | omega | (constructor <;> linarith)
  have c0 : |c| ≤ ε := by
    rw [abs_le]
    let f : Fin 8 → Fin 4 := ![0,1,0,1,2,3,2,3]
    have r : ∀ i j : Fin 8, i ≠ j → f i = f j → i.val/1%2 = j.val/1%2 ∧ i.val/2%2 ≠ j.val/2%2 ∧ i.val/4%2 = j.val/4%2 := by decide
    obtain ⟨i,hi,j,hj,n,e⟩ := pair f
    obtain ⟨x,y,w⟩ := r i j n e
    simp only [Nat.div_one] at x
    have l := abs_le.mp (z i hi)
    have u := abs_le.mp (z j hj)
    simp only [aff,sg,x,w] at l u
    split_ifs at l u <;> first | omega | (constructor <;> linarith)
  have d0 : |d| ≤ ε := by
    rw [abs_le]
    let f : Fin 8 → Fin 4 := ![0,1,2,3,0,1,2,3]
    have r : ∀ i j : Fin 8, i ≠ j → f i = f j → i.val/1%2 = j.val/1%2 ∧ i.val/2%2 = j.val/2%2 ∧ i.val/4%2 ≠ j.val/4%2 := by decide
    obtain ⟨i,hi,j,hj,n,e⟩ := pair f
    obtain ⟨x,y,w⟩ := r i j n e
    simp only [Nat.div_one] at x
    have l := abs_le.mp (z i hi)
    have u := abs_le.mp (z j hj)
    simp only [aff,sg,x,y] at l u
    split_ifs at l u <;> first | omega | (constructor <;> linarith)
  have a0 : |a| ≤ ε := by
    rw [abs_le]
    let f : Fin 8 → Fin 4 := ![0,1,2,3,3,2,1,0]
    have r : ∀ i j : Fin 8, i ≠ j → f i = f j → i.val/1%2 ≠ j.val/1%2 ∧ i.val/2%2 ≠ j.val/2%2 ∧ i.val/4%2 ≠ j.val/4%2 := by decide
    obtain ⟨i,hi,j,hj,n,e⟩ := pair f
    obtain ⟨x,y,w⟩ := r i j n e
    simp only [Nat.div_one] at x
    have l := abs_le.mp (z i hi)
    have u := abs_le.mp (z j hj)
    simp only [aff,sg] at l u
    split_ifs at l u <;> first | omega | (constructor <;> linarith)
  exact ⟨a0,b0,c0,d0⟩

theorem stability (x y : H) (i : Fin 8) (s : Finset (Fin 8)) (h : 5 ≤ s.card)
    (ε : ℝ) (obs : ∀ j ∈ s, |NativeSlotFrame.read x y i j| ≤ ε) :
    dot x x * dot y y ≤ ε^2 := by
  simp only [NativeSlotFrame.read,action,expand] at obs
  let t := mul (rot i.val) x
  let b := y.a*t.b-y.b*t.a-y.c*t.d+y.d*t.c
  let c := y.a*t.c+y.b*t.d-y.c*t.a-y.d*t.b
  let d := y.a*t.d-y.b*t.c+y.c*t.b-y.d*t.a
  obtain ⟨p,q,r,u⟩ := bound s h (dot y t) b c d ε obs
  have e : (dot y t)^2+b^2+c^2+d^2 = dot t t * dot y y := by
    unfold b c d dot
    ring
  have m (a w : H) : dot (mul a w) (mul a w) = dot a a * dot w w := by
    unfold dot mul
    ring
  have sq (n : ℕ) : sg n * sg n = 1 := by unfold sg; split <;> norm_num
  have f : dot t t = 4*dot x x := by
    unfold t
    rw [m]
    simp [dot,rot,sq]
    left
    ring
  rw [f] at e
  have g (v : ℝ) (hv : |v| ≤ ε) : v^2 ≤ ε^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hv 2
  linarith [g _ p,g _ q,g _ r,g _ u]

theorem distance (x y z : H) (i : Fin 8) (s : Finset (Fin 8)) (h : 5 ≤ s.card)
    (ε : ℝ) (obs : ∀ j ∈ s, |NativeSlotFrame.read x y i j - NativeSlotFrame.read x z i j| ≤ ε) :
    dot x x * ((y.a-z.a)^2+(y.b-z.b)^2+(y.c-z.c)^2+(y.d-z.d)^2) ≤ ε^2 := by
  let w : H := ⟨y.a-z.a,y.b-z.b,y.c-z.c,y.d-z.d⟩
  have r (j) (hj : j ∈ s) : |NativeSlotFrame.read x w i j| ≤ ε := by
    rw [show NativeSlotFrame.read x w i j = NativeSlotFrame.read x y i j -
      NativeSlotFrame.read x z i j by simp only [NativeSlotFrame.read,dot,w]; ring]
    exact obs j hj
  simpa only [w,dot,sq] using stability x w i s h ε r

#print axioms distance
#print axioms stability
end
end NativeSlotFiveNoise
