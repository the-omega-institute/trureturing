import NativeSlotFiveNoise
namespace NativeSlotFiveSharp
open NativeSlotLocalGap NativeSlotFrame NativeSlotFive
noncomputable section
set_option maxHeartbeats 8000000

theorem total (s : Finset (Fin 8)) (h : 5 ≤ s.card) (a b c d ε : ℝ)
    (z : ∀ j ∈ s, |aff a b c d j| ≤ ε) : |a|+|b|+|c|+|d| ≤ 3*ε := by
  obtain ⟨p,q,r,u⟩ := NativeSlotFiveNoise.bound s h a b c d ε z
  have hit (t : Finset (Fin 8)) (ht : t.card = 4) : ∃ j ∈ t, j ∈ s := by
    by_contra! e
    have w := Finset.card_le_card (show s ⊆ tᶜ from fun j hj =>
      Finset.mem_compl.mpr (fun hjt => e j hjt hj))
    rw [Finset.card_compl,ht] at w
    simp at w
    omega
  have P := abs_le.mp p
  have Q := abs_le.mp q
  have R := abs_le.mp r
  have U := abs_le.mp u
  have allRows (i : Fin 8) : |aff a b c d i| ≤ 3*ε := by
    have h0 : |aff a b c d 0| ≤ 3*ε := by
      obtain ⟨j,hj,k⟩ := hit {1,2,4,7} (by decide)
      have l := abs_le.mp (z j k)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> norm_num [aff,sg,abs_le] at l ⊢ <;> constructor <;> linarith only [P,Q,R,U,l]
    have h1 : |aff a b c d 1| ≤ 3*ε := by
      obtain ⟨j,hj,k⟩ := hit {0,3,5,6} (by decide)
      have l := abs_le.mp (z j k)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> norm_num [aff,sg,abs_le] at l ⊢ <;> constructor <;> linarith only [P,Q,R,U,l]
    have h2 : |aff a b c d 2| ≤ 3*ε := by
      obtain ⟨j,hj,k⟩ := hit {3,0,6,5} (by decide)
      have l := abs_le.mp (z j k)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> norm_num [aff,sg,abs_le] at l ⊢ <;> constructor <;> linarith only [P,Q,R,U,l]
    have h3 : |aff a b c d 3| ≤ 3*ε := by
      obtain ⟨j,hj,k⟩ := hit {2,1,7,4} (by decide)
      have l := abs_le.mp (z j k)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> norm_num [aff,sg,abs_le] at l ⊢ <;> constructor <;> linarith only [P,Q,R,U,l]
    have h4 : |aff a b c d 4| ≤ 3*ε := by
      obtain ⟨j,hj,k⟩ := hit {5,6,0,3} (by decide)
      have l := abs_le.mp (z j k)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> norm_num [aff,sg,abs_le] at l ⊢ <;> constructor <;> linarith only [P,Q,R,U,l]
    have h5 : |aff a b c d 5| ≤ 3*ε := by
      obtain ⟨j,hj,k⟩ := hit {4,7,1,2} (by decide)
      have l := abs_le.mp (z j k)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> norm_num [aff,sg,abs_le] at l ⊢ <;> constructor <;> linarith only [P,Q,R,U,l]
    have h6 : |aff a b c d 6| ≤ 3*ε := by
      obtain ⟨j,hj,k⟩ := hit {7,4,2,1} (by decide)
      have l := abs_le.mp (z j k)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> norm_num [aff,sg,abs_le] at l ⊢ <;> constructor <;> linarith only [P,Q,R,U,l]
    have h7 : |aff a b c d 7| ≤ 3*ε := by
      obtain ⟨j,hj,k⟩ := hit {6,5,3,0} (by decide)
      have l := abs_le.mp (z j k)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> norm_num [aff,sg,abs_le] at l ⊢ <;> constructor <;> linarith only [P,Q,R,U,l]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  have f0 := abs_le.mp (allRows 0)
  have f1 := abs_le.mp (allRows 1)
  have f2 := abs_le.mp (allRows 2)
  have f3 := abs_le.mp (allRows 3)
  have f4 := abs_le.mp (allRows 4)
  have f5 := abs_le.mp (allRows 5)
  have f6 := abs_le.mp (allRows 6)
  have f7 := abs_le.mp (allRows 7)
  norm_num [aff,sg] at f0 f1 f2 f3 f4 f5 f6 f7
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem stability (x y : H) (i : Fin 8) (s : Finset (Fin 8)) (h : 5 ≤ s.card)
    (ε : ℝ) (obs : ∀ j ∈ s, |NativeSlotFrame.read x y i j| ≤ ε) :
    4 * dot x x * dot y y ≤ 3*ε^2 := by
  simp only [NativeSlotFrame.read,action,expand] at obs
  let t := mul (rot i.val) x
  let b := y.a*t.b-y.b*t.a-y.c*t.d+y.d*t.c
  let c := y.a*t.c+y.b*t.d-y.c*t.a-y.d*t.b
  let d := y.a*t.d-y.b*t.c+y.c*t.b-y.d*t.a
  obtain ⟨p,q,r,u⟩ := NativeSlotFiveNoise.bound s h (dot y t) b c d ε obs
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
  have l := total s h (dot y t) b c d ε obs
  have g (v : ℝ) (hv : |v| ≤ ε) : v^2 ≤ |v| * ε := by
    simpa only [← pow_two, sq_abs] using mul_le_mul_of_nonneg_left hv (abs_nonneg v)
  linarith [g _ p,g _ q,g _ r,g _ u,mul_le_mul_of_nonneg_right l ((abs_nonneg _).trans p)]

theorem distance (x y z : H) (i : Fin 8) (s : Finset (Fin 8)) (h : 5 ≤ s.card)
    (ε : ℝ) (obs : ∀ j ∈ s, |NativeSlotFrame.read x y i j - NativeSlotFrame.read x z i j| ≤ ε) :
    4 * dot x x * ((y.a-z.a)^2+(y.b-z.b)^2+(y.c-z.c)^2+(y.d-z.d)^2) ≤ 3*ε^2 := by
  let w : H := ⟨y.a-z.a,y.b-z.b,y.c-z.c,y.d-z.d⟩
  have r (j) (hj : j ∈ s) : |NativeSlotFrame.read x w i j| ≤ ε := by
    rw [show NativeSlotFrame.read x w i j = NativeSlotFrame.read x y i j -
      NativeSlotFrame.read x z i j by simp only [NativeSlotFrame.read,dot,w]; ring]
    exact obs j hj
  simpa only [w,dot,sq] using stability x w i s h ε r

theorem attained :
    ∃ (x y : H) (s : Finset (Fin 8)), dot x x = 1 ∧ s.card = 5 ∧
    (∀ j ∈ s, |NativeSlotFrame.read x y 0 j| = 1) ∧ 4*dot y y = 3 := by
  refine ⟨⟨1/2,-1/2,-1/2,-1/2⟩,⟨1/2,-1/2,-1/2,0⟩,{1,2,3,5,6},?_,by decide,?_,?_⟩
  · norm_num [dot]
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;> norm_num [NativeSlotFrame.read,action,dot,mul,rot,sg,conjH]
  · norm_num [dot]

#print axioms distance
#print axioms attained
end
end NativeSlotFiveSharp
