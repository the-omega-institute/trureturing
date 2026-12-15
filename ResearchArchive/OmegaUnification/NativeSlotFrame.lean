import NativeSlotSymmetry
namespace NativeSlotFrame
open NativeSlotSymmetry NativeSlotLocalGap
noncomputable section
set_option maxHeartbeats 4000000

def addr (i j : Fin 8) : Fin 64 := ⟨8*i.val+j.val,by omega⟩
theorem action (i j : Fin 8) (x : H) : gate (addr i j) x =
    mul (mul (rot i.val) x) (conjH (rot j.val)) := by
  unfold gate
  rw [show (addr i j).val/8 = i.val by unfold addr; dsimp; omega,
    show (addr i j).val%8 = j.val by unfold addr; dsimp; omega]

theorem right (x y z : H) :
    ∑ j : Fin 8, dot y (mul x (conjH (rot j.val))) * dot z (mul x (conjH (rot j.val))) =
    8*dot x x*dot y z := by
  norm_num [Fin.sum_univ_succ,dot,mul,rot,sg,conjH]
  ring

def read (x y : H) (i j : Fin 8) := dot y (gate (addr i j) x)

theorem row (x y z : H) (i : Fin 8) :
    ∑ j : Fin 8, read x y i j * read x z i j = 32*dot x x*dot y z := by
  simp only [read,action]
  rw [right]
  have m (a b : H) : dot (mul a b) (mul a b) = dot a a * dot b b := by
    unfold dot mul
    ring
  have sq (n : ℕ) : sg n * sg n = 1 := by unfold sg; split <;> norm_num
  rw [m]
  simp [dot,rot,sq]
  left
  ring

theorem frame (x y z : H) :
    ∑ i : Fin 8, ∑ j : Fin 8, read x y i j * read x z i j = 256*dot x x*dot y z := by
  simp only [row,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

theorem orthogonal (x y z : H) (p : 0 < dot x x) :
    (∑ i : Fin 8, ∑ j : Fin 8, read x y i j * read x z i j) = 0 ↔ dot y z = 0 := by
  rw [frame,mul_eq_zero]
  exact or_iff_right (by positivity)


def proj (x : H) (i j k l : Fin 8) :=
  dot (gate (addr i j) x) (gate (addr k l) x) / (256*dot x x)

theorem symmetric (x : H) (i j k l : Fin 8) :
    proj x i j k l = proj x k l i j := by
  unfold proj dot
  ring

theorem fixed (x y : H) (p : 0 < dot x x) (i j : Fin 8) :
    ∑ k : Fin 8, ∑ l : Fin 8, proj x i j k l * read x y k l = read x y i j := by
  have e := frame x (gate (addr i j) x) y
  unfold read at e
  unfold proj read
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  rw [e,mul_div_cancel_left₀ _ (by positivity : 256*dot x x ≠ 0)]
  unfold dot
  ring

theorem twice (x : H) (p : 0 < dot x x) (i j m n : Fin 8) :
    ∑ k : Fin 8, ∑ l : Fin 8, proj x i j k l * proj x k l m n = proj x i j m n := by
  have e := fixed x (gate (addr m n) x) p i j
  simp_rw [show ∀ k l, proj x k l m n = read x (gate (addr m n) x) k l / (256*dot x x)
    from fun k l => symmetric x k l m n]
  simp only [← mul_div_assoc,← Finset.sum_div,e]

#print axioms frame
#print axioms orthogonal
#print axioms fixed
#print axioms twice
end
end NativeSlotFrame
