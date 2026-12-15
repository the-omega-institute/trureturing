import NativeHopfStability
namespace NativeHopfCofactor
open NativeHopfStability NativeHopfRigidity Quaternion
local notation "Q" => Quaternion ℝ
noncomputable section

def cross (q : Q) := (H q (axis 0 1)).imI
def height (q : Q) := (H q ⟨0,0,0,1⟩).imK
def product (q : Q) := (-(H q ⟨0,0,0,1⟩).imJ) * (-(H q (axis 1 0)).imK)

theorem transpose (q : Q) : cross (star q) = (H q (axis 1 0)).imJ := by
  simp [cross,H,axis]
  ring

theorem cofactor (q : Q) :
    product q - normSq q * cross q = cross (star q) * height q := by
  rw [transpose]
  simp [product,cross,height,H,axis,normSq_def']
  ring

theorem residual (q : Q) (h : normSq q = 1) :
    product q - cross q = cross (star q) * height q := by
  simpa [h] using cofactor q

theorem zero (q : Q) (h : normSq q = 1) :
    product q = cross q ↔ cross (star q) = 0 ∨ height q = 0 := by
  rw [← sub_eq_zero,residual q h,mul_eq_zero]

theorem sphere (q : Q) :
    (H q (axis 1 0)).imK ^ 2 + (H q (axis 0 1)).imK ^ 2 + height q ^ 2 =
      normSq q ^ 2 := by
  simp [height,H,axis,normSq_def']
  ring

theorem recover (q : Q) (h : normSq q = 1)
    (a : (H q (axis 1 0)).imK ^ 2 + (H q (axis 0 1)).imK ^ 2 < 1) :
    cross (star q) ^ 2 = (product q - cross q)^2 /
      (1 - ((H q (axis 1 0)).imK ^ 2 + (H q (axis 0 1)).imK ^ 2)) := by
  have b := sphere q
  rw [h,one_pow] at b
  rw [eq_div_iff (sub_pos.mpr a).ne',residual q h,mul_pow,← eq_sub_of_add_eq' b]

theorem stability (q : Q) (h : normSq q = 1) (δ : ℝ) (hd : 0 < δ)
    (lo : δ ≤ |height q|) (y : ℝ) :
    |y / height q - cross (star q)| ≤ |y - (product q - cross q)| / δ := by
  have nz := abs_pos.mp (hd.trans_le lo)
  rw [residual q h,div_sub' nz,mul_comm (height q),abs_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hd lo

#print axioms stability
#print axioms cofactor
#print axioms zero
#print axioms recover
end
end NativeHopfCofactor
