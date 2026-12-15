import NativeHopfPersistence
namespace NativeHopfMass
open NativeWords NativeHopfPersistence Finset
noncomputable section
theorem pointwise (S : Finset ℕ) (p m : ℕ) (hp : 0 < p) (hm : p ≤ m) :
    primeReading S m - primeReading (insert p S) m - primeMass S p =
      128*(err S m - err (insert p S) m) := by
  have sq : p ≤ m^2 := by nlinarith
  have point (k : ℕ) : primeMass S k - primeMass (insert p S) k =
      if p = k then primeMass S p else 0 := by
    by_cases e : p = k
    · subst k; simp [primeMass]
    · simp [primeMass,e,Ne.symm e]
  have a : squareMass S m - squareMass (insert p S) m = primeMass S p := by
    rw [squareMass,squareMass,← sum_sub_distrib]
    simp only [point,sum_ite_eq,mem_Ioc, hp,sq,and_self,ite_true]
  have b : leftTail S m = leftTail (insert p S) m := by
    unfold leftTail
    apply sum_congr rfl
    intro k hk
    have t : k ≠ p := ne_of_gt (lt_of_le_of_lt sq (mem_Ioc.mp hk).1)
    simp [primeMass,t]
  unfold err
  linarith [reading_split S m,reading_split (insert p S) m]

def gap (S : Finset ℕ) (p n h : ℕ) :=
  symmetricMean (primeReading S) n h - symmetricMean (primeReading (insert p S)) n h

theorem recovery (S : Finset ℕ) (p n h : ℕ) (hp : 0 < p) (hh : 0 < h) (hn : p+h ≤ n) :
    |gap S p n h - primeMass S p| ≤ (32768/3)/(h:ℝ)^2 := by
  let T := insert p S
  have eq : gap S p n h - primeMass S p =
      128*(symmetricMean (err S) n h - symmetricMean (err T) n h) := by
    have e (i : ℕ) (j : ℕ) (hj : j ∈ range h) :
        primeReading S (n+i-j) - primeReading T (n+i-j) =
        primeMass S p + 128*(err S (n+i-j)-err T (n+i-j)) := by
      have a := mem_range.mp hj
      have b := pointwise S p (n+i-j) hp (by omega)
      unfold T
      linarith
    have row (i : ℕ) :
        (∑ j ∈ range h, primeReading S (n+i-j)) - (∑ j ∈ range h, primeReading T (n+i-j)) =
        (h:ℝ)*primeMass S p + 128*((∑ j ∈ range h, err S (n+i-j)) -
        (∑ j ∈ range h, err T (n+i-j))) := by
      rw [← sum_sub_distrib,sum_congr rfl (e i),sum_add_distrib,sum_const,card_range,
        nsmul_eq_mul,← mul_sum,sum_sub_distrib]
    unfold gap symmetricMean
    unfold T at row ⊢
    rw [← sub_div,← sum_sub_distrib]
    simp only [row,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_sub_distrib]
    field_simp
    ring
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<128)]
  have a := control S n h (by omega)
  have b := control T n h (by omega)
  apply (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add a b))
    (by norm_num : (0:ℝ) ≤ 128)).trans
  exact le_of_eq (by ring)

theorem cancel (S : Finset ℕ) (p n h : ℕ) (H : ℕ → ℕ) (hp : 0 < p)
    (hh : 0 < h) (hw : ∀ m ≥ n, h ≤ H m ∧ p + H m ≤ m) :
    |threeScale (fun m => gap S p m (H m)) n| ≤ (131072/3)/(h:ℝ)^2 := by
  have bound (m : ℕ) (hm : n ≤ m) :
      |gap S p m (H m) - primeMass S p| ≤ (32768/3)/(h:ℝ)^2 := by
    obtain ⟨hl,hu⟩ := hw m hm
    apply (recovery S p m (H m) hp (lt_of_lt_of_le hh hl) hu).trans
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl) _
  rw [threeScale,abs_le]
  have a := abs_le.mp (bound n le_rfl)
  have b := abs_le.mp (bound (2*n) (by omega))
  have c := abs_le.mp (bound (4*n) (by omega))
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith

#print axioms pointwise
#print axioms recovery
#print axioms cancel
end
end NativeHopfMass
