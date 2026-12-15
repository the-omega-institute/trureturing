import NativeHopfMass
namespace NativeHopfFiniteMass
open NativeWords NativeHopfPersistence Finset
noncomputable section

def mass (S P : Finset ℕ) := ∑ p ∈ P, primeMass S p

theorem pointwise (S P : Finset ℕ) (m : ℕ) (hp : ∀ p ∈ P, 0 < p ∧ p ≤ m) :
    primeReading S m - primeReading (S ∪ P) m - mass S P =
      128*(err S m - err (S ∪ P) m) := by
  induction P using Finset.induction_on with
  | empty => simp [mass]
  | @insert p P ha ih =>
    obtain ⟨a,b⟩ := hp p (mem_insert_self _ _)
    have prev := ih (fun q hq => hp q (mem_insert_of_mem hq))
    have next := NativeHopfMass.pointwise (S ∪ P) p m a b
    have e : primeMass (S ∪ P) p = primeMass S p := by simp [primeMass,ha]
    have f : mass S (insert p P) = primeMass S p + mass S P := by
      simp [mass,ha]
    rw [e] at next
    rw [f,show S ∪ insert p P = insert p (S ∪ P) by ext; simp]
    linarith

def gap (S P : Finset ℕ) (n h : ℕ) :=
  symmetricMean (primeReading S) n h - symmetricMean (primeReading (S ∪ P)) n h

theorem recovery (S P : Finset ℕ) (n h : ℕ) (hh : 0 < h) (hn : h ≤ n)
    (hp : ∀ p ∈ P, 0 < p ∧ p+h ≤ n) :
    |gap S P n h - mass S P| ≤ (32768/3)/(h:ℝ)^2 := by
  let T := S ∪ P
  have eq : gap S P n h - mass S P =
      128*(symmetricMean (err S) n h - symmetricMean (err T) n h) := by
    have e (i : ℕ) (j : ℕ) (hj : j ∈ range h) :
        primeReading S (n+i-j) - primeReading T (n+i-j) =
        mass S P + 128*(err S (n+i-j)-err T (n+i-j)) := by
      have a := mem_range.mp hj
      have b := pointwise S P (n+i-j) (fun p h => by have := hp p h; omega)
      unfold T
      linarith
    have row (i : ℕ) :
        (∑ j ∈ range h, primeReading S (n+i-j)) - (∑ j ∈ range h, primeReading T (n+i-j)) =
        (h:ℝ)*mass S P + 128*((∑ j ∈ range h, err S (n+i-j)) -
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


theorem cancel (S P : Finset ℕ) (n h : ℕ) (H : ℕ → ℕ)
    (hh : 0 < h) (hw : ∀ m ≥ n, h ≤ H m ∧ H m ≤ m ∧ ∀ p ∈ P, 0 < p ∧ p + H m ≤ m) :
    |threeScale (fun m => gap S P m (H m)) n| ≤ (131072/3)/(h:ℝ)^2 := by
  have bound (m : ℕ) (hm : n ≤ m) :
      |gap S P m (H m) - mass S P| ≤ (32768/3)/(h:ℝ)^2 := by
    obtain ⟨hl,hu,hp⟩ := hw m hm
    apply (recovery S P m (H m) (lt_of_lt_of_le hh hl) hu hp).trans
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl) _
  rw [threeScale,abs_le]
  have a := abs_le.mp (bound n le_rfl)
  have b := abs_le.mp (bound (2*n) (by omega))
  have c := abs_le.mp (bound (4*n) (by omega))
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith

#print axioms cancel
#print axioms pointwise
#print axioms recovery
end
end NativeHopfFiniteMass
