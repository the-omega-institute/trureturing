import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace NativeSlotLargeModulus
abbrev Slot := Fin 18
abbrev Row := Slot → ℤ

def scan (a : Row) (x : ℤ) := ∑ k, a k * |x-k.val|

theorem recover (a : Row) (i : Slot) :
    scan a (i.val-1 : ℤ) - 2*scan a i.val + scan a (i.val+1 : ℤ) = 2*a i := by
  unfold scan
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have e : |(i.val:ℤ)-1-i.val| = 1 := by simp only [abs_eq_max_neg]; omega
    have f : |(i.val:ℤ)+1-i.val| = 1 := by simp only [abs_eq_max_neg]; omega
    rw [e,f,sub_self,abs_zero]
    ring
  intro k _ n
  have h : |(i.val:ℤ)-1-k.val| - 2*|(i.val:ℤ)-k.val| + |(i.val:ℤ)+1-k.val| = 0 := by
    have : i.val ≠ k.val := fun eq => n (Fin.ext eq.symm)
    simp only [abs_eq_max_neg]
    omega
  rw [show 2*(a k*|(i.val:ℤ)-k.val|) = a k*(2*|(i.val:ℤ)-k.val|) by ring,
    ← mul_sub,← mul_add,h,mul_zero]

theorem ends (a : Row) :
    17*scan a (-1) = 18*scan a 0 + scan a 17 ∧
    17*scan a 18 = scan a 0 + 18*scan a 17 := by
  constructor <;> unfold scan <;>
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro k _
  · have h : 17*|(-1:ℤ)-k.val| = 18*|(0:ℤ)-k.val|+|(17:ℤ)-k.val| := by simp only [abs_eq_max_neg]; omega
    linarith only [congrArg (fun x => a k*x) h]
  have h : 17*|(18:ℤ)-k.val| = |(0:ℤ)-k.val|+18*|(17:ℤ)-k.val| := by simp only [abs_eq_max_neg]; omega
  linarith only [congrArg (fun x => a k*x) h]

def Large (M : ℤ) (a : Row) (j : Slot) :=
  a j = (-1 : ℤ)^j.val ∧ ∀ k, k ≠ j → M ∣ a k

theorem residue {M : ℤ} {a : Row} {j : Slot} (h : Large M a j) (x : ℤ) :
    scan a x ≡ (-1 : ℤ)^j.val * |x-j.val| [ZMOD M] := by
  unfold scan
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),h.1]
  have e : M ∣ ∑ k ∈ Finset.univ.erase j, a k * |x-k.val| :=
    Finset.dvd_sum fun k hk => dvd_mul_of_dvd_left (h.2 k (Finset.mem_erase.mp hk).1) _
  simpa using (Int.ModEq.refl ((-1 : ℤ)^j.val * |x-j.val|)).add e.modEq_zero_int

theorem small {M : ℤ} (hm : 34 < M) (j i : Slot)
    (h : M ∣ 2*((-1 : ℤ)^j.val * |(i.val:ℤ)-j.val|)) : i = j := by
  have d : M ∣ 2*|(i.val:ℤ)-j.val| := by
    rcases neg_one_pow_eq_or ℤ j.val with e|e <;> simpa [e] using h
  have z := Int.eq_zero_of_dvd_of_nonneg_of_lt (by simp only [abs_eq_max_neg]; omega)
    (by simp only [abs_eq_max_neg]; omega) d
  simp only [abs_eq_max_neg] at z
  apply Fin.ext
  omega

theorem locate {M : ℤ} (hm : 34 < M) {a b : Row} {j k : Slot}
    (ha : Large M a j) (hb : Large M b k)
    (e : ∀ i : Slot, |scan a i.val| = |scan b i.val|) : j = k := by
  have x := residue ha j.val
  simp only [sub_self,abs_zero,mul_zero] at x
  have y : scan b j.val ≡ 0 [ZMOD M] := by
    rcases abs_eq_abs.mp (e j) with h|h
    · rwa [← h]
    rw [h] at x
    simpa using x.neg
  exact small hm k j (dvd_mul_of_dvd_right
    (Int.modEq_zero_iff_dvd.mp ((residue hb j.val).symm.trans y)) 2)

theorem away {M : ℤ} (hm : 34 < M) {a b : Row} {j : Slot}
    (ha : Large M a j) (hb : Large M b j)
    (e : ∀ i : Slot, |scan a i.val| = |scan b i.val|) (i : Slot) (n : i ≠ j) :
    scan a i.val = scan b i.val := by
  rcases abs_eq_abs.mp (e i) with h|h
  · exact h
  have x := residue ha i.val
  rw [h] at x
  have d := ((residue hb i.val).neg.symm.trans x).dvd
  rw [sub_neg_eq_add,← two_mul] at d
  exact (n (small hm j i d)).elim

theorem fill {a b : Row} (j : Slot) (hj : a j = b j)
    (e : ∀ i : Slot, i ≠ j → scan a i.val = scan b i.val) :
    scan a j.val = scan b j.val := by
  have x := recover a j
  have y := recover b j
  rw [hj] at x
  by_cases l : j.val = 0
  · have m := e 1 (by intro h; rw [← h] at l; contradiction)
    have n := e 17 (by intro h; rw [← h] at l; contradiction)
    rw [l] at x y ⊢
    norm_num at x y m n ⊢
    linarith [(ends a).1,(ends b).1]
  by_cases r : j.val = 17
  · have m := e 16 (by intro h; rw [← h] at r; contradiction)
    have n := e 0 (by intro h; rw [← h] at r; contradiction)
    rw [r] at x y ⊢
    norm_num at x y m n ⊢
    linarith [(ends a).2,(ends b).2]
  have m := e ⟨j.val-1,by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have n := e ⟨j.val+1,by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  simp only [Nat.cast_sub (show 1 ≤ j.val by omega),Nat.cast_add,Nat.cast_one] at m n
  linarith

theorem unique {M : ℤ} (hm : 34 < M) {a b : Row} {j k : Slot}
    (ha : Large M a j) (hb : Large M b k)
    (e : ∀ i : Slot, |scan a i.val| = |scan b i.val|) : a = b := by
  have jk := locate hm ha hb e
  subst k
  have f (i : Slot) : scan a i.val = scan b i.val := by
    by_cases n : i = j
    · subst i
      exact fill j (ha.1.trans hb.1.symm) (away hm ha hb e)
    exact away hm ha hb e i n
  have g (x : ℤ) (lo : -1 ≤ x) (hi : x ≤ 18) : scan a x = scan b x := by
    have m := f 0
    have n := f 17
    norm_num at m n
    by_cases l : x = -1
    · subst x
      linarith [(ends a).1,(ends b).1]
    by_cases r : x = 18
    · subst x
      linarith [(ends a).2,(ends b).2]
    simpa only [Int.toNat_of_nonneg (show 0 ≤ x by omega)] using f ⟨x.toNat,by omega⟩
  funext i
  have x := recover a i
  rw [g _ (by omega) (by omega),f i,g _ (by omega) (by omega)] at x
  linarith [recover b i]

#print axioms unique
#print axioms recover
#print axioms ends
end NativeSlotLargeModulus
