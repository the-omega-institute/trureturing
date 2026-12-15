import NativeHopfReduced
namespace NativeHopfUniformArc
open NativeHopfReduced NativeHopfOrbit NativeHopfLocalGap NativeHopfGap Filter
noncomputable section

def uniqueBelow (m j : ℕ) (R : ℝ) :=
  ∀ x y e r : ℝ, |x-y| < R → obs m j x e = obs m j y r → x = y

theorem positive (m j : ℕ) (hj : 0 < j) : 0 < (gap m j:ℝ) := by
  have t : 0 < gap m j := by
    by_contra! h
    have e := Nat.div_mul_cancel (Nat.gcd_dvd_right m j)
    change gap m j * _ = _ at e
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at e
    exact hj.ne e
  exact_mod_cast t

theorem width (m j : ℕ) (hj : 0 < j) (R : ℝ) :
    uniqueBelow m j R ↔ R*(gap m j:ℝ) ≤ 256 := by
  have p := positive m j hj
  have q : (0:ℝ) < j := by positivity
  constructor
  · intro h
    by_contra! b
    let x := 256*(m.gcd j:ℝ)/j
    have eq : x*(gap m j:ℝ) = 256 := by
      have z : (gap m j:ℝ)*(m.gcd j:ℝ) = j := by
        unfold gap
        exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right m j)
      unfold x
      rw [div_mul_eq_mul_div,div_eq_iff q.ne']
      linear_combination 256*z
    have xp : 0 < x := pos_of_mul_pos_left (by rw [eq]; norm_num) p.le
    have a : |x-0| < R := by
      rw [sub_zero,abs_of_pos xp]
      exact lt_of_mul_lt_mul_right (by rw [eq]; exact b) p.le
    have z : (m.gcd j:ℝ) = m*(Nat.gcdA m j:ℝ) + j*(Nat.gcdB m j:ℝ) := by
      exact_mod_cast Nat.gcd_eq_gcd_ab m j
    have e : obs m j x (-256*(Nat.gcdA m j:ℝ)/j) = obs m j 0 0 := by
      rw [obs,obs,Prod.mk.injEq,same,same]
      refine ⟨⟨Nat.gcdB m j,?_⟩,⟨Nat.gcdB m j-Nat.gcdA m j,?_⟩⟩ <;>
        unfold x <;> rw [z] <;> push_cast <;> field_simp <;> ring
    exact xp.ne' (h _ _ _ _ a e)
  · intro h x y e r t u
    rw [reduce m j x e,reduce m j y r] at u
    have z := congrArg (strip (m / m.gcd j) (gap m j)) u
    rw [cancel,cancel,same] at z
    obtain ⟨k,hk⟩ := z
    have w := (mul_lt_mul_of_pos_right t p).trans_le h
    rw [← abs_of_pos p,← abs_mul] at w
    have a : (-1:ℝ) < k := by linarith [(abs_lt.mp w).1]
    have b : (k:ℝ) < 1 := by linarith [(abs_lt.mp w).2]
    have a' : -1 < k := by exact_mod_cast a
    have b' : k < 1 := by exact_mod_cast b
    rw [show k = 0 by omega,Int.cast_zero,mul_zero,add_zero] at hk
    exact mul_left_cancel₀ p.ne' hk

theorem uniform (m j : ℕ → ℕ) (hj : ∀ᶠ n in atTop, 0 < j n) :
    (∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, uniqueBelow (m n) (j n) R) ↔
    ∃ B : ℕ, ∀ᶠ n in atTop, gap (m n) (j n) ≤ B := by
  constructor
  · rintro ⟨R,hR,h⟩
    obtain ⟨B,hB⟩ := exists_nat_gt (256/R)
    refine ⟨B,?_⟩
    filter_upwards [hj,h] with n hn u
    have t := (width _ _ hn _).mp u
    have b : (gap (m n) (j n):ℝ) ≤ 256/R := (le_div_iff₀ hR).mpr (by rwa [mul_comm])
    exact_mod_cast (b.trans hB.le)
  · rintro ⟨B,b⟩
    refine ⟨256/(B+1:ℝ),by positivity,?_⟩
    filter_upwards [hj,b] with n hn u
    apply (width _ _ hn _).mpr
    have v : (gap (m n) (j n):ℝ) ≤ B := by exact_mod_cast u
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith

#print axioms uniform
#print axioms width
end
end NativeHopfUniformArc
