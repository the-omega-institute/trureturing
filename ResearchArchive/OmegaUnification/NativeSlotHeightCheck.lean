import Mathlib.Tactic
namespace NativeSlotHeightCheck
set_option maxHeartbeats 40000000
set_option maxRecDepth 8192

def fails (a b c d : ℕ) : Bool :=
  let r := 46*(a*a+b*b+c*c+d*d)
  decide (r + 25*(2*b*c+d*d) < 25*(a*a+2*a*b+2*a*c+b*b+c*c) ∨
    r < 50*(a*a+b*c+b*d+c*d) ∨
    r < 50*(a*b+a*c+b*c+d*d) ∨
    r < 100*(a*b+c*d) ∨
    r + 50*(c*c+d*d) < 50*(a*a+b*b))

def test (a : ℕ) := (List.range (a+1)).all fun b =>
  decide (2105 ≤ a*a+b*b) || (List.range (b+1)).all fun c =>
    decide (2105 ≤ a*a+b*b+c*c) || (List.range (c+1)).all fun d =>
      decide (a = 0 ∨ 2105 ≤ a*a+b*b+c*c+d*d) || fails a b c d

theorem cert : (List.range 46).all test = true := by decide +kernel


theorem exclude (a b c d : ℕ) (p : 0 < a) (q : b ≤ a) (r : c ≤ b) (s : d ≤ c)
    (l : a*a+b*b+c*c+d*d < 2105) : fails a b c d = true := by
  have t : a < 46 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have w := List.all_eq_true.mp cert a (List.mem_range.mpr t)
  unfold test at w
  have u := List.all_eq_true.mp w b (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at u
  have v := List.all_eq_true.mp (u.resolve_left (by omega)) c (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at v
  have z := List.all_eq_true.mp (v.resolve_left (by omega)) d (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at z
  exact z.resolve_left (by omega)

#print axioms cert
#print axioms exclude
end NativeSlotHeightCheck
