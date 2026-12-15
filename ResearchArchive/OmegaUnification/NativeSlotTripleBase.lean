import NativeSlotIsolatedHit
namespace NativeSlotTripleBase
open Real NativeSlotIsolatedHit
noncomputable section

theorem same {a b : ℕ} (p : IsPrimePow a) (q : IsPrimePow b)
    {n : ℕ} (d : a ∣ b^n) : a.minFac = b.minFac := by
  have r := Nat.minFac_prime p.ne_one
  have e := r.dvd_of_dvd_pow ((Nat.minFac_dvd a).trans d)
  have f : a.minFac ∣ b.minFac ^ b.factorization b.minFac := by
    rw [q.minFac_pow_factorization_eq]
    exact e
  exact ((Nat.dvd_prime (Nat.minFac_prime q.ne_one)).mp
    (r.dvd_of_dvd_pow f)).resolve_left r.ne_one

theorem triple (y h : ℝ) (i j k : Fin 18) (ij : i < j) (jk : j < k)
    (a b c : ℕ) (u : exp (y+i.val*h) = a) (v : exp (y+j.val*h) = b)
    (w : exp (y+k.val*h) = c) (p : IsPrimePow a) (q : IsPrimePow b) (r : IsPrimePow c) :
    a.minFac = b.minFac ∧ c.minFac = b.minFac := by
  have product : a^(k.val-j.val)*c^(j.val-i.val) = b^(k.val-i.val) := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    rw [← u,← v,← w,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,
      Nat.cast_sub (show j.val ≤ k.val by omega),Nat.cast_sub (show i.val ≤ j.val by omega),
      Nat.cast_sub (show i.val ≤ k.val by omega)]
    congr 1
    ring
  constructor
  · apply same p q (n := k.val-i.val)
    rw [← product]
    exact dvd_mul_of_dvd_left (dvd_pow_self a (by omega)) _
  apply same r q (n := k.val-i.val)
  rw [← product]
  exact dvd_mul_of_dvd_right (dvd_pow_self c (by omega)) _

open NativeSlotProjectedCorner NativeSlotCycle

theorem decrease (y h : ℝ) (pos : 0 < h) (i j : Fin 18) (ij : i < j)
    (a b : ℕ) (u : exp (y+i.val*h) = a) (v : exp (y+j.val*h) = b)
    (p : IsPrimePow a) (q : IsPrimePow b) (s : a.minFac = b.minFac) :
    |atom (y+j.val*h)*alt j| < |atom (y+i.val*h)*alt i| := by
  have lt : (i.val:ℝ) < j.val := by exact_mod_cast (show i.val < j.val from ij)
  have l : 0 < log (b.minFac : ℝ) := log_pos (by
    exact_mod_cast (Nat.minFac_prime q.ne_one).one_lt)
  simp only [atom,mass,u,v,Nat.floor_natCast,ite_true,
    ArithmeticFunction.vonMangoldt_apply,ite_eq_left p,ite_eq_left q,s,
    abs_mul,alt,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_of_pos (exp_pos _),abs_of_pos l]
  exact mul_lt_mul_of_pos_right (exp_lt_exp.mpr (by nlinarith)) l

#print axioms decrease
#print axioms triple
end
end NativeSlotTripleBase
