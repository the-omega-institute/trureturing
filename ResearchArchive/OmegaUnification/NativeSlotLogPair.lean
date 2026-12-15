import NativeSlotNoCancel
import Mathlib.NumberTheory.Real.Irrational
namespace NativeSlotLogPair
open Real NativeSlotProjectedCorner NativeSlotCycle NativeSlotIsolatedHit NativeSlotNoCancel
noncomputable section

theorem ratio (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    Irrational (log p / log q) := by
  have a : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have b : 0 < log q := log_pos (by exact_mod_cast hq.one_lt)
  rw [irrational_iff_ne_rational]
  intro m n hn e
  have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have r := congrArg abs ((div_eq_div_iff b.ne' nn).mp e)
  rw [abs_mul,abs_mul,abs_of_pos a,abs_of_pos b] at r
  have z : p^n.natAbs = q^m.natAbs := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_pow,Nat.cast_pow,← exp_log (by exact_mod_cast hp.pos : (0:ℝ)<p),
      ← exp_log (by exact_mod_cast hq.pos : (0:ℝ)<q),← exp_nat_mul,← exp_nat_mul]
    have cast (k : ℤ) : (k.natAbs : ℝ) = |(k:ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [cast n,cast m]
    congr 1
    linarith
  have d := dvd_pow_self p (show n.natAbs ≠ 0 by omega)
  rw [z] at d
  exact ne (((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow d)).resolve_left hp.ne_one)

def QuadraticGS : Prop :=
  ∀ (q : ℕ), q.Prime → ∀ x : ℝ, Irrational x →
    (∃ a b : ℕ, b ≠ 0 ∧ x^2 = (a:ℝ)/b) → ∀ p : ℕ, (q:ℝ)^x ≠ p

theorem distinct (gs : QuadraticGS) (s t : ℝ) (a b : ℕ)
    (ha : exp s = a) (hb : exp t = b) (pa : IsPrimePow a) (pb : IsPrimePow b)
    (ne : a.minFac ≠ b.minFac) : atom s ≠ atom t := by
  have p := Nat.minFac_prime pa.ne_one
  have q := Nat.minFac_prime pb.ne_one
  have l : 0 < log b.minFac := log_pos (by exact_mod_cast q.one_lt)
  intro eq
  unfold atom mass at eq
  rw [ha,hb,Nat.floor_natCast,Nat.floor_natCast,ite_eq_left rfl,ite_eq_left rfl,
    ArithmeticFunction.vonMangoldt_apply,ArithmeticFunction.vonMangoldt_apply,
    ite_eq_left pa,ite_eq_left pb] at eq
  let x := log a.minFac / log b.minFac
  have r : x = exp ((s-t)/2) := by
    unfold x
    rw [div_eq_iff l.ne']
    apply mul_left_cancel₀ (exp_pos (-s/2)).ne'
    rw [eq,← mul_assoc,← exp_add,show -s/2+(s-t)/2 = -t/2 by ring]
  apply gs _ q x (ratio _ _ p q ne) ⟨a,b,pb.ne_zero,?_⟩ a.minFac
  · unfold x
    rw [rpow_def_of_pos (by exact_mod_cast q.pos),mul_div_cancel₀ _ l.ne',
      exp_log (by exact_mod_cast p.pos)]
  rw [r,← exp_nat_mul,← ha,← hb,← exp_sub]
  norm_num
  ring

theorem allCases (gs : QuadraticGS) (rh : RiemannHypothesis) (y h : ℝ)
    (p : 0 < y) (q : 0 < h) :
    DifferentiableAt ℝ (fun t => NativeSlotHeightLaw.full t h) y ↔ ∀ i, ¬ Hit y h i := by
  classical
  have mem (i) : i ∈ hits y h ↔ Hit y h i := by simp [hits]
  by_cases few : (hits y h).card ≤ 1
  · exact noLoss rh y h p q.le (fun i j u v =>
      Finset.card_le_one.mp few i ((mem i).mpr u) j ((mem j).mpr v))
  have nonempty := Finset.card_pos.mp (show 0 < (hits y h).card by omega)
  obtain ⟨k,hk⟩ := nonempty
  rw [criterion rh y h p q.le]
  refine iff_of_false ?_ (fun e => e k ((mem k).mp hk))
  by_cases big : 3 ≤ (hits y h).card
  · exact many y h q big
  obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp (show (hits y h).card = 2 by omega)
  obtain ⟨a,u,pa⟩ := (mem i).mp (by rw [eq]; simp)
  obtain ⟨b,v,pb⟩ := (mem j).mp (by rw [eq]; simp)
  have nz (s : ℝ) : 0 ≤ atom s := by
    unfold atom mass
    split
    · exact mul_nonneg (exp_pos _).le ArithmeticFunction.vonMangoldt_nonneg
    simp
  intro z
  unfold projected at z
  rw [div_eq_zero_iff] at z
  have e := z.resolve_right (by norm_num)
  rw [show (∑ k : Fin 18, atom (y+k.val*h)*alt k) =
      ∑ k ∈ hits y h, atom (y+k.val*h)*alt k by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l _ hn
    rw [not_ne_iff.mp (mt (support y h l).mp (mt (mem l).mpr hn)),zero_mul],
    eq,Finset.sum_pair ne] at e
  have r := congrArg abs (eq_neg_of_add_eq_zero_left e)
  rw [abs_neg] at r
  by_cases base : a.minFac = b.minFac
  · rcases ne.lt_or_gt with l|l
    · exact (NativeSlotTripleBase.decrease y h q i j l a b u v pa pb base).ne r.symm
    exact (NativeSlotTripleBase.decrease y h q j i l b a v u pb pa base.symm).ne r
  apply distinct gs _ _ a b u v pa pb base
  simpa [abs_mul,alt,abs_pow,abs_of_nonneg (nz _)] using r

#print axioms ratio
#print axioms allCases
end
end NativeSlotLogPair
