import NativeSlotHeightLaw
namespace NativeSlotFinitePrime
open Real NativeSlotPrimeSeries NativeSlotHeightLaw NativeSlotPrimeArc NativeSlotAllAngles NativeSlotCycle
open D5.S3.Weil.Mertens.IntegratedExplicit
open D5.S3.Arith.Robin.CompleteMertensPeak (U)
noncomputable section

def correction (x : ℝ) :=
  (-log (1-x^2))/2 - (log (1+x)-log (1-x)-2*x)/(2*x)

theorem closed (y : ℝ) (p : 0 < y) : trivialT y = correction (exp (-y)) := by
  let x := exp (-y)
  have a : 0 < x := exp_pos _
  have b : x < 1 := exp_lt_one_iff.mpr (by linarith)
  have e := (hasSum_pow_div_log_of_abs_lt_one (x := x^2)
    (by rw [abs_of_pos (by positivity : 0 < x^2)]; nlinarith)).div_const 2
  have o := hasSum_log_sub_log_of_abs_lt_one (x := x) (by rwa [abs_of_pos a])
  have t := (hasSum_nat_add_iff' 1).mpr o
  simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,zero_add,one_div,inv_one,
    mul_one,pow_one] at t
  have s := e.sub (t.div_const (2*x))
  unfold trivialT
  refine Eq.trans ?_ s.tsum_eq
  apply tsum_congr
  intro n
  have r : exp (-(2*((n:ℝ)+1))*y) = (x^2)^(n+1) := by
    unfold x
    rw [← exp_nat_mul,← exp_nat_mul]
    push_cast
    congr 1
    ring
  simp only [r,trivialCoeff,Nat.cast_add,Nat.cast_one]
  rw [pow_add _ (2*(n+1)) 1,pow_mul,pow_one]
  field_simp
  ring

def value (y : ℝ) :=
  exp (-y/2)*(U (exp y) - log (2*π) + correction (exp (-y)))

def slots (y h : ℝ) :=
  (∑ i : Fin 18, value (y+i.val*h)*alt i)/18

theorem full_eq (rh : RiemannHypothesis) (y h : ℝ) (a : 0 < y) (b : 0 ≤ h) :
    full y h = slots y h := by
  unfold full slots
  rw [(spectral rh y h a b).tsum_eq]
  unfold dot sample
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold prime value
  rw [closed _ (by positivity)]

theorem cap (y h : ℝ) (b : 0 ≤ h) (i : Fin 18) :
    ⌊exp (y+i.val*h)⌋₊ ≤ ⌊exp (y+17*h)⌋₊ := by
  have t : (i.val : ℝ) ≤ 17 := by exact_mod_cast (show i.val ≤ 17 by omega)
  exact Nat.floor_mono (exp_le_exp.mpr (by gcongr))

theorem tiny (s : ℝ) (hs : s < log 2) :
    U (exp s) = -exp s*s+(1+eulerMascheroniConstant)*exp s := by
  have f : ⌊exp s⌋₊ < 2 := Nat.floor_lt (exp_pos s).le |>.mpr (by
    norm_num
    exact (lt_log_iff_exp_lt (by norm_num)).mp hs)
  unfold U Chebyshev.psi
  have r (n : ℕ) (hn : n ∈ Finset.Ioc 0 ⌊exp s⌋₊) : ArithmeticFunction.vonMangoldt n = 0 := by
    rw [Finset.mem_Ioc] at hn
    rw [show n = 1 by omega]
    simp
  rw [Finset.sum_eq_zero (fun n hn => by rw [r n hn,zero_div]),Finset.sum_eq_zero r,log_exp]
  ring

def smooth (s : ℝ) :=
  exp (-s/2)*(-exp s*s+(1+eulerMascheroniConstant)*exp s - log (2*π) + correction (exp (-s)))

def localSlots (y h : ℝ) :=
  (∑ i : Fin 18, smooth (y+i.val*h)*alt i)/18

theorem localTail (rh : RiemannHypothesis) (y h T : ℝ) (a : 0 < y) (b : 0 < h)
    (small : y+17*h < log 2) :
    (full y h - finite y h T)/h = (localSlots y h - finite y h T)/h := by
  have e : slots y h = localSlots y h := by
    unfold slots localSlots
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have t : (i.val : ℝ) ≤ 17 := by exact_mod_cast (show i.val ≤ 17 by omega)
    unfold value smooth
    rw [tiny _ (lt_of_le_of_lt (by gcongr) small)]
  rw [full_eq rh y h a b.le,e]

#print axioms closed
#print axioms full_eq
#print axioms cap
#print axioms localTail
end
end NativeSlotFinitePrime
