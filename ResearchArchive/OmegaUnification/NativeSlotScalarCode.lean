import NativeSlotEighteen
import Mathlib.Analysis.Real.Cardinality
namespace NativeSlotScalarCode
open Real NativeSlotEighteen NativeSlotDirectional NativeSlotProjectedCorner NativeSlotCycle
noncomputable section

theorem compress {α : Type} [Countable α] (v : α → Vec) (s : Finset (Fin 18)) :
    ∃ L : Vec →ₗ[ℝ] ℝ, ∀ a b, L (v a) = L (v b) → ∀ i ∈ s, v a i = v b i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert k s _ ih =>
    obtain ⟨L,h⟩ := ih
    let bad (r : α × α) := (L (v r.2)-L (v r.1))/(v r.1 k-v r.2 k)
    have ex : ∃ c : ℝ, c ∉ Set.range bad := by
      by_contra! no
      exact Cardinal.not_countable_real ((Set.countable_range bad).mono (fun x _ => no x))
    obtain ⟨c,hc⟩ := ex
    refine ⟨L+c • LinearMap.proj k,?_⟩
    intro a b eq i hi
    change L (v a) + c*v a k = L (v b) + c*v b k at eq
    have e : v a k = v b k := by
      by_contra ne
      apply hc
      refine ⟨(a,b),?_⟩
      unfold bad
      dsimp
      rw [div_eq_iff (sub_ne_zero.mpr ne)]
      linarith
    rw [e] at eq
    rcases Finset.mem_insert.mp hi with rfl|r
    · exact e
    exact h a b (add_right_cancel eq) i r

def readings (y h : ℝ) : Vec := fun i => scan y h i.val

def model (m : Fin 18 → ℕ) : Vec := fun j =>
  (∑ i : Fin 18, atom (log (m i))*|(i.val:ℝ)-j.val| *alt i)/18

theorem represented (y h : ℝ) : ∃ m, readings y h = model m := by
  have r (s : ℝ) : ∃ n : ℕ, atom s = atom (log n) := by
    by_cases e : exp s = (⌊exp s⌋₊ : ℝ)
    · exact ⟨⌊exp s⌋₊,by rw [← e,log_exp]⟩
    refine ⟨1,?_⟩
    simp [atom,mass,e]
  choose n hn using r
  refine ⟨fun i => n (y+i.val*h),?_⟩
  funext j
  unfold readings scan model
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hn (y+i.val*h)]

theorem scalar : ∃ L : Vec →ₗ[ℝ] ℝ, ∀ y h z g,
    L (readings y h) = L (readings z g) → ∀ k : Fin 18,
      atom (y+k.val*h) = atom (z+k.val*g) := by
  obtain ⟨L,inj⟩ := compress model Finset.univ
  refine ⟨L,?_⟩
  intro y h z g e
  obtain ⟨a,ha⟩ := represented y h
  obtain ⟨b,hb⟩ := represented z g
  rw [ha,hb] at e
  apply NativeSlotEighteen.recover
  intro i
  change readings y h i = readings z g i
  rw [ha,hb]
  exact inj a b e i (Finset.mem_univ _)

open ArithmeticFunction (vonMangoldt_apply_pow vonMangoldt_apply_prime)
open Filter
open scoped Topology

theorem dyadic (n : ℕ) :
    atom (((n:ℝ)+1)*log 2) = exp (-(((n:ℝ)+1)*log 2)/2)*log 2 := by
  have e : exp (((n:ℝ)+1)*log 2) = ((2^(n+1) : ℕ) : ℝ) := by
    rw [← Nat.cast_add_one,exp_nat_mul,exp_log (by norm_num)]
    norm_num
  unfold atom mass
  rw [e,Nat.floor_natCast,ite_eq_left rfl,vonMangoldt_apply_pow (Nat.succ_ne_zero _),
    vonMangoldt_apply_prime Nat.prime_two]
  norm_num

theorem scaling (n : ℕ) :
    readings (((n:ℝ)+1)*log 2) (log 2) =
      exp (-(log 2)/2)^n • readings (log 2) (log 2) := by
  funext j
  simp only [readings,scan,Pi.smul_apply,smul_eq_mul,← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show ((n:ℝ)+1)*log 2+i.val*log 2 = (((n+i.val : ℕ):ℝ)+1)*log 2 by push_cast; ring,
    show log 2+i.val*log 2 = ((i.val:ℝ)+1)*log 2 by ring,dyadic,dyadic,
    ← exp_nat_mul]
  push_cast
  rw [show -(((n:ℝ)+i.val+1)*log 2)/2 =
    n*(-log 2/2) + -(((i.val:ℝ)+1)*log 2)/2 by ring,exp_add]
  ring

theorem vanishing (L : Vec →ₗ[ℝ] ℝ) :
    Tendsto (fun n : ℕ => L (readings (((n:ℝ)+1)*log 2) (log 2))) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-log 2/2)).le
    (exp_lt_one_iff.mpr (by linarith [log_pos (by norm_num : (1:ℝ)<2)]))
  simpa only [scaling,map_smul,smul_eq_mul,zero_mul] using
    h.mul_const (L (readings (log 2) (log 2)))

#print axioms vanishing
#print axioms scalar
end
end NativeSlotScalarCode
