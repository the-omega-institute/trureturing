import NativeTailRate
namespace NativeMeeting
open NativeWords NativeTailRate NativeExpandingRH Real Filter
noncomputable section

def single (F : ℕ → ℕ) (Y : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
    |Y i-Y (F i)| ≤ (C*windowRate i)^2 - (C*windowRate (F i))^2

def meets (F : ℕ → ℕ) :=
  ∀ i j : ℕ, ∃ a b : ℕ, F^[a] i = F^[b] j

theorem along (F : ℕ → ℕ) (Y : ℕ → ℝ) (C : ℝ) (N : ℕ)
    (h : ∀ i ≥ N, 2*i ≤ F i ∧
      |Y i-Y (F i)| ≤ (C*windowRate i)^2 - (C*windowRate (F i))^2)
    (i k : ℕ) (hi : N ≤ i) :
    |Y i-Y (F^[k] i)| ≤ (C*windowRate i)^2 - (C*windowRate (F^[k] i))^2 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨l,b⟩ := h i hi
    linarith [ih (F i) (by omega),abs_sub_le (Y i) (Y (F i)) (Y (F^[k] (F i)))]

theorem reduction (F : ℕ → ℕ) (g : ∀ᶠ i in atTop, 2*i ≤ F i)
    (m : meets F) (Y : ℕ → ℝ) : single F Y ↔ NativeTailRate.check Y := by
  constructor
  · rintro ⟨C,hC,c⟩
    obtain ⟨N,h⟩ := eventually_atTop.mp (g.and c)
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop N,rate_contract,twice_top.eventually decreasing] with i hi b d
    intro j hj
    obtain ⟨k,l,e⟩ := m i j
    have x := along F Y C N h i k hi
    have y := along F Y C N h j l (by omega)
    rw [e] at x
    have z : 4*windowRate j ≤ 3*windowRate i := by linarith [d j hj]
    have p := pow_le_pow_left₀ (by unfold windowRate; positivity)
      (mul_le_mul_of_nonneg_left z hC) 2
    rw [abs_le] at x y ⊢
    constructor <;> linarith [sq_nonneg (C*windowRate i),sq_nonneg (C*windowRate (F^[l] j))]
  · rintro ⟨C,hC,c⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [g,c] with i u v
    exact v _ u

theorem existsPower (i : ℕ) : ∃ k : ℕ, 2*i ≤ 2^k :=
  ⟨2*i,Nat.lt_two_pow_self.le⟩

def level (i : ℕ) := Nat.find (existsPower i)
def jump (i : ℕ) := 2^level i

theorem power (a : ℕ) : jump (2^a) = 2^(a+1) := by
  unfold jump
  apply congrArg (fun n : ℕ => 2^n)
  unfold level
  apply le_antisymm
  · exact Nat.find_min' (existsPower _) (by rw [pow_succ,mul_comm])
  · have h := Nat.find_spec (existsPower (2^a))
    have e : (2:ℕ)^(a+1) = 2*2^a := by rw [pow_succ,mul_comm]
    exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp (e.le.trans h)

theorem iterate (i k : ℕ) : jump^[k+1] i = 2^(level i+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,power,Nat.add_assoc]

theorem coalesce : meets jump := by
  intro i j
  refine ⟨level j+1,level i+1,?_⟩
  rw [iterate,iterate,Nat.add_comm (level i)]

theorem jumpRH : single jump (fun i => squareError i^2) ↔ RiemannHypothesis := by
  have h : ∀ᶠ i in atTop, 2*i ≤ jump i :=
    Eventually.of_forall fun i => Nat.find_spec (existsPower i)
  rw [reduction jump h coalesce,NativeTailRate.squareRH]

#print axioms jumpRH
#print axioms reduction
end
end NativeMeeting
