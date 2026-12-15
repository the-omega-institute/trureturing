import NativeMeeting
namespace NativeOrbitClasses
open NativeWords NativeMeeting NativeTailRate NativeExpandingRH Filter Real
open scoped Topology
noncomputable section

def related (F : ℕ → ℕ) (i j : ℕ) := ∃ a b : ℕ, F^[a] i = F^[b] j

theorem step (F : ℕ → ℕ) (i j : ℕ) : related F i (F j) ↔ related F i j := by
  constructor
  · rintro ⟨a,b,e⟩
    exact ⟨a,b+1,by rw [Function.iterate_succ_apply,e]⟩
  · rintro ⟨a,b,e⟩
    refine ⟨a+1,b,?_⟩
    rw [Function.iterate_succ_apply',e,← Function.iterate_succ_apply,Function.iterate_succ_apply']

theorem necessary (F : ℕ → ℕ) (g : ∀ᶠ i in atTop, 2*i ≤ F i)
    (u : ∀ Y, single F Y → NativeTailRate.check Y) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, related F i j := by
  classical
  obtain ⟨N,h⟩ := eventually_atTop.mp g
  refine ⟨N+1,fun i hi j hj => ?_⟩
  let Y (x : ℕ) : ℝ := if related F i x then 1 else 0
  have e (x : ℕ) : Y (F x) = Y x := by simp only [Y,step]
  have s : single F Y := by
    refine ⟨0,le_rfl,?_⟩
    filter_upwards with x
    simp [e]
  obtain ⟨d,_,t,_⟩ := (exactRate Y).mp (u Y s)
  have fixed (x : ℕ) (hx : N+1 ≤ x) : Y x = d := by
    have reach (k : ℕ) : ∃ y ≥ x+k, Y y = Y x := by
      induction k with
      | zero => exact ⟨x,le_rfl,rfl⟩
      | succ k ih =>
        obtain ⟨y,l,a⟩ := ih
        have := h y (by omega)
        exact ⟨F y,by omega,(e y).trans a⟩
    by_contra ne
    obtain ⟨K,v⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp t _ (dist_pos.mpr ne))
    obtain ⟨y,l,a⟩ := reach K
    have z := v y (by omega)
    rw [a] at z
    exact lt_irrefl _ z
  have z := (fixed i hi).trans (fixed j hj).symm
  have r : related F i i := ⟨0,0,rfl⟩
  by_contra n
  simp [Y,r,n] at z

theorem classification (F : ℕ → ℕ) (g : ∀ᶠ i in atTop, 2*i ≤ F i) :
    (∀ Y, single F Y ↔ NativeTailRate.check Y) ↔
      ∃ N, ∀ i ≥ N, ∀ j ≥ N, related F i j := by
  constructor
  · exact fun h => necessary F g (fun Y => (h Y).mp)
  rintro ⟨M,m⟩ Y
  constructor
  · rintro ⟨C,hC,c⟩
    obtain ⟨N,h⟩ := eventually_atTop.mp (g.and c)
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (N+M),rate_contract,twice_top.eventually decreasing] with i hi b d
    intro j hj
    obtain ⟨k,l,e⟩ := m i (by omega) j (by omega)
    have x := along F Y C N h i k (by omega)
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

#print axioms classification
#print axioms necessary
end
end NativeOrbitClasses
