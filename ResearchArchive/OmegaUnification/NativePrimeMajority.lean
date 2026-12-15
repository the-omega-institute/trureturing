import NativePrimeCoverage
namespace NativePrimeMajority
open NativePrimeCoverage NativeWords Filter
noncomputable section

def many (m : ℕ) (P : ℕ → Prop) :=
  ∀ᶠ k in atTop, ∃ s : Finset (Fin 64), m ≤ s.card ∧ ∀ i ∈ s, P (64*k+i.val)

theorem overlap (P Q : ℕ → Prop) (m k : ℕ) (a : many m P) (b : many k Q)
    (big : 64 < m+k) : ∀ᶠ j in atTop, ∃ i : Fin 64, P (64*j+i.val) ∧ Q (64*j+i.val) := by
  filter_upwards [a,b] with j u v
  obtain ⟨s,hs,x⟩ := u
  obtain ⟨t,ht,y⟩ := v
  have l := Finset.card_union_add_card_inter s t
  have r : (s ∪ t).card ≤ 64 := by simpa using Finset.card_le_univ (s ∪ t)
  obtain ⟨i,h⟩ := Finset.card_pos.mp (show 0 < (s ∩ t).card by omega)
  obtain ⟨p,q⟩ := Finset.mem_inter.mp h
  exact ⟨i,x i p,y i q⟩

theorem majorityRH (m k : ℕ) (le : k ≤ m) (big : 64 < m+k)
    (y : ℕ → ℝ) (r B : ℝ) (hr : 0 ≤ r) (lt : r < 1) (hb : 0 ≤ B)
    (good : many m (fun n => |y n-squareError n| ≤ r*|squareError n| + B*windowRate n)) :
    (∃ C : ℝ, 0 ≤ C ∧ many k (fun n => |y n| ≤ C*windowRate n)) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,t⟩
    have a := overlap _ _ _ _ good t big
    exact (robust (fun n => |y n-squareError n| ≤ r*|squareError n| + B*windowRate n ∧
      |y n| ≤ C*windowRate n) a y r B hr lt hb (Eventually.of_forall fun _ h => h.1)).mp
      ⟨C,hC,Eventually.of_forall fun _ h => h.2⟩
  · intro rh
    obtain ⟨C,hC,t⟩ := square_rate rh
    obtain ⟨N,hN⟩ := eventually_atTop.1 t
    refine ⟨(1+r)*C+B,by positivity,?_⟩
    filter_upwards [good,eventually_ge_atTop N] with j a b
    obtain ⟨s,h,u⟩ := a
    refine ⟨s,le.trans h,?_⟩
    intro i hi
    have z := hN (64*j+i.val) (by omega)
    linarith [u i hi,abs_sub_abs_le_abs_sub (y (64*j+i.val)) (squareError (64*j+i.val)),
      mul_le_mul_of_nonneg_left z hr]

#print axioms majorityRH
end
end NativePrimeMajority
