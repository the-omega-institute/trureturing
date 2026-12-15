import NativeSlotOneAxis
namespace NativeSlotAxisGrid
open Real NativeSlotOneAxis NativeSlotProjectedCorner NativeSlotDirectional NativeSlotCycle
noncomputable section

def slope (j : ℕ) : ℝ := -((j:ℝ)+1)

theorem grid {ι : Type} [Fintype ι] (f : ι → ℝ) :
    ∃ j : Fin (Fintype.card ι + 1), ∀ i, 1/2 ≤ |f i - slope j| := by
  by_contra! deny
  choose g hg using deny
  have inj : Function.Injective g := by
    intro i j eq
    have a := abs_lt.mp (hg i)
    have b := abs_lt.mp (hg j)
    rw [eq] at a
    unfold slope at a b
    rcases lt_trichotomy i.val j.val with l|l|l
    · have r : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast l
      linarith
    · exact Fin.ext l
    have r : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast l
    linarith
  simpa using Fintype.card_le_of_injective g inj

abbrev Codes (N : ℕ) := Fin 18 → Fin (N+1)
def ratio {N : ℕ} (m : Codes N) := bad (fun i => (m i).val)

theorem encode (N : ℕ) (y h : ℝ) (q : 0 ≤ h) (cap : exp (y+17*h) ≤ N) :
    ∃ m : Codes N, ratio m = scan y h 0 / projected y h := by
  have r (i : Fin 18) : ∃ n : Fin (N+1), atom (y+i.val*h) = atom (log n.val) := by
    have hi : (i.val:ℝ) ≤ 17 := by exact_mod_cast (show i.val ≤ 17 by omega)
    have b : exp (y+i.val*h) ≤ N := le_trans (exp_le_exp.mpr (by gcongr)) cap
    have l : ⌊exp (y+i.val*h)⌋₊ ≤ N := by
      exact_mod_cast (Nat.floor_le (exp_pos _).le).trans b
    by_cases e : exp (y+i.val*h) = (⌊exp (y+i.val*h)⌋₊ : ℝ)
    · refine ⟨⟨_,Nat.lt_succ_of_le l⟩,?_⟩
      dsimp
      rw [← e,log_exp]
    refine ⟨⟨0,by omega⟩,?_⟩
    simp [atom,mass,e]
  choose n hn using r
  refine ⟨n,?_⟩
  simp only [ratio,bad,NativeSlotScalarCode.model,scan,projected,Fin.val_zero,Nat.cast_zero]
  congr 2 <;> apply Finset.sum_congr rfl <;> intro i _ <;> rw [← hn]

open NativeSlotHeightLaw NativeSlotIsolatedHit

theorem bounded (rh : RiemannHypothesis) (N : ℕ) :
    ∃ j : Fin (Fintype.card (Codes N) + 1), ∀ y h : ℝ, 0 < y → 0 < h →
      exp (y+17*h) ≤ N →
      |projected y h| ≤ 2*|scan y h (slope j)| ∧
      (scan y h (slope j) = 0 ↔ ∀ i, ¬ Hit y h i) := by
  obtain ⟨j,hj⟩ := grid (@ratio N)
  refine ⟨j,?_⟩
  intro y h p q cap
  have hc : slope j ≤ 0 := by unfold slope; linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have margin : |projected y h| ≤ 2*|scan y h (slope j)| := by
    by_cases a : projected y h = 0
    · rw [a,abs_zero]; positivity
    obtain ⟨m,hm⟩ := encode N y h q.le cap
    have u := mul_le_mul_of_nonneg_right (hj m) (abs_nonneg (projected y h))
    rw [hm,← abs_mul,sub_mul,div_mul_cancel₀ _ a,← affine y h _ hc] at u
    linarith
  refine ⟨margin,?_⟩
  have test (d : ℝ) :
      DifferentiableAt ℝ (fun t => full (y-d*t) (h+t)) 0 ↔ scan y h d = 0 := by
    obtain ⟨l,a,b⟩ := measure rh y h d p q
    constructor
    · intro g
      have e := (a.derivWithin (uniqueDiffWithinAt_Iic _)).symm.trans
        (g.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _))
      have f := (b.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
        (g.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _))
      linarith
    intro z
    rw [z,add_zero] at b
    have r := a.union b
    rw [Set.Iic_union_Ici,hasDerivWithinAt_univ] at r
    exact r.differentiableAt
  have zero := test 0
  simp only [zero_mul,sub_zero] at zero

  rw [← NativeSlotTwoAxes.axes rh y h p q,criterion rh y h p q.le,zero]
  constructor
  · intro e
    rw [e,abs_zero,mul_zero] at margin
    have z := abs_nonpos_iff.mp margin
    rw [affine y h _ hc,z,mul_zero,sub_zero] at e
    exact ⟨z,e⟩
  rintro ⟨a,b⟩
  rw [affine y h _ hc,a,b,mul_zero,sub_zero]

#print axioms bounded
end
end NativeSlotAxisGrid
